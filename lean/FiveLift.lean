import Conclusions

noncomputable section
namespace Coins.Five

/-! The first two answers are U reports and the other three are V reports.
A true bit denotes a negative sign. After normalizing answers 0 and 2 to
positive signs, the remaining signs, in order 1,3,4, index the eight rows
of a decision table. -/

structure Word where
  u₀ : Bool
  u₁ : Bool
  v₂ : Bool
  v₃ : Bool
  v₄ : Bool
  deriving DecidableEq

def sign (b : Bool) : ℝ := if b then -1 else 1
def change (w : Word) (a b : Bool) : Word :=
  ⟨w.u₀ ^^ a,w.u₁ ^^ a,w.v₂ ^^ b,w.v₃ ^^ b,w.v₄ ^^ b⟩
def index (w : Word) :=
  (w.u₁ ^^ w.u₀).toNat + 2*(w.v₃ ^^ w.v₂).toNat + 4*(w.v₄ ^^ w.v₂).toNat
def rep (i : ℕ) : Word := ⟨false,i.testBit 0,false,i.testBit 1,i.testBit 2⟩
def decode (n : ℕ) (w : Word) :=
  sign w.u₀ * sign w.v₂ * sign (n.testBit (index w))

def OddBoth (f : Word → ℝ) : Prop :=
  ∀ w a b, f (change w a b) = sign a * sign b * f w

theorem row (w : Word) :
    index w < 8 ∧ rep (index w) = change w w.u₀ w.v₂ := by
  rcases w with ⟨a,b,c,d,e⟩
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> decide

theorem normalized {f : Word → ℝ} (h : OddBoth f) (w : Word) :
    f w = sign w.u₀ * sign w.v₂ * f (rep (index w)) := by
  rw [(row w).2,h]
  cases w.u₀ <;> cases w.v₂ <;> simp [sign]

def pack : ℕ → (ℕ → Bool) → ℕ
  | 0, _ => 0
  | n+1, f => Nat.bit (f 0) (pack n (fun i => f (i+1)))

theorem packed (n : ℕ) (f : ℕ → Bool) :
    pack n f < 2^n ∧ ∀ i < n, (pack n f).testBit i = f i := by
  induction n generalizing f with
  | zero => simp [pack]
  | succ n ih =>
    obtain ⟨lo,hi⟩ := ih (fun i => f (i+1))
    simp only [pack]
    constructor
    · rw [Nat.bit_val,pow_succ]
      have b : (f 0).toNat ≤ 1 := by cases f 0 <;> decide
      omega
    · intro i e
      cases i with
      | zero => exact Nat.testBit_bit_zero _ _
      | succ i =>
        rw [Nat.testBit_succ,Nat.bit_val]
        have red (b : Bool) (k : ℕ) : (2*k+b.toNat)/2=k := by
          have bound : b.toNat ≤ 1 := by cases b <;> decide
          omega
        rw [red]
        exact hi i (by omega)

theorem decision_table {f : Word → ℝ} (h : OddBoth f)
    (binary : ∀ w, f w = 1 ∨ f w = -1) :
    ∃ n < 256, ∀ w, decode n w = f w := by
  let b := fun i => decide (f (rep i) < 0)
  obtain ⟨bound,values⟩ := packed 8 b
  refine ⟨_,bound,fun w => ?_⟩
  rw [decode,values _ (row w).1,normalized h w]
  congr 1
  rcases binary (rep (index w)) with g|g <;> norm_num [b,g,sign]

/-- At a zero contrast either decision is optimal. Choose the decision
at its representative, then undo both flips. There is no division by
the probability of a word. -/
theorem bayes_table {c : Word → ℝ} (h : OddBoth c) :
    ∃ n < 256, ∀ w, decode n w * c w = |c w| := by
  let b := fun i => decide (c (rep i) < 0)
  obtain ⟨bound,values⟩ := packed 8 b
  refine ⟨_,bound,fun w => ?_⟩
  rw [decode,values _ (row w).1,normalized h w]
  have p : ∀ t : ℝ, sign (decide (t < 0)) * t = |t| := by
    intro t
    rcases lt_or_ge t 0 with l|r
    · simp [sign,l,abs_of_neg l]
    · simp [sign,not_lt.mpr r,abs_of_nonneg r]
  have s : ∀ a b : Bool, |sign a * sign b| = 1 := by
    intro a b
    cases a <;> cases b <;> norm_num [sign]
  rw [abs_mul,s,one_mul,mul_mul_mul_comm,← sq,← sq_abs,s,one_pow,one_mul]
  exact p _

/-- Choose one of two odd majorities with equal probabilities. The
argument accepts any pair of sign decisions on the observed word. -/
def majority (z : ℝ) := sign (decide (z < 0))
def mixed (p q : ℝ) := (majority p+majority q)/2

theorem mixed_legal (p q : ℝ) : |mixed p q| ≤ 1 := by
  have h : ∀ t, |majority t| = 1 := by
    intro t
    unfold majority
    cases decide (t < 0) <;> norm_num [sign]
  unfold mixed
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith only [abs_add_le (majority p) (majority q),h p,h q]

theorem mixed_dominated (p q c : ℝ) : mixed p q*c ≤ |c| := by
  apply le_trans (le_abs_self _)
  rw [abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (mixed_legal p q)

theorem direct_upper (A : Avg Word) (p q c : Word → ℝ) :
    A.ev (fun w => mixed (p w) (q w)*c w) ≤ A.ev (fun w => |c w|) :=
  A.mono (fun w => mixed_dominated (p w) (q w) (c w))

/-- Conditional expectation over independent binary edge indicators. Edge
zero is the low bit. Each entry is the probability of a set bit.
Fixing one edge gives the affine interpolation of
the payoffs at the two endpoint experiments. -/
def blend : List ℝ → (ℕ → ℝ) → ℝ
  | [], f => f 0
  | t::ts, f => (1-t)*blend ts (fun i => f (2*i))+t*blend ts (fun i => f (2*i+1))

theorem affine (t : ℝ) (ts : List ℝ) (f : ℕ → ℝ) :
    blend (t::ts) f = (1-t)*blend (0::ts) f+t*blend (1::ts) f := by
  simp only [blend]
  ring

theorem lift (ts : List ℝ) (ok : ∀ t ∈ ts, 0 ≤ t ∧ t ≤ 1)
    (f g : ℕ → ℝ) (all : ∀ i < 2^ts.length, f i ≤ g i) :
    blend ts f ≤ blend ts g := by
  induction ts generalizing f g with
  | nil => exact all 0 (by simp)
  | cons t ts ih =>
    obtain ⟨lo,hi⟩ := ok t (by simp)
    have sub : ∀ x ∈ ts, 0 ≤ x ∧ x ≤ 1 := fun x hx => ok x (List.mem_cons_of_mem _ hx)
    rw [List.length_cons,pow_succ] at all
    rw [blend,blend]
    apply add_le_add
    · exact mul_le_mul_of_nonneg_left (ih sub _ _ (fun i h => all (2*i) (by omega)))
        (sub_nonneg.mpr hi)
    · exact mul_le_mul_of_nonneg_left (ih sub _ _ (fun i h => all (2*i+1) (by omega))) lo

theorem lift_int (ts : List ℝ) (ok : ∀ t ∈ ts, 0 ≤ t ∧ t ≤ 1)
    (f g : ℕ → ℤ) (all : ∀ i < 2^ts.length, 2*f i ≤ g i) :
    blend ts (fun i => 2*(f i : ℝ)) ≤ blend ts (fun i => (g i : ℝ)) := by
  apply lift ts ok
  intro i e
  have u : ((2*f i : ℤ) : ℝ) ≤ (g i : ℝ) := Int.cast_le.mpr (all i e)
  simpa using u

theorem cover (ts : List ℝ) (len : ts.length = 7)
    (ok : ∀ t ∈ ts, 0 ≤ t ∧ t ≤ 1) (T H : ℕ → ℕ → ℤ)
    (cert : ∀ n < 256, ∃ j < 8, ∀ i < 128, 2*T n i ≤ H j i) :
    ∀ n < 256, ∃ j < 8,
      blend ts (fun i => 2*(T n i : ℝ)) ≤ blend ts (fun i => (H j i : ℝ)) := by
  intro n hn
  obtain ⟨j,hj,b⟩ := cert n hn
  refine ⟨j,hj,lift_int ts ok _ _ ?_⟩
  rw [len]
  exact b

/-- B and D here are the contrast densities for the two experiments
with respect to a common reference average A on the response words.
The vertex arrays T and H are in units of 1/8 and 1/16, respectively.
They are interpreted by the two score equalities. The direct decoder
must be selected before the edge indicators are known. -/
theorem sufficient (A : Avg Word) (B D : Word → ℝ) (p q : ℕ → Word → ℝ)
    (ts : List ℝ) (len : ts.length = 7) (ok : ∀ t ∈ ts, 0 ≤ t ∧ t ≤ 1)
    (T H : ℕ → ℕ → ℤ) (odd : OddBoth B)
    (split : ∀ n < 256, blend ts (fun i => 2*(T n i : ℝ)) =
      16*A.ev (fun w => decode n w * B w))
    (direct : ∀ j < 8, blend ts (fun i => (H j i : ℝ)) =
      16*A.ev (fun w => mixed (p j w) (q j w) * D w))
    (cert : ∀ n < 256, ∃ j < 8, ∀ i < 128, 2*T n i ≤ H j i) :
    A.ev (fun w => |B w|) ≤ A.ev (fun w => |D w|) := by
  obtain ⟨n,hn,m⟩ := bayes_table odd
  obtain ⟨j,hj,c⟩ := cover ts len ok T H cert n hn
  rw [split n hn,direct j hj,funext m] at c
  linarith only [c,direct_upper A (p j) (q j) D]

end Coins.Five
