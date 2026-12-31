import Vert

noncomputable section
namespace Coins.Walsh
open Five Vert

/-! A word has bit positions 0,...,4. A set bit denotes a negative sign.
Write χ for an observed character and use integer polynomials until the
expectation step. The vertex flag in Vert.live is a redraw indicator. -/
def pm (b : Bool) : ℤ := if b then -1 else 1

def code (w : Word) : ℕ :=
  w.u₀.toNat + 2*w.u₁.toNat + 4*w.v₂.toNat + 8*w.v₃.toNat + 16*w.v₄.toNat

def χ (w : Word) (s : ℕ) : ℤ := pm (odd (s &&& code w))

def splitMasks : List ℕ := [5,6,9,10,17,18,29,30]
def representatives : List ℕ := [0,2,8,10,16,18,24,26]
def sb (v s : ℕ) : ℤ := if live true v s then 1 else 0

def sumAt (w : ℕ) (d : ℕ → ℤ) : ℤ :=
  (splitMasks.map fun m => pm (odd (m &&& w))*d m).sum

def rows (d : ℕ → ℤ) := representatives.map (fun w => sumAt w d)

theorem filter_expand (v w : ℕ) (l : List ℕ) :
    ((l.filter (live true v)).map (fun m => pm (odd (m &&& w)))).sum =
      (l.map fun m => pm (odd (m &&& w))*sb v m).sum := by
  induction l with
  | nil => rfl
  | cons m l ih =>
    cases e : live true v m <;> simp [List.filter,e,sb,ih]

theorem form_eq (v : ℕ) : form v = rows (sb v) := by
  change (representatives.map (fun w =>
    ((splitMasks.filter (live true v)).map (fun m => pm (odd (m &&& w)))).sum)) = _
  simp only [filter_expand,rows,sumAt]

def spike : ℕ → ℕ → ℤ → List ℤ
  | 0, _, _ => []
  | k+1, 0, t => t :: List.replicate k 0
  | k+1, i+1, t => 0 :: spike k i t

theorem dot_zero (n k : ℕ) : dot n (List.replicate k 0) = 0 := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => simp only [List.replicate_succ,dot,ih,neg_zero,ite_self,add_zero]

theorem dot_spike (n k i : ℕ) (t : ℤ) (h : i < k) :
    dot n (spike k i t) = pm (n.testBit i)*t := by
  induction k generalizing i n with
  | zero => omega
  | succ k ih =>
    cases i with
    | zero =>
      rw [spike,dot,dot_zero,Nat.and_one_is_mod,Nat.testBit_zero]
      by_cases e : n % 2 = 1 <;> simp [e,pm]
    | succ i =>
      simp only [spike,dot,neg_zero,ite_self,zero_add,Nat.testBit_succ,Nat.shiftRight_one]
      exact ih _ _ (by omega)

/- The eight odd-odd characters separate the eight normalized words.
Each actual word contributes to exactly its own row. -/
set_option maxHeartbeats 1200000 in
theorem split_spike (w : Word) :
    rows (χ w) = spike 8 (Five.index w) (8*pm w.u₀*pm w.v₂) := by
  rcases w with ⟨a,b,c,d,e⟩
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> decide +kernel

theorem pm_cast (b : Bool) : (pm b : ℝ) = sign b := by
  cases b <;> norm_num [pm,sign]

theorem split_point (n : ℕ) (w : Word) :
    (dot n (rows (χ w)) : ℝ) = 8*decode n w := by
  rw [split_spike,dot_spike _ _ _ _ (Five.row w).1]
  simp only [decode,Int.cast_mul,pm_cast,Int.cast_ofNat]
  ring

/- Direct majority pairs, in the order used in Vert.pairs. -/
def firstRule (j : ℕ) := [19,31,2,1,13,1,2,8].getD j 0
def secondRule (j : ℕ) := [19,31,31,31,19,1,2,19].getD j 0

def tally (r : ℕ) (w : Word) : ℤ :=
  (if r.testBit 0 then pm w.u₀ else 0) + (if r.testBit 1 then pm w.u₁ else 0) +
  (if r.testBit 2 then pm w.v₂ else 0) + (if r.testBit 3 then pm w.v₃ else 0) +
  (if r.testBit 4 then pm w.v₄ else 0)

def votes₁ (j : ℕ) (w : Word) : ℝ := tally (firstRule j) w
def votes₂ (j : ℕ) (w : Word) : ℝ := tally (secondRule j) w
def winner (r : ℕ) (w : Word) : ℤ := if tally r w < 0 then -1 else 1

def threeA (d : ℕ → ℤ) := 4*(d 1+d 2+d 16-d 19)
def threeC (d : ℕ → ℤ) := 4*(d 1+d 4+d 8-d 13)
def allFive (d : ℕ → ℤ) :=
  3*(d 1+d 2+d 4+d 8+d 16)-
    (d 7+d 11+d 13+d 14+d 19+d 21+d 22+d 25+d 26+d 28)+3*d 31

def dm (j : ℕ) (d : ℕ → ℤ) :=
  let a := threeA d
  let b := allFive d
  let c := threeC d
  [a+a,b+b,8*d 2+b,8*d 1+b,c+a,16*d 1,16*d 2,8*d 8+a].getD j 0

theorem pairs_eq (v j : ℕ) : (pairs v).getD j 0 = dm j (survives v) := rfl

/- Majority Fourier coefficients on all five-sign observations. -/
set_option maxHeartbeats 1200000 in
theorem majority_characters (w : Word) :
    threeA (χ w) = 8*winner 19 w ∧ allFive (χ w) = 8*winner 31 w ∧
    threeC (χ w) = 8*winner 13 w ∧ χ w 1 = winner 1 w ∧
    χ w 2 = winner 2 w ∧ χ w 8 = winner 8 w := by
  rcases w with ⟨a,b,c,d,e⟩
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> decide +kernel

theorem eight_cases (j : ℕ) (h : j < 8) :
    j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 := by omega

theorem majority_pair (w : Word) (j : ℕ) (h : j < 8) :
    dm j (χ w) = 8*(winner (firstRule j) w + winner (secondRule j) w) := by
  obtain ⟨a,b,c,d,e,f⟩ := majority_characters w
  rcases eight_cases j h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [dm,firstRule,secondRule,List.getD_cons_zero,List.getD_cons_succ] <;>
    linarith only [a,b,c,d,e,f]

theorem cast_winner (r : ℕ) (w : Word) : (winner r w : ℝ) = majority (tally r w) := by
  simp [winner,majority,sign]

theorem direct_point (j : ℕ) (h : j < 8) (w : Word) :
    (dm j (χ w) : ℝ) = 16*mixed (votes₁ j w) (votes₂ j w) := by
  rw [majority_pair w j h]
  simp only [Int.cast_mul, Int.cast_add, Int.cast_ofNat, cast_winner, mixed, votes₁, votes₂]
  ring

/- Move a linear polynomial through the two averages. -/
theorem blend_add (ts : List ℝ) (f g : ℕ → ℝ) :
    blend ts (fun i => f i + g i) = blend ts f + blend ts g := by
  induction ts generalizing f g with
  | nil => rfl
  | cons t ts ih =>
    simp only [blend,ih]
    ring

theorem blend_scale (ts : List ℝ) (r : ℝ) (f : ℕ → ℝ) :
    blend ts (fun i => r * f i) = r * blend ts f := by
  induction ts generalizing f with
  | nil => rfl
  | cons t ts ih =>
    simp only [blend,ih]
    ring

theorem blend_zero (ts : List ℝ) : blend ts (fun _ => 0) = 0 := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp only [blend,ih,mul_zero,add_zero]

structure Frame where
  ts : List ℝ
  A : Avg Word
  contrast : Word → ℝ
  flag : ℕ → ℕ → ℤ

def Frame.Fits (F : Frame) (P : (ℕ → ℤ) → ℤ) : Prop :=
  blend F.ts (fun i => (P (F.flag i) : ℝ)) =
    F.A.ev (fun w => (P (χ w) : ℝ) * F.contrast w)

namespace Frame
variable {F : Frame} {P R : (ℕ → ℤ) → ℤ}

theorem zero (F : Frame) : F.Fits (fun _ => 0) := by
  simp only [Fits,Int.cast_zero,zero_mul,F.A.const,blend_zero]

theorem plus (p : F.Fits P) (r : F.Fits R) : F.Fits (fun d => P d+R d) := by
  unfold Fits at *
  simp only [Int.cast_add,add_mul,F.A.add,blend_add,p,r]

theorem times (k : ℤ) (p : F.Fits P) : F.Fits (fun d => k*P d) := by
  unfold Fits at *
  simp only [Int.cast_mul,mul_assoc,F.A.smul,blend_scale,p]

theorem minus (p : F.Fits P) (r : F.Fits R) : F.Fits (fun d => P d-R d) := by
  simpa only [neg_one_mul,← sub_eq_add_neg] using plus p (times (-1) r)

/-- Each character here is tested only against its own observation
experiment. The direct moments use odd sets. The split moments use
sets of odd cardinality within each of the two groups. -/
def Matches (F : Frame) (ms : List ℕ) : Prop :=
  ∀ s ∈ ms, F.Fits (fun d => d s)

theorem at_word (ms : List ℕ) (h : F.Matches ms) (w : ℕ) :
    F.Fits (fun d => (ms.map fun m => pm (odd (m &&& w))*d m).sum) := by
  induction ms with
  | nil => exact zero F
  | cons m ms ih =>
    simp only [List.map_cons,List.sum_cons]
    exact plus (times _ (h m (by simp))) (ih fun s u => h s (List.mem_cons_of_mem _ u))

theorem at_table (h : F.Matches splitMasks) (n : ℕ) (ws : List ℕ) :
    F.Fits (fun d => dot n (ws.map (fun w => sumAt w d))) := by
  induction ws generalizing n with
  | nil => exact zero F
  | cons w ws ih =>
    simp only [List.map_cons,dot]
    have t : F.Fits (sumAt w) := at_word splitMasks h w
    by_cases b : n &&& 1 = 1
    · simp only [if_pos b]
      have l : F.Fits (fun d => -sumAt w d) := by simpa only [neg_one_mul] using times (-1) t
      exact plus l (ih _)
    · simp only [if_neg b]
      exact plus t (ih _)

def directMasks : List ℕ :=
  [1,2,4,8,16,7,11,13,14,19,21,22,25,26,28,31]

theorem at_pair (h : F.Matches directMasks) (j : ℕ) (hj : j < 8) :
    F.Fits (dm j) := by
  have a : F.Fits threeA := times _ (minus
    (plus (plus (h 1 (by decide)) (h 2 (by decide))) (h 16 (by decide))) (h 19 (by decide)))
  have c : F.Fits threeC := times _ (minus
    (plus (plus (h 1 (by decide)) (h 4 (by decide))) (h 8 (by decide))) (h 13 (by decide)))
  have b : F.Fits allFive := by
    unfold allFive
    refine plus (minus (times 3 ?_) ?_) (times 3 ?_)
    all_goals repeat' first | apply plus | exact h _ (by decide)
  rcases eight_cases j hj with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact plus a a
  · exact plus b b
  · exact plus (times 8 (h 2 (by decide))) b
  · exact plus (times 8 (h 1 (by decide))) b
  · exact plus c a
  · exact times 16 (h 1 (by decide))
  · exact times 16 (h 2 (by decide))
  · exact plus (times 8 (h 8 (by decide))) a

end Frame

/-- These two sets of character identities are the observation-law
inputs. Set bits in the vertex index indicate redraws. -/
def SplitInput (k : ℕ) (A : Avg Word) (B : Word → ℝ) (ts : List ℝ) : Prop :=
  ∀ s ∈ splitMasks, blend ts (fun i => (sb (128*k+i) s : ℝ)) =
    A.ev (fun w => (χ w s : ℝ)*B w)

def DirectInput (k : ℕ) (A : Avg Word) (D : Word → ℝ) (ts : List ℝ) : Prop :=
  ∀ s ∈ Frame.directMasks, blend ts (fun i => (survives (128*k+i) s : ℝ)) =
    A.ev (fun w => (χ w s : ℝ)*D w)

theorem split_identity {k : ℕ} {A : Avg Word} {B : Word → ℝ} {ts : List ℝ}
    (h : SplitInput k A B ts) (n : ℕ) :
    blend ts (fun i => 2*(dot n (form (128*k+i)) : ℝ)) =
    16*A.ev (fun w => decode n w*B w) := by
  let F : Frame := ⟨ts,A,B,fun i => sb (128*k+i)⟩
  have m : F.Matches splitMasks := h
  have z : blend ts (fun i => (dot n (rows (sb (128*k+i))) : ℝ)) =
      A.ev (fun w => (dot n (rows (χ w)) : ℝ)*B w) :=
    Frame.at_table m n representatives
  simp only [form_eq,blend_scale,z,split_point,mul_assoc,A.smul]
  ring

theorem direct_identity {k : ℕ} {A : Avg Word} {D : Word → ℝ} {ts : List ℝ}
    (h : DirectInput k A D ts) (j : ℕ) (hj : j < 8) :
    blend ts (fun i => ((pairs (128*k+i)).getD j 0 : ℝ)) =
    16*A.ev (fun w => mixed (votes₁ j w) (votes₂ j w)*D w) := by
  let F : Frame := ⟨ts,A,D,fun i => survives (128*k+i)⟩
  have m : F.Matches Frame.directMasks := h
  have z : blend ts (fun i => (dm j (survives (128*k+i)) : ℝ)) =
      A.ev (fun w => (dm j (χ w) : ℝ)*D w) :=
    Frame.at_pair m j hj
  simp only [pairs_eq,z,direct_point j hj,mul_assoc,A.smul]

theorem reduced_comparison (k : ℕ) (A : Avg Word) (B D : Word → ℝ) (ts : List ℝ)
    (len : ts.length = 7) (ok : ∀ t ∈ ts, 0 ≤ t ∧ t ≤ 1) (o : OddBoth B)
    (hs : SplitInput k A B ts) (hd : DirectInput k A D ts)
    (cert : ∀ n < 256, ∃ j < 8, ∀ i < 128,
      2*dot n (form (128*k+i)) ≤ (pairs (128*k+i)).getD j 0) :
    A.ev (fun w => |B w|) ≤ A.ev (fun w => |D w|) :=
  sufficient A B D votes₁ votes₂ ts len ok
    (fun n i => dot n (form (128*k+i))) (fun j i => (pairs (128*k+i)).getD j 0)
    o (fun n _ => split_identity hs n) (direct_identity hd) cert

end Coins.Walsh
