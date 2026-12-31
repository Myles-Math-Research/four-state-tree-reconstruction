import Conclusions
noncomputable section
namespace Coins
namespace Cherry

/-! Collapse two sibling answers to one effective answer and a public label.
All rows use densities relative to independent uniform signs. The context
contains the fixed observations on the rest of the tree. -/

inductive Color
  | first
  | second
  | direct

def Color.row (c : Color) (a : ℝ) : Row :=
  match c with
  | .first => askU a
  | .second => askV a
  | .direct => askX a

def stretch (a : ℝ) (x : Row) : Row := ⟨a*x.mass,a*x.u,a*x.v,a*x.w⟩
def mid (x y : Row) : Row :=
  ⟨(x.mass+y.mass)/2,(x.u+y.u)/2,(x.v+y.v)/2,(x.w+y.w)/2⟩

inductive Context
  | root
  | edge (t : ℝ) (k : Context)
  | left (y : Row) (k : Context)
  | right (y : Row) (k : Context)

def Context.run : Context → Row → Row
  | .root,x => x
  | .edge t k,x => k.run (pass t x)
  | .left y k,x => k.run (tensor x y)
  | .right y k,x => k.run (tensor y x)

theorem Context.homogeneous (k : Context) (w : ℝ) (x : Row) :
    k.run (stretch w x) = stretch w (k.run x) := by
  induction k generalizing x with
  | root => rfl
  | edge t k ih =>
    rw [run,run,← ih]
    congr 1
    simp only [stretch,pass,Row.mk.injEq]
    repeat' first | constructor | ring
  | left y k ih =>
    rw [run,run,← ih]
    congr 1
    simp only [stretch,tensor,Row.mk.injEq]
    repeat' first | constructor | ring
  | right y k ih =>
    rw [run,run,← ih]
    congr 1
    simp only [stretch,tensor,Row.mk.injEq]
    repeat' first | constructor | ring

theorem Context.midpoint (k : Context) (x y : Row) :
    k.run (mid x y) = mid (k.run x) (k.run y) := by
  induction k generalizing x y with
  | root => rfl
  | edge t k ih =>
    rw [run,run,run,← ih]
    congr 1
    simp only [mid,pass,Row.mk.injEq]
    repeat' first | constructor | ring
  | left z k ih =>
    rw [run,run,run,← ih]
    congr 1
    simp only [mid,tensor,Row.mk.injEq]
    repeat' first | constructor | ring
  | right z k ih =>
    rw [run,run,run,← ih]
    congr 1
    simp only [mid,tensor,Row.mk.injEq]
    repeat' first | constructor | ring

def den (a b τ : ℝ) := 1+τ*a*b
def label (a b τ : ℝ) := den a b τ/2
def gain (a b τ : ℝ) := (a+τ*b)/den a b τ
def strength (r a b τ : ℝ) := r*|gain a b τ|
def pair (c : Color) (r a b : ℝ) := pass r (tensor (c.row a) (c.row b))

theorem label_sum (a b : ℝ) : label a b 1 + label a b (-1) = 1 := by
  unfold label den
  ring

theorem bounds (a b τ : ℝ) (la : 0 ≤ a) (ha : a ≤ 1)
    (lb : 0 ≤ b) (hb : b ≤ 1) (ht : τ^2=1) :
    0 ≤ den a b τ ∧ |a+τ*b| ≤ den a b τ ∧ |gain a b τ| ≤ 1 ∧
    den a b τ*gain a b τ = a+τ*b := by
  have bound : |a+τ*b| ≤ den a b τ := by
    have p : 0 ≤ 1-a := sub_nonneg.mpr ha
    have q : 0 ≤ 1-b := sub_nonneg.mpr hb
    have s : 0 ≤ 1+a := by linarith only [la]
    have t : 0 ≤ 1+b := by linarith only [lb]
    unfold den
    rcases either_sign ht with rfl | rfl <;> rw [abs_le] <;> constructor <;>
      linarith only [mul_nonneg p q,mul_nonneg s t,mul_nonneg p t,mul_nonneg q s]
  have z := (abs_nonneg _).trans bound
  exact ⟨z,bound,normalize _ _ z bound⟩

theorem effective (r a b τ : ℝ) (lr : 0 ≤ r) (hr : r ≤ 1)
    (la : 0 ≤ a) (ha : a ≤ 1) (lb : 0 ≤ b) (hb : b ≤ 1) (ht : τ^2=1) :
    0 ≤ label a b τ ∧ 0 ≤ strength r a b τ ∧ strength r a b τ ≤ 1 := by
  obtain ⟨p,_,q,_⟩ := bounds a b τ la ha lb hb ht
  exact ⟨div_nonneg p (by norm_num),mul_nonneg lr (abs_nonneg _),
    (mul_le_of_le_one_right lr q).trans hr⟩

/-- A zero label weight makes both outcomes impossible. No conditioning
on an event of probability zero is needed. -/
theorem impossible (c : Color) (r a b τ : ℝ) (la : 0 ≤ a) (ha : a ≤ 1)
    (lb : 0 ≤ b) (hb : b ≤ 1) (ht : τ^2=1) (z : den a b τ = 0) :
    gain a b τ = 0 ∧ pair c r a (τ*b) = ⟨0,0,0,0⟩ ∧
      pair c r (-a) (-(τ*b)) = ⟨0,0,0,0⟩ := by
  have h := (bounds a b τ la ha lb hb ht).2.1
  rw [z] at h
  have u := abs_nonpos_iff.mp h
  refine ⟨by simp [gain,z],?_⟩
  unfold den at z
  cases c <;> simp only [pair,Color.row,askU,askV,askX,tensor,pass,Row.mk.injEq] <;>
    repeat' first | constructor | linarith only [z,congrArg (fun v => r*v) u]

/-- Factorization for a fixed first answer s and second answer τs.
The common incoming channel r acts once on the signed correlation. -/
theorem decompose (c : Color) (r a b τ s : ℝ) (la : 0 ≤ a) (ha : a ≤ 1)
    (lb : 0 ≤ b) (hb : b ≤ 1) (ht : τ^2=1) (hs : s^2=1) :
    pair c r (s*a) (s*(τ*b)) = stretch (den a b τ) (c.row (s*(r*gain a b τ))) := by
  have u := (bounds a b τ la ha lb hb ht).2.2.2
  have v := congrArg (fun w => r*s*w) u
  have w := congrArg (fun t => t*(τ*a*b)) hs
  unfold den at v ⊢
  cases c <;> simp only [pair,Color.row,askU,askV,askX,tensor,pass,stretch,Row.mk.injEq] <;>
    repeat' first | constructor | linarith only [v,w]

/-- For every fixed outside transcript, the two possible pairs with the
specified product have total likelihood equal to the label weight times
the outside likelihood, for every root state. -/
theorem label_independent (k : Context) (c : Color) (r a b τ i j : ℝ) :
    (atSpin (k.run (pair c r a (τ*b))) i j +
      atSpin (k.run (pair c r (-a) (-(τ*b)))) i j)/4 =
      label a b τ * atSpin (k.run (askX 0)) i j := by
  have e : mid (pair c r a (τ*b)) (pair c r (-a) (-(τ*b))) =
      stretch (den a b τ) (askX 0) := by
    cases c <;> simp only [mid,pair,Color.row,askU,askV,askX,tensor,pass,den,stretch,Row.mk.injEq] <;>
      repeat' first | constructor | ring
  have t := congrArg k.run e
  rw [k.midpoint,k.homogeneous] at t
  have h := congrArg (fun q => atSpin q i j) t
  simp only [atSpin,mid,stretch] at h
  unfold label atSpin
  linarith only [h]

def excess (x : Row) :=
  max (atSpin x 1 1 + atSpin x (-1) (-1)) (atSpin x 1 (-1) + atSpin x (-1) 1)/4 - x.mass/2

theorem excess_exact (x : Row) : excess x = |x.w|/2 := by
  rw [excess,bit_bayes]
  ring

theorem excess_stretch (k : Context) (x : Row) (d : ℝ) (p : 0 ≤ d) :
    excess (k.run (stretch d x)) = d*excess (k.run x) := by
  rw [k.homogeneous,excess_exact,excess_exact]
  simp only [stretch,abs_mul,abs_of_nonneg p]
  ring

def single (k : Context) (c : Color) (t : ℝ) :=
  (excess (k.run (c.row t)) + excess (k.run (c.row (-t))))/2

def tagged (k : Context) (c : Color) (r a b τ : ℝ) :=
  (excess (k.run (pair c r a (τ*b))) + excess (k.run (pair c r (-a) (-(τ*b)))))/4

def original (k : Context) (c : Color) (r a b : ℝ) :=
  (excess (k.run (pair c r a b)) + excess (k.run (pair c r a (-b))) +
   excess (k.run (pair c r (-a) b)) + excess (k.run (pair c r (-a) (-b))))/4

theorem flip_answer (k : Context) (c : Color) (r x : ℝ) :
    single k c (r*x) = single k c (r*|x|) := by
  rcases le_total 0 x with h | h
  · rw [abs_of_nonneg h]
  rw [abs_of_nonpos h,mul_neg]
  simp only [single,neg_neg,add_comm]

theorem tagged_score (k : Context) (c : Color) (r a b τ : ℝ)
    (la : 0 ≤ a) (ha : a ≤ 1) (lb : 0 ≤ b) (hb : b ≤ 1) (ht : τ^2=1) :
    tagged k c r a b τ = label a b τ * single k c (strength r a b τ) := by
  have p := (bounds a b τ la ha lb hb ht).1
  have u := decompose c r a b τ 1 la ha lb hb ht (by norm_num)
  have v := decompose c r a b τ (-1) la ha lb hb ht (by norm_num)
  simp only [one_mul,neg_mul] at u v
  rw [tagged,u,v,excess_stretch _ _ _ p,excess_stretch _ _ _ p,strength,← flip_answer]
  unfold label single
  ring

theorem score_mix (k : Context) (c : Color) (r a b : ℝ)
    (la : 0 ≤ a) (ha : a ≤ 1) (lb : 0 ≤ b) (hb : b ≤ 1) :
    original k c r a b = label a b 1 * single k c (strength r a b 1) +
      label a b (-1) * single k c (strength r a b (-1)) := by
  rw [← tagged_score k c r a b 1 la ha lb hb (by norm_num),
    ← tagged_score k c r a b (-1) la ha lb hb (by norm_num)]
  simp only [original,tagged,neg_mul,one_mul,neg_neg]
  ring

variable {Ω : Type} (A : Avg Ω)

theorem mean_mix (K : Ω → Context) (c : Color) (r a b : ℝ)
    (la : 0 ≤ a) (ha : a ≤ 1) (lb : 0 ≤ b) (hb : b ≤ 1) :
    A.ev (fun o => original (K o) c r a b) =
      label a b 1 * A.ev (fun o => single (K o) c (strength r a b 1)) +
      label a b (-1) * A.ev (fun o => single (K o) c (strength r a b (-1))) := by
  simp only [fun k => score_mix k c r a b la ha lb hb,A.add,A.smul]

/-- The outside observations in the two designs can differ. Their reference
signs use the same uniform average. The hypothesis compares the smaller
tree for each effective terminal channel in [0,1]. -/
theorem reduce (K J : Ω → Context) (c : Color) (r a b : ℝ)
    (lr : 0 ≤ r) (hr : r ≤ 1) (la : 0 ≤ a) (ha : a ≤ 1) (lb : 0 ≤ b) (hb : b ≤ 1)
    (smaller : ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      A.ev (fun o => single (K o) c t) ≤ A.ev (fun o => single (J o) .direct t)) :
    A.ev (fun o => original (K o) c r a b) ≤ A.ev (fun o => original (J o) .direct r a b) := by
  rw [mean_mix A K c r a b la ha lb hb,mean_mix A J .direct r a b la ha lb hb]
  obtain ⟨p,u,v⟩ := effective r a b 1 lr hr la ha lb hb (by norm_num)
  obtain ⟨q,w,z⟩ := effective r a b (-1) lr hr la ha lb hb (by norm_num)
  exact add_le_add (mul_le_mul_of_nonneg_left (smaller _ u v) p)
    (mul_le_mul_of_nonneg_left (smaller _ w z) q)

end Cherry
end Coins
