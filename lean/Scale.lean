import Conclusions
noncomputable section
namespace Coins

/-! Radial reduction of a binary root. Fixed coordinate labels and direct
reports use the same finite set of words with the uniform reference law.
Row coefficients are likelihoods before posterior normalization. -/

inductive ScaleTree
  | leaf (first : Bool)
  | step (t : ℝ) (child : ScaleTree)
  | fork (left right : ScaleTree)

def ScaleTree.legal : ScaleTree → Prop
  | .leaf _ => True
  | .step t x => 0 ≤ t ∧ t ≤ 1 ∧ x.legal
  | .fork x y => x.legal ∧ y.legal

def ScaleTree.words : ScaleTree → Type
  | .leaf _ => Bool
  | .step _ x => x.words
  | .fork x y => x.words × y.words

def scaleBit : Avg Bool where
  ev := fun f => (f true + f false)/2
  add := by intro f g; ring
  smul := by intro a f; ring
  const := by intro a; ring
  mono := by intro f g h; linarith only [h true,h false]

def ScaleTree.avg : (T : ScaleTree) → Avg T.words
  | .leaf _ => scaleBit
  | .step _ x => x.avg
  | .fork x y => x.avg.prod y.avg

def scaleSign (b : Bool) : ℝ := if b then 1 else -1

/-- In split mode, true labels ask U and false labels ask V.
In direct mode every leaf asks X. The answer true denotes +1. -/
def ScaleTree.obs : (T : ScaleTree) → Bool → T.words → Row
  | .leaf first, split, b =>
    let s : ℝ := scaleSign b
    if split then (if first then askU s else askV s) else askX s
  | .step t x, split, b => pass t (x.obs split b)
  | .fork x y, split, b => tensor (x.obs split b.1) (y.obs split b.2)

theorem ScaleTree.normal (T : ScaleTree) (split : Bool) (i j : ℝ)
    (hi : i^2 = 1) (hj : j^2 = 1) :
    T.avg.ev (fun b => atSpin (T.obs split b) i j) = 1 := by
  induction T generalizing i j with
  | leaf first =>
    cases split <;> cases first <;>
      simp [avg,scaleBit,obs,scaleSign,askU,askV,askX,atSpin] <;> ring
  | step t x ih =>
    change x.avg.ev (fun b => atSpin (pass t (x.obs split b)) i j) = 1
    simp only [edge]
    simp only [div_eq_inv_mul,
      x.avg.add,x.avg.smul,ih i j hi hj,ih 1 1 (by norm_num) (by norm_num),
      ih 1 (-1) (by norm_num) (by norm_num),ih (-1) 1 (by norm_num) (by norm_num),
      ih (-1) (-1) (by norm_num) (by norm_num)]
    ring
  | fork x y ix iy =>
    simp only [avg,obs,Avg.prod,fun p q => independent p q i j hi hj,
      y.avg.smul,iy i j hi hj,mul_one,ix i j hi hj]

theorem ScaleTree.nonnegative (T : ScaleTree) (ok : T.legal) (split : Bool)
    (b : T.words) (i j : ℝ) (hi : i^2 = 1) (hj : j^2 = 1) :
    0 ≤ atSpin (T.obs split b) i j := by
  induction T generalizing i j with
  | leaf first =>
    change Bool at b
    rcases either_sign hi with rfl|rfl <;> rcases either_sign hj with rfl|rfl <;>
      cases b <;> cases split <;> cases first <;> norm_num [obs,scaleSign,atSpin,askU,askV,askX]
  | step t x ih =>
    obtain ⟨pt,ht,hx⟩ := ok
    rw [obs,edge]
    have a := ih hx b
    exact add_nonneg (mul_nonneg pt (a i j hi hj))
      (div_nonneg (mul_nonneg (sub_nonneg.mpr ht)
        (add_nonneg (add_nonneg (add_nonneg (a 1 1 (by norm_num) (by norm_num))
          (a 1 (-1) (by norm_num) (by norm_num))) (a (-1) 1 (by norm_num) (by norm_num)))
          (a (-1) (-1) (by norm_num) (by norm_num)))) (by norm_num))
  | fork x y ix iy =>
    rw [obs,independent _ _ _ _ hi hj]
    exact mul_nonneg (ix ok.1 b.1 i j hi hj) (iy ok.2 b.2 i j hi hj)

def ScaleTree.corr (T : ScaleTree) (split : Bool) :=
  T.avg.ev (fun b => |(T.obs split b).w|)

def ScaleTree.success (T : ScaleTree) (split : Bool) :=
  T.avg.ev fun b =>
    let x := T.obs split b
    max (atSpin x 1 1 + atSpin x (-1) (-1)) (atSpin x 1 (-1) + atSpin x (-1) 1) / 4

theorem ScaleTree.mass_one (T : ScaleTree) (split : Bool) :
    T.avg.ev (fun b => (T.obs split b).mass) = 1 := by
  have a := T.normal split 1 1 (by norm_num) (by norm_num)
  have b := T.normal split 1 (-1) (by norm_num) (by norm_num)
  have c := T.normal split (-1) 1 (by norm_num) (by norm_num)
  have d := T.normal split (-1) (-1) (by norm_num) (by norm_num)
  simp only [atSpin,T.avg.add,T.avg.smul] at a b c d
  linarith only [a,b,c,d]

theorem ScaleTree.bayes (T : ScaleTree) (split : Bool) :
    T.success split = (1 + T.corr split)/2 := by
  have m := T.mass_one split
  simp only [success,bit_bayes]
  simp only [div_eq_inv_mul,T.avg.smul,T.avg.add,m,corr]

def scaleReflect (p : Row) : Row := ⟨p.mass,-p.u,-p.v,p.w⟩

theorem scale_reflect_tensor (p q : Row) :
    scaleReflect (tensor p q) = tensor (scaleReflect p) (scaleReflect q) := by
  simp only [scaleReflect,tensor,Row.mk.injEq]
  repeat' first | constructor | ring

theorem scale_reflect_pass (t : ℝ) (p : Row) :
    scaleReflect (pass t p) = pass t (scaleReflect p) := by
  simp [scaleReflect,pass]

/-- Flipping both coordinates across an entire subtree permutes the
reference words, for any placement of labels. -/
theorem ScaleTree.reflect (T : ScaleTree) (f : Row → ℝ) :
    T.avg.ev (fun b => f (scaleReflect (T.obs true b))) =
    T.avg.ev (fun b => f (T.obs true b)) := by
  induction T generalizing f with
  | leaf first =>
    cases first <;> simp [avg,scaleBit,obs,scaleSign,askU,askV,scaleReflect] <;> ring
  | step t x ih =>
    simp only [avg,obs,scale_reflect_pass]
    exact ih (fun p => f (pass t p))
  | fork x y ix iy =>
    have a (p : Row) := iy (fun q => f (tensor (scaleReflect p) q))
    simp only [avg,obs,Avg.prod,scale_reflect_tensor,a]
    exact ix (fun p => y.avg.ev (fun b => f (tensor p (y.obs true b))))

theorem ScaleTree.product_only (T : ScaleTree) (b : T.words) :
    (T.obs false b).u = 0 ∧ (T.obs false b).v = 0 := by
  induction T with
  | leaf first => simp [obs,askX]
  | step t x ih => simp [obs,pass,ih b]
  | fork x y ix iy => simp [obs,tensor,ix b.1,iy b.2]

def scaleW (t u : ℝ) (p q : Row) := (tensor (pass t p) (pass u q)).w

theorem scale_components (p q : Row) (t u h : ℝ) :
    scaleW (h*t) (h*u) p q =
      h*(t*p.w*q.mass+u*p.mass*q.w)+h^2*t*u*(p.u*q.v+p.v*q.u) := by
  unfold scaleW tensor pass
  ring

/-- Average the two endpoint expressions with weights (1+h)/2 and
(1-h)/2. The two linear terms agree and the two cross terms cancel at h=0. -/
theorem scale_segment (p q : Row) (t u h : ℝ) (lo : 0 ≤ h) (hi : h ≤ 1) :
    |scaleW (h*t) (h*u) p q| ≤ h * (((1+h)/2)*|scaleW t u p q| +
      ((1-h)/2)*|scaleW t u p (scaleReflect q)|) := by
  have e : scaleW (h*t) (h*u) p q = h * (((1+h)/2)*scaleW t u p q +
      ((1-h)/2)*scaleW t u p (scaleReflect q)) := by
    rw [scale_components]
    unfold scaleW tensor pass scaleReflect
    ring
  rw [e,abs_mul,abs_of_nonneg lo]
  apply mul_le_mul_of_nonneg_left _ lo
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg (show 0 ≤ (1+h)/2 by linarith),
    abs_of_nonneg (show 0 ≤ (1-h)/2 by linarith)]

def ScaleTree.root (x y : ScaleTree) (t u : ℝ) := fork (step t x) (step u y)

theorem ScaleTree.root_corr (x y : ScaleTree) (t u : ℝ) (split : Bool) :
    (x.root y t u).corr split =
      (x.avg.prod y.avg).ev (fun z => |scaleW t u (x.obs split z.1) (y.obs split z.2)|) := by
  rfl

theorem ScaleTree.direct_scale (x y : ScaleTree) (t u h : ℝ) (lo : 0 ≤ h) :
    (x.root y (h*t) (h*u)).corr false = h * (x.root y t u).corr false := by
  rw [root_corr,root_corr,← (x.avg.prod y.avg).smul]
  apply congrArg (x.avg.prod y.avg).ev
  funext z
  have e : scaleW (h*t) (h*u) (x.obs false z.1) (y.obs false z.2) =
      h*scaleW t u (x.obs false z.1) (y.obs false z.2) := by
    rw [scale_components]
    simp only [scaleW,tensor,pass,x.product_only z.1]
    ring
  rw [e,abs_mul,abs_of_nonneg lo]

theorem ScaleTree.split_scale (x y : ScaleTree) (t u h : ℝ) (lo : 0 ≤ h) (hi : h ≤ 1) :
    (x.root y (h*t) (h*u)).corr true ≤ h * (x.root y t u).corr true := by
  rw [root_corr,root_corr]
  let A := x.avg.prod y.avg
  have r : A.ev (fun z => |scaleW t u (x.obs true z.1) (scaleReflect (y.obs true z.2))|) =
      A.ev (fun z => |scaleW t u (x.obs true z.1) (y.obs true z.2)|) := by
    apply congrArg x.avg.ev
    funext i
    exact y.reflect (fun q => |scaleW t u (x.obs true i) q|)
  have a := A.mono (fun z => scale_segment (x.obs true z.1) (y.obs true z.2) t u h lo hi)
  rw [A.smul,A.add,A.smul,A.smul,r] at a
  refine a.trans ?_
  ring_nf
  exact le_rfl

/-- The affine direct identity and the one-sided split comparison stated
for optimal success probabilities, with the common baseline removed. -/
theorem ScaleTree.success_scale (x y : ScaleTree) (t u h : ℝ) (lo : 0 ≤ h) (hi : h ≤ 1) :
    (x.root y (h*t) (h*u)).success false - 1/2 = h*((x.root y t u).success false - 1/2) ∧
    (x.root y (h*t) (h*u)).success true - 1/2 ≤ h*((x.root y t u).success true - 1/2) := by
  simp only [bayes]
  constructor
  · rw [x.direct_scale y t u h lo]
    ring
  · linarith only [x.split_scale y t u h lo hi]

/-- Normalize with the larger root strength. If both vanish, either
endpoint is equivalent after multiplying by zero. -/
theorem scale_direction (t u : ℝ) (pt : 0 ≤ t) (pu : 0 ≤ u) (ht : t ≤ 1) (hu : u ≤ 1) :
    ∃ h a b : ℝ, 0 ≤ h ∧ h ≤ 1 ∧ 0 ≤ a ∧ a ≤ 1 ∧ 0 ≤ b ∧ b ≤ 1 ∧
      (a=1 ∨ b=1) ∧ t=h*a ∧ u=h*b := by
  let h := max t u
  have t' : t ≤ h := le_max_left _ _
  have u' : u ≤ h := le_max_right _ _
  have hi : h ≤ 1 := max_le ht hu
  rcases (pt.trans t').eq_or_lt with e|p
  · exact ⟨0,1,1,le_rfl,zero_le_one,zero_le_one,le_rfl,zero_le_one,le_rfl,
      Or.inl rfl,by linarith,by linarith⟩
  refine ⟨h,t/h,u/h,p.le,hi,div_nonneg pt p.le,(div_le_iff₀ p).mpr (by simpa using t'),
    div_nonneg pu p.le,(div_le_iff₀ p).mpr (by simpa using u'),?_,?_,?_⟩
  · rcases le_total t u with a|a
    · right; exact (div_eq_iff p.ne').mpr (by simp [h,max_eq_right a])
    · left; exact (div_eq_iff p.ne').mpr (by simp [h,max_eq_left a])
  · exact (mul_div_cancel₀ t p.ne').symm
  · exact (mul_div_cancel₀ u p.ne').symm

/-- To rule out a reversal at a binary root, it suffices to rule it out
on the two sides of the parameter square that have a perfect edge.
The shape, lower edge parameters and all leaf labels remain fixed. -/
theorem ScaleTree.reduce_root (x y : ScaleTree) (t u : ℝ)
    (pt : 0 ≤ t) (pu : 0 ≤ u) (ht : t ≤ 1) (hu : u ≤ 1)
    (check : ∀ a b : ℝ, 0 ≤ a → a ≤ 1 → 0 ≤ b → b ≤ 1 → (a=1 ∨ b=1) →
      (x.root y a b).success true ≤ (x.root y a b).success false) :
    (x.root y t u).success true ≤ (x.root y t u).success false := by
  obtain ⟨h,a,b,p,q,r,s,v,w,e,rfl,rfl⟩ := scale_direction t u pt pu ht hu
  obtain ⟨i,j⟩ := x.success_scale y a b h p q
  linarith only [i,j,mul_le_mul_of_nonneg_left (check a b r s v w e) p]

/-- Unary root edges multiply either advantage by the same factor. -/
theorem ScaleTree.unary (x : ScaleTree) (t : ℝ) (lo : 0 ≤ t) (split : Bool) :
    (step t x).success split - 1/2 = t*(x.success split - 1/2) := by
  rw [bayes,bayes]
  have e : (step t x).corr split = t*x.corr split := by
    change x.avg.ev (fun b => |t*(x.obs split b).w|) = _
    simp only [abs_mul,abs_of_nonneg lo,x.avg.smul,corr]
  rw [e]
  ring

/-- A perfect step can be removed without changing the reference law
or the score, including when the next operation is another fork. -/
theorem ScaleTree.contract (x y : ScaleTree) (t : ℝ) (split : Bool) :
    (x.root y 1 t).success split = (fork x (step t y)).success split ∧
    (x.root y t 1).success split = (fork (step t x) y).success split := by
  have a (p : Row) : pass 1 p = p := by simp [pass]
  simp only [bayes,corr,root,avg,obs,a]
  exact ⟨rfl,rfl⟩

theorem ScaleTree.row_bounds (T : ScaleTree) (ok : T.legal) (split : Bool) (b : T.words) :
    0 ≤ (T.obs split b).mass ∧ |(T.obs split b).w| ≤ (T.obs split b).mass := by
  have a := T.nonnegative ok split b
  have h : (T.obs split b).valid := ⟨a 1 1 (by norm_num) (by norm_num),
    a 1 (-1) (by norm_num) (by norm_num),a (-1) 1 (by norm_num) (by norm_num),
    a (-1) (-1) (by norm_num) (by norm_num)⟩
  exact ⟨(row_bound h).1,(row_bound h).2.2.2⟩

theorem ScaleTree.perfect_report (T : ScaleTree) (ok : T.legal)
    (perfect : ∀ b, (T.obs false b).w = (T.obs false b).mass ∨
      (T.obs false b).w = -(T.obs false b).mass) :
    T.success true ≤ T.success false ∧ T.success false = 1 := by
  have a : T.corr true ≤ 1 := (T.avg.mono (fun b => (T.row_bounds ok true b).2)).trans
    (T.mass_one true).le
  have e (b : T.words) : |(T.obs false b).w| = (T.obs false b).mass := by
    have p := (T.row_bounds ok false b).1
    rcases perfect b with h|h
    · rw [h,abs_of_nonneg p]
    · rw [h,abs_neg,abs_of_nonneg p]
  have d : T.corr false = 1 := by simp only [corr,e,T.mass_one false]
  rw [bayes,bayes,d]
  constructor <;> linarith only [a]

/-- At the boundary of the parameter square, a perfect edge ending in
a single report already gives the direct experiment success one. -/
theorem ScaleTree.perfect_leaf (x : ScaleTree) (label : Bool) (ok : x.legal) :
    (fork (leaf label) x).success true ≤ (fork (leaf label) x).success false ∧
    (fork x (leaf label)).success true ≤ (fork x (leaf label)).success false := by
  constructor
  · refine (perfect_report (fork (leaf label) x) ⟨trivial,ok⟩ ?_).1
    rintro ⟨b,w⟩
    change Bool at b
    cases b
    · right; simp [obs,askX,scaleSign,tensor]; ring
    · left; simp [obs,askX,scaleSign,tensor]
  · refine (perfect_report (fork x (leaf label)) ⟨ok,trivial⟩ ?_).1
    rintro ⟨w,b⟩
    change Bool at b
    cases b
    · right; simp [obs,askX,scaleSign,tensor]
    · left; simp [obs,askX,scaleSign,tensor]; ring

end Coins
