import Mean
noncomputable section
namespace Coins

/-! A product of posterior experiments. Work relative to the product of
their observation marginals. The joint density equations also hold at zero. -/
structure Vec where
  i : ℝ
  j : ℝ
  k : ℝ

def Vec.energy (x : Vec) := size x.i x.j x.k
def Vec.cube (x : Vec) := x.i*x.j*x.k
def Vec.ok (x : Vec) := |x.i| ≤ 1 ∧ |x.j| ≤ 1 ∧ |x.k| ≤ 1

def tri (x y z : Vec) := x.cube + y.cube +
  x.j*x.k*(z.i-x.i)+x.i*x.k*(z.j-x.j)+x.i*x.j*(z.k-x.k)+
  y.j*y.k*(z.i-y.i)+y.i*y.k*(z.j-y.j)+y.i*y.j*(z.k-y.k)

def quart (x y z : Vec) := x.i^4 + y.i^4 + 4*x.i^3*(z.i-x.i)+4*y.i^3*(z.i-y.i)

structure Bayes (x y z : Vec) (d : ℝ) : Prop where
  bx : x.ok
  by' : y.ok
  bz : z.ok
  den : d=1+(x.i*y.i+x.j*y.j+x.k*y.k)
  lo : 0 ≤ d
  hi : d ≤ 4
  u : d*z.i = x.i+y.i+x.j*y.k+x.k*y.j
  v : d*z.j = x.j+y.j+x.i*y.k+x.k*y.i
  w : d*z.k = x.k+y.k+x.i*y.j+x.j*y.i

theorem vec_bounds (x : Vec) :
    x.i^2 ≤ x.energy ∧ x.j^2 ≤ x.energy ∧ x.k^2 ≤ x.energy ∧ 0 ≤ x.energy := by
  unfold Vec.energy size
  have a := sq_nonneg x.i
  have b := sq_nonneg x.j
  have c := sq_nonneg x.k
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩

theorem sum_two {x y : ℝ} (a : |x| ≤ 1) (b : |y| ≤ 1) :
    |x+y| ≤ 2 := le_trans (abs_add_le _ _) (by linarith)

theorem pointwise {x y z : Vec} {d : ℝ} (h : Bayes x y z d) :
    lin x.i x.j x.k y.i y.j y.k ≤ d*z.i^2 ∧
    lin x.k x.i x.j y.k y.i y.j ≤ d*z.k^2 ∧
    |d*z.cube - d*tri x y z| ≤ 400*(x.energy*y.energy) ∧
    d*z.i^4 - d*quart x y z ≤ 4000*(x.energy*y.energy) := by
  have hd := h.den
  have hd₂ : d=1+(x.j*y.j+x.i*y.i+x.k*y.k) := by linarith
  have hd₃ : d=1+(x.k*y.k+x.i*y.i+x.j*y.j) := by linarith
  refine ⟨?_,?_,?_⟩
  · rw [hd]
    exact tangent _ _ _ _ _ _ _ (hd ▸ h.lo) (hd ▸ h.u)
  · rw [hd₃]
    exact tangent _ _ _ _ _ _ _ (hd₃ ▸ h.lo) (hd₃ ▸ h.w)
  let M := x.energy * y.energy
  have e₁ : (z.i-x.i-y.i)^2 ≤ 4*M :=
    e2 _ x.j x.k _ y.j y.k _ h.bz.1 (hd ▸ h.u)
  have e₂ : (z.j-x.j-y.j)^2 ≤ 4*M := by
    have p := e2 _ x.i x.k _ y.i y.k _ h.bz.2.1 (hd₂ ▸ h.v)
    unfold M Vec.energy size
    unfold size at p
    linarith only [p]
  have e₃ : (z.k-x.k-y.k)^2 ≤ 4*M := by
    have p := e2 _ x.i x.j _ y.i y.j _ h.bz.2.2 (hd₃ ▸ h.w)
    unfold M Vec.energy size
    unfold size at p
    linarith only [p]
  obtain ⟨i,j,k,t⟩ := vec_bounds x
  obtain ⟨a,b,c,u⟩ := vec_bounds y
  have hm := mul_nonneg t u
  have g := sum_two h.bx.1 h.by'.1
  have e : |z.i-x.i-y.i| ≤ 3 := by
    rw [sub_sub]
    linarith only [abs_sub z.i (x.i+y.i),h.bz.1,g]
  constructor
  · have ht := third_remainder M x.i x.j x.k y.i y.j y.k _ _ _
      (cross _ _ _ _ j c) (cross _ _ _ _ k b) (cross _ _ _ _ i c)
      (cross _ _ _ _ k a) (cross _ _ _ _ i b) (cross _ _ _ _ j a)
      e₁ e₂ e₃ g (sum_two h.bx.2.1 h.by'.2.1) (sum_two h.bx.2.2 h.by'.2.2) e
    rw [← mul_sub, abs_mul, abs_of_nonneg h.lo]
    have p : |z.cube-tri x y z| ≤ 100*M := by
      unfold tri Vec.cube
      rw [abs_le] at ht ⊢
      constructor <;> linarith only [ht]
    exact le_trans (mul_le_mul h.hi p (abs_nonneg _) (by norm_num)) (by unfold M; linarith)
  · have ht := fourth_remainder M _ _ _ (cross _ _ _ _ i a) e₁ e g
    have p : z.i^4-quart x y z ≤ 1000*M := by
      unfold quart
      rw [show x.i+y.i+(z.i-x.i-y.i)=z.i by ring] at ht
      linarith only [ht]
    rw [← mul_sub]
    exact le_trans (mul_le_mul_of_nonneg_left p h.lo)
      (by unfold M; linarith only [mul_le_mul_of_nonneg_right h.hi hm])

/-- The affine tangent terms cancel within each four-sign orbit. -/
def ti (x a b y c d : ℝ) :=
  let Z := 1+(x*y+a*c+b*d)
  let N := x+y+a*d+b*c
  a*b*(N-Z*x)+c*d*(N-Z*y)

def qi (x a b y c d : ℝ) :=
  let Z := 1+(x*y+a*c+b*d)
  let N := x+y+a*d+b*c
  x^3*(N-Z*x)+y^3*(N-Z*y)

theorem cancel_tangent (x a b y c d : ℝ) :
    ti x a b y c d + ti x a b y (-c) (-d) +
      ti x a b (-y) c (-d) + ti x a b (-y) (-c) d = 0 ∧
    qi x a b y c d + qi x a b y (-c) (-d) +
      qi x a b (-y) c (-d) + qi x a b (-y) (-c) d = 0 := by
  unfold ti qi
  constructor <;> ring

variable {Ω : Type} (A : Avg Ω)

/-- Fubini and orbit conditions on the product of the two observation marginals.
The two inputs are sampled independently here, before weighting by d. -/
structure Inputs (X Y Z : Ω → Vec) (d : Ω → ℝ) (l r : Message) : Prop where
  post : ∀ t, Bayes (X t) (Y t) (Z t) (d t)
  energy : A.ev (fun t => (X t).energy*(Y t).energy) = (2*l.p+l.q)*(2*r.p+r.q)
  fst : A.ev (fun t => lin (X t).i (X t).j (X t).k (Y t).i (Y t).j (Y t).k) =
    drift l.p l.p l.q l.h r.p r.p r.q r.h
  last : A.ev (fun t => lin (X t).k (X t).i (X t).j (Y t).k (Y t).i (Y t).j) =
    drift l.q l.p l.p l.h r.q r.p r.p r.h
  three : A.ev (fun t => d t * tri (X t) (Y t) (Z t)) = l.h+r.h
  four : A.ev (fun t => d t * quart (X t) (Y t) (Z t)) = l.k+r.k

def joint (Z : Ω → Vec) (d : Ω → ℝ) : Message :=
  ⟨A.ev (fun t => d t * (Z t).i^2),A.ev (fun t => d t * (Z t).k^2),
  A.ev (fun t => d t * (Z t).cube),A.ev (fun t => d t * (Z t).i^4)⟩

theorem combine {X Y Z : Ω → Vec} {d : Ω → ℝ} {l r : Message} {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (sl : l.Small a) (sr : r.Small b)
    (h : Inputs A X Y Z d l r) : Merge a b l r (joint A Z d) := by
  apply local_merge _ _ _ _ _ ha hb sl sr
  · rw [← h.fst]
    exact A.mono (fun t => (pointwise (h.post t)).1)
  · rw [← h.last]
    exact A.mono (fun t => (pointwise (h.post t)).2.1)
  · have p := A.absBound _ _ (fun t => (pointwise (h.post t)).2.2.1)
    rw [A.sub,A.smul,h.three,h.energy] at p
    unfold joint
    simp only
    linarith only [p]
  · have p := A.mono (fun t => (pointwise (h.post t)).2.2.2)
    rw [A.sub,A.smul,h.four,h.energy] at p
    unfold joint
    simp only
    linarith only [p]

end Coins
