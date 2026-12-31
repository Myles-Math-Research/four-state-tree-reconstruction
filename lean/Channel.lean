import Local
noncomputable section
namespace Coins

/-! Local statistical interfaces. A row consists of the four character coefficients
of a density relative to an arbitrary reference measure. Its first coefficient is
the total weight. The signs are in the order ++, +-, -+, --. -/

structure Row where
  mass : ℝ
  u : ℝ
  v : ℝ
  w : ℝ

def atSpin (x : Row) (i j : ℝ) := x.mass + i*x.u + j*x.v + i*j*x.w

def tensor (x y : Row) : Row :=
  ⟨x.mass*y.mass+x.u*y.u+x.v*y.v+x.w*y.w,
   x.u*y.mass+x.mass*y.u+x.v*y.w+x.w*y.v,
   x.v*y.mass+x.mass*y.v+x.u*y.w+x.w*y.u,
   x.w*y.mass+x.mass*y.w+x.u*y.v+x.v*y.u⟩

def pass (t : ℝ) (x : Row) : Row := ⟨x.mass,t*x.u,t*x.v,t*x.w⟩

theorem independent (x y : Row) (i j : ℝ) (hi : i^2=1) (hj : j^2=1) :
    atSpin (tensor x y) i j = atSpin x i j * atSpin y i j := by
  unfold atSpin tensor
  ring_nf
  rw [hi,hj]
  ring

theorem edge (x : Row) (i j t : ℝ) :
    atSpin (pass t x) i j = t*atSpin x i j + (1-t)*
    (atSpin x 1 1+atSpin x 1 (-1)+atSpin x (-1) 1+atSpin x (-1) (-1))/4 := by
  unfold atSpin pass
  ring

theorem bit_bayes (x : Row) :
    max (atSpin x 1 1+atSpin x (-1) (-1)) (atSpin x 1 (-1)+atSpin x (-1) 1)/4 =
    (x.mass + |x.w|)/2 := by
  rcases le_total 0 x.w with h|h
  · rw [abs_of_nonneg h,max_eq_left] <;> unfold atSpin <;> linarith
  · rw [abs_of_nonpos h,max_eq_right] <;> unfold atSpin <;> linarith

theorem four_bayes (x : Row) :
    x.mass + |x.w| ≤ max (max (atSpin x 1 1) (atSpin x (-1) (-1)))
      (max (atSpin x 1 (-1)) (atSpin x (-1) 1)) ∧
    max (max (atSpin x 1 1) (atSpin x (-1) (-1)))
      (max (atSpin x 1 (-1)) (atSpin x (-1) 1)) ≤ x.mass+|x.u|+|x.v|+|x.w| := by
  constructor
  · rcases le_total 0 x.w with h|h
    · rw [abs_of_nonneg h]
      apply le_max_of_le_left
      unfold atSpin
      rcases le_total 0 (x.u+x.v) with d|d
      · exact le_max_of_le_left (by linarith)
      · exact le_max_of_le_right (by linarith)
    · rw [abs_of_nonpos h]
      apply le_max_of_le_right
      unfold atSpin
      rcases le_total x.v x.u with d|d
      · exact le_max_of_le_left (by linarith)
      · exact le_max_of_le_right (by linarith)
  · unfold atSpin
    simp only [max_le_iff]
    constructor <;> constructor <;>
      linarith only [le_abs_self x.u,le_abs_self x.v,le_abs_self x.w,
        neg_le_abs x.u,neg_le_abs x.v,neg_le_abs x.w]

theorem invisible (x y : Row) (hx : x.v=0 ∧ x.w=0) (hy : y.v=0 ∧ y.w=0) (t : ℝ) :
    (pass t (tensor x y)).v = 0 ∧ (pass t (tensor x y)).w = 0 := by
  simp [pass,tensor,hx.1,hx.2,hy.1,hy.2]

/-- Sign orbit. In particular, the actual joint measure includes the likelihood.
The arbitrary posterior on a zero row disappears from the inequality. -/
def lin (x a b y c d : ℝ) :=
   (x+y+a*d+b*c)^2 * (1-(x*y+a*c+b*d))

theorem tangent (x a b y c d z : ℝ) (hz : 0 ≤ 1+(x*y+a*c+b*d))
    (hp : (1+(x*y+a*c+b*d))*z=x+y+a*d+b*c) :
    lin x a b y c d ≤ (1+(x*y+a*c+b*d))*z^2 := by
  unfold lin
  rw [← hp]
  have h := mul_nonneg hz (sq_nonneg ((x*y+a*c+b*d)*z))
  linarith only [h]

def drift (p a b h r c d g : ℝ) :=
   p+r+a*d+b*c-2*p*r-2*(h*(c+d)+(a+b)*g+h*g)

set_option maxHeartbeats 1000000 in
theorem orbit (x a b y c d : ℝ) :
    (lin x a b y c d + lin x a b y (-c) (-d) +
      lin x a b (-y) c (-d) + lin x a b (-y) (-c) d)/4 =
    drift (x^2) (a^2) (b^2) (x*a*b) (y^2) (c^2) (d^2) (y*c*d) := by
  unfold lin drift
  ring

theorem error (a b f g h k : ℝ) (_ha : 0 ≤ a) (hb : 0 ≤ b)
    (hf : 0 ≤ f) (hg : 0 ≤ g) (fa : f ≤ 3*a) (gb : g ≤ 3*b) (hh : |h| ≤ 3*a) :
    2*(h*g+f*k+h*k) ≤ 12*(b*|h|+a*|k|) := by
  have e := mul_le_mul (le_abs_self h) gb hg (abs_nonneg _)
  have d := mul_le_mul_of_nonneg_left (le_abs_self k) hf
  have t := mul_le_mul_of_nonneg_right fa (abs_nonneg k)
  have r := le_abs_self (h*k)
  rw [abs_mul] at r
  linarith only [e,d,t,r,mul_le_mul_of_nonneg_right hh (abs_nonneg k),
    mul_nonneg hb (abs_nonneg h)]

theorem local_merge (a b : ℝ) (l r m : Message) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (sl : l.Small a) (sr : r.Small b)
    (hp : drift l.p l.p l.q l.h r.p r.p r.q r.h ≤ m.p)
    (hq : drift l.q l.p l.p l.h r.q r.p r.p r.h ≤ m.q)
    (hh : |m.h-(l.h+r.h)| ≤ 400*(2*l.p+l.q)*(2*r.p+r.q))
    (hk : m.k-(l.k+r.k) ≤ 4000*(2*l.p+l.q)*(2*r.p+r.q)) :
    Merge a b l r m := by
  obtain ⟨pl,ql,tl,hl⟩ := sl
  obtain ⟨pr,qr,tr,_⟩ := sr
  have prod := mul_le_mul tl tr (by linarith) (by linarith)
  have hab := mul_nonneg ha hb
  unfold drift at hp hq
  constructor
  · unfold penalty
    have e := error a b (l.p+l.q) (r.p+r.q) l.h r.h ha hb
      (by linarith) (by linarith) (by linarith) (by linarith) hl
    linarith only [hp,e]
  · unfold penalty
    have e := error a b (l.p+l.p) (r.p+r.p) l.h r.h ha hb
      (by linarith) (by linarith) (by linarith) (by linarith) hl
    linarith only [hq,e]
  · rw [abs_le] at hh ⊢
    constructor <;> linarith only [hh,prod,hab,le_abs_self l.h,le_abs_self r.h,neg_le_abs l.h,neg_le_abs r.h]
  · linarith only [hk,prod,hab]

end Coins
