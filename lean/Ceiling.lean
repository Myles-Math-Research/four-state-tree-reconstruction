import Tail
noncomputable section
namespace Coins

def capMax (x E u : ℝ) := x/2 + 200000000*x*(11*E-Q x u)

theorem capMax_small {x E : ℝ} (u : ℝ) (hx : 0 ≤ x)
    (he : E ≤ 1/10000000000) : capMax x E u ≤ x := by
  unfold capMax
  linarith only [mul_le_mul_of_nonneg_left he hx,mul_nonneg hx (q_pos x u),hx]

theorem capMax_fork {a b E u v w : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : (a+b)*w = a*u+b*v+a*b) :
    capMax a (E-(a+b)^2+a^2) u + capMax b (E-(a+b)^2+b^2) v +
    1200000*a*b*(u+v) + 172800000*a*b*(a+b) ≤ capMax (a+b) E w := by
  unfold capMax
  linarith only [q_fork a b u v w ha hb hu hv hw,
    mul_nonneg (mul_nonneg ha hb) (add_nonneg hu hv),
    mul_nonneg (mul_nonneg ha hb) (add_nonneg ha hb)]

theorem error_rev (a b f g h k : ℝ) (_ha : 0 ≤ a) (hb : 0 ≤ b)
    (hf : 0 ≤ f) (hg : 0 ≤ g) (fa : f ≤ 3*a) (gb : g ≤ 3*b) (hh : |h| ≤ 3*a) :
    -(2*(h*g+f*k+h*k)) ≤ 12*(b*|h|+a*|k|) := by
  have e := mul_le_mul (neg_le_abs h) gb hg (abs_nonneg _)
  have d := mul_le_mul_of_nonneg_left (neg_le_abs k) hf
  have t := mul_le_mul_of_nonneg_right fa (abs_nonneg k)
  have r := neg_le_abs (h*k)
  rw [abs_mul] at r
  linarith only [e,d,t,r,mul_le_mul_of_nonneg_right hh (abs_nonneg k),
    mul_nonneg hb (abs_nonneg h)]

theorem mix {p q t B : ℝ} (hp : p ≤ B) (hq : q ≤ B) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    p+t*(q-p) ≤ B := by
  linarith only [mul_le_mul_of_nonneg_left hp (sub_nonneg.mpr ht'),mul_le_mul_of_nonneg_left hq ht]

structure Ceiling (x E : ℝ) (m : Message) (j u : ℝ) : Prop where
  basic : m.Small x
  yn : 0 ≤ u
  third : |m.h| ≤ 100000*x*u
  first : m.p ≤ capMax x E u
  last : m.q ≤ capMax x E u
  extra : j ≤ 100000*x^2

theorem drift_bounds {a b E u v s t : ℝ} {l r : Message}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (h : 3*(a+b) ≤ 1/2)
    (L : Ceiling a (E-(a+b)^2+a^2) l s u) (R : Ceiling b (E-(a+b)^2+b^2) r t v) :
    let M := capMax a (E-(a+b)^2+a^2) u + capMax b (E-(a+b)^2+b^2) v +
        1200000*a*b*(u+v)
    drift l.p l.p l.q l.h r.p r.p r.q r.h ≤ M ∧
    drift l.q l.p l.p l.h r.q r.p r.p r.h ≤ M := by
  obtain ⟨pl,ql,tl,hl⟩ := L.basic
  obtain ⟨pr,qr,tr,_⟩ := R.basic
  have cost : 12*(b*|l.h|+a*|r.h|) ≤ 1200000*a*b*(u+v) := by
    linarith only [mul_le_mul_of_nonneg_left L.third hb,mul_le_mul_of_nonneg_left R.third ha]
  dsimp only [drift]
  constructor
  · have il := mix L.first L.last pr (by linarith)
    have ir := mix R.first R.last pl (by linarith)
    have e := error_rev a b (l.p+l.q) (r.p+r.q) l.h r.h ha hb
      (by linarith) (by linarith) (by linarith) (by linarith) hl
    linarith only [il,ir,cost,e]
  · have il := mix L.last L.first (t:=2*r.p) (by linarith) (by linarith)
    have ir := mix R.last R.first (t:=2*l.q) (by linarith) (by linarith)
    have e := error_rev a b (l.p+l.p) (r.p+r.p) l.h r.h ha hb
      (by linarith) (by linarith) (by linarith) (by linarith) hl
    linarith only [il,ir,cost,e]

theorem tiny_cube {x : Vec} (h : x.ok) : |x.cube| ≤ (x.i^2+x.k^2) := by
  unfold Vec.cube
  rw [mul_right_comm,abs_mul]
  apply le_trans (mul_le_of_le_one_right (abs_nonneg _) h.2.1)
  rw [abs_le]
  constructor <;> linarith only [sq_nonneg (x.i+x.k),sq_nonneg (x.i-x.k),
    sq_nonneg x.i,sq_nonneg x.k]

theorem joint_small {Ω : Type} (A : Avg Ω) {X Y Z : Ω → Vec} {d : Ω → ℝ} {c : ℝ}
    (h : ∀ t, Bayes (X t) (Y t) (Z t) (d t))
    (i : (joint A Z d).p ≤ c) (k : (joint A Z d).q ≤ c) :
    (joint A Z d).Small c := by
  have p : 0 ≤ (joint A Z d).p := A.pos fun t => mul_nonneg (h t).lo (sq_nonneg _)
  have q : 0 ≤ (joint A Z d).q := A.pos fun t => mul_nonneg (h t).lo (sq_nonneg _)
  refine ⟨p,q,by linarith,?_⟩
  have e : ∀ t, |d t * (Z t).cube| ≤ d t*(Z t).i^2 + d t*(Z t).k^2 := by
    intro t
    rw [abs_mul,abs_of_nonneg (h t).lo,← mul_add]
    exact mul_le_mul_of_nonneg_left (tiny_cube (h t).bz) (h t).lo
  have g := A.absBound _ _ e
  rw [A.add] at g
  change |(joint A Z d).h| ≤ (joint A Z d).p + (joint A Z d).q at g
  linarith only [i,k,p,g]

end Coins
