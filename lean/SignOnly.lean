import DesignVariance
import FixedMoments
noncomputable section
namespace Coins.Fixed

/-! A fixed assignment is closed under sign changes alone. The moment
calculation below permutes the axes of a Bayes identity, without assuming
that a fixed experiment is invariant under axis permutations. -/

structure Signal where
  space : Type
  avg : Avg space
  obs : space → Vec
  valid : ∀ i, (obs i).row.valid
  signs : ∀ a b : ℝ, a^2=1 → b^2=1 → ∀ f : Vec → ℝ,
    avg.ev (fun i => f (flip (obs i) a b)) = avg.ev (fun i => f (obs i))

theorem Signal.center (x : Signal) (y : Vec) :
    x.avg.ev (fun i => D y (x.obs i)) = 1 := by
  have e (a b : ℝ) (u : a^2=1) (v : b^2=1) := x.signs a b u v (D y)
  have f : ∀ z, D y z+D y (flip z 1 (-1))+D y (flip z (-1) 1)+D y (flip z (-1) (-1))=4 := by
    intro z; unfold D flip; ring
  have h := congrArg x.avg.ev (funext (fun i => f (x.obs i)))
  rw [x.avg.add,x.avg.add,x.avg.add,x.avg.const,e _ _ (by norm_num) (by norm_num),
    e _ _ (by norm_num) (by norm_num),e _ _ (by norm_num) (by norm_num)] at h
  linarith

def Signal.step (x : Signal) (t : ℝ) (lo : 0 ≤ t) (hi : t ≤ 1) : Signal where
  space := x.space
  avg := x.avg
  obs := fun i => (x.obs i).attenuate t
  valid := fun i => valid_step (x.valid i) t lo hi
  signs := by
    intro a b ha hb f
    have r : ∀ y : Vec, flip (y.attenuate t) a b = (flip y a b).attenuate t := by
      intro y; simp only [Vec.attenuate,flip,Vec.mk.injEq]; repeat' first | constructor | ring
    simp only [r]
    exact x.signs a b ha hb (fun y => f (y.attenuate t))

namespace Signal
variable (X Y : Signal)

def left (t : X.space × Y.space) := X.obs t.1
def right (t : X.space × Y.space) := Y.obs t.2
def together (t : X.space × Y.space) := (X.left Y t).join (X.right Y t)
def density (t : X.space × Y.space) := D (X.left Y t) (X.right Y t)
def base := X.avg.prod Y.avg

theorem equation (t : X.space × Y.space) :
    Bayes (X.left Y t) (X.right Y t) (X.together Y t) (X.density Y t) := by
  unfold density
  rw [← join_density]
  exact posterior (X.valid t.1) (Y.valid t.2)

theorem normal : (base X Y).ev (density X Y) = 1 := by
  simp only [base,Avg.prod,density,left,right,Y.center,X.avg.const]

theorem coeff_product : independentXY (base X Y) (left X Y) (right X Y) := by
  intro f g
  simp only [base,Avg.prod,left,right,Y.avg.smul,Y.avg.const,X.avg.const]
  rw [mul_comm]
  simp_rw [mul_comm (f (X.obs _))]
  rw [X.avg.smul]

theorem reflected (a b : ℝ) (ha : a^2=1) (hb : b^2=1) (f : Vec → Vec → ℝ) :
    (base X Y).ev (fun t => f (left X Y t) (flip (right X Y t) a b)) =
    (base X Y).ev (fun t => f (left X Y t) (right X Y t)) := by
  simp only [base,Avg.prod,left,right,Y.signs a b ha hb]

theorem coeff_sign : signLaw (base X Y) (left X Y) (right X Y) := by
  intro f
  simp only [sym,div_eq_inv_mul,(base X Y).smul,(base X Y).add,
    reflected X Y 1 (-1) (by norm_num) (by norm_num),
    reflected X Y (-1) 1 (by norm_num) (by norm_num),
    reflected X Y (-1) (-1) (by norm_num) (by norm_num)]
  ring

theorem both (a : Vec → Vec) (hx : ∀ f : Vec → ℝ,
    X.avg.ev (fun i => f (a (X.obs i))) = X.avg.ev (fun i => f (X.obs i)))
    (hy : ∀ f : Vec → ℝ,
    Y.avg.ev (fun i => f (a (Y.obs i))) = Y.avg.ev (fun i => f (Y.obs i)))
    (f : Vec → Vec → ℝ) :
    (base X Y).ev (fun t => f (a (left X Y t)) (a (right X Y t))) =
    (base X Y).ev (fun t => f (left X Y t) (right X Y t)) := by
  simp only [base,Avg.prod,left,right,hy]
  exact hx (fun x => Y.avg.ev (fun j => f x (Y.obs j)))

def fork : Signal where
  space := X.space × Y.space
  avg := (base X Y).tilt (density X Y) (fun t => (equation X Y t).lo) (normal X Y)
  obs := together X Y
  valid := fun i => valid_post (tensor_valid (X.valid i.1) (Y.valid i.2))
  signs := by
    intro a b ha hb f
    have h := both X Y (fun x => flip x a b) (X.signs a b ha hb) (Y.signs a b ha hb)
      (fun x y => D x y * f (x.join y))
    simp only [fun x y => (join_flip x y a b ha hb).1,fun x y => (join_flip x y a b ha hb).2] at h
    exact h

theorem left_moments (f : Vec → ℝ) :
    (base X Y).ev (fun t => f (left X Y t)) = X.avg.ev (fun i => f (X.obs i)) := by
  simp only [base,Avg.prod,left,Y.avg.const]

theorem right_moments (f : Vec → ℝ) :
    (base X Y).ev (fun t => f (right X Y t)) = Y.avg.ev (fun i => f (Y.obs i)) := by
  simp only [base,Avg.prod,right,X.avg.const]

def second : Vec := ⟨X.avg.ev (fun i => (X.obs i).i^2),X.avg.ev (fun i => (X.obs i).j^2),
  X.avg.ev (fun i => (X.obs i).k^2)⟩
def fourth : Vec := ⟨X.avg.ev (fun i => (X.obs i).i^4),X.avg.ev (fun i => (X.obs i).j^4),
  X.avg.ev (fun i => (X.obs i).k^4)⟩
def mixed := X.avg.ev (fun i => (X.obs i).cube)
def first := X.avg.ev (fun i => |(X.obs i).i|)
def other := X.avg.ev (fun i => |(X.obs i).j|)

def ask (t : ℝ) (lo : 0 ≤ t) (hi : t ≤ 1) (label : Bool) : Signal where
  space := Bool
  avg := DesignVariance.fair
  obs := fun i => reply t (label,i)
  valid := fun i => (questionLaw t lo hi).valid (label,i)
  signs := by
    intro a b i j f
    rcases either_sign i with rfl|rfl <;> rcases either_sign j with rfl|rfl <;>
      cases label <;> simp [DesignVariance.fair,reply,flip,add_comm]

theorem ask_stats (t : ℝ) (lo : 0 ≤ t) (hi : t ≤ 1) (label : Bool) :
    let s := ask t lo hi label
    s.second = tip label (2*t^2) ∧ s.mixed = 0 ∧
    s.fourth.i ≤ 100000*(2*t^2)^2 ∧ s.fourth.j ≤ 100000*(2*t^2)^2 ∧
    s.fourth.k ≤ 100000*(2*t^2)^2 := by
  cases label <;> simp [second,mixed,fourth,ask,DesignVariance.fair,reply,
    tip,Vec.cube] <;> repeat' first | constructor | linarith only [sq_nonneg (t^2)]

theorem step_stats (t : ℝ) (lo : 0 ≤ t) (hi : t ≤ 1) :
    (X.step t lo hi).second = X.second.attenuate (t^2) ∧
    (X.step t lo hi).mixed = t^3*X.mixed ∧
    (X.step t lo hi).fourth = X.fourth.attenuate (t^4) := by
  have g : ∀ x : Vec, (x.attenuate t).cube = t^3*x.cube := by
    intro x; unfold Vec.attenuate Vec.cube; ring
  simp only [second,mixed,fourth,step,g]
  simp only [Vec.attenuate,mul_pow,X.avg.smul,and_self]

theorem cube_cap (a : ℝ) (x : X.second.i ≤ a) (z : X.second.k ≤ a) (p : 0 ≤ a) :
    |X.mixed| ≤ 3*a := by
  have h : ∀ i, (X.obs i).ok := by
    intro i
    obtain ⟨_,i,j,k⟩ := row_bound (X.valid i)
    exact ⟨i,j,k⟩
  have e := X.avg.absBound _ _ (fun t => tiny_cube (h t))
  rw [X.avg.add] at e
  change |X.mixed| ≤ X.second.i+X.second.k at e
  linarith only [x,z,p,e]

end Signal

theorem bayes_exchange {x y z : Vec} {d : ℝ} (h : Bayes x y z d) :
    Bayes x.exchange y.exchange z.exchange d := by
  refine ⟨⟨h.bx.2.1,h.bx.1,h.bx.2.2⟩,⟨h.by'.2.1,h.by'.1,h.by'.2.2⟩,
    ⟨h.bz.2.1,h.bz.1,h.bz.2.2⟩,?_,h.lo,h.hi,h.v,h.u,?_⟩
  all_goals simp only [Vec.exchange]; linarith only [h.den,h.w]

theorem reindex {Ω : Type} {A : Avg Ω} {X Y : Ω → Vec} (g : Vec → Vec)
    (p : independentXY A X Y) (s : signLaw A X Y)
    (orbit : ∀ (f : Vec → Vec → ℝ) x y,
      sym (fun u v => f (g u) (g v)) x y = sym f (g x) (g y)) :
    independentXY A (fun i => g (X i)) (fun i => g (Y i)) ∧
    signLaw A (fun i => g (X i)) (fun i => g (Y i)) := by
  refine ⟨fun f h => p (fun x => f (g x)) (fun y => h (g y)),?_⟩
  intro f
  simpa only [orbit] using s (fun x y => f (g x) (g y))

theorem exchange_orbit (f : Vec → Vec → ℝ) (x y : Vec) :
    sym (fun u v => f u.exchange v.exchange) x y = sym f x.exchange y.exchange := by
  simp only [sym,Vec.exchange,flip,one_mul,neg_mul,neg_neg]
  ring

theorem rot_orbit (f : Vec → Vec → ℝ) (x y : Vec) :
    sym (fun u v => f u.rot v.rot) x y = sym f x.rot y.rot := by
  simp only [sym,Vec.rot,flip,one_mul,neg_mul,neg_neg]
  ring

theorem exchange_energy (x : Vec) : x.exchange.energy = x.energy := by
  unfold Vec.energy Vec.exchange size
  ring

theorem axis {Ω : Type} (A : Avg Ω) {X Y Z : Ω → Vec} {d : Ω → ℝ} {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (bayes : ∀ t, Bayes (X t) (Y t) (Z t) (d t))
    (prod : independentXY A X Y) (sgn : signLaw A X Y)
    (l : A.ev (fun t => (X t).energy) ≤ 3*a)
    (r : A.ev (fun t => (Y t).energy) ≤ 3*b)
    (g : A.ev (fun t => (X t).energy^2) ≤ 900000*a^2)
    (h : A.ev (fun t => (Y t).energy^2) ≤ 900000*b^2) :
    Interval a b (A.ev (fun t => (X t).i^2)) (A.ev (fun t => (X t).j^2))
      (A.ev (fun t => (X t).k^2)) (A.ev (fun t => (X t).cube))
      (A.ev (fun t => (Y t).i^2)) (A.ev (fun t => (Y t).j^2))
      (A.ev (fun t => (Y t).k^2)) (A.ev (fun t => (Y t).cube))
      (A.ev (fun t => d t*(Z t).i^2)) ∧
    A.ev (fun t => d t*(Z t).i^4) ≤ A.ev (fun t => (X t).i^4) +
      A.ev (fun t => (Y t).i^4) + 200000*a*b ∧
    |A.ev (fun t => d t*(Z t).cube)| ≤ |A.ev (fun t => (X t).cube)| +
      |A.ev (fun t => (Y t).cube)| + 100000*a*b := by
  have e : A.ev (fun t => (X t).energy*(Y t).energy) ≤ 9*a*b := by
    rw [prod Vec.energy Vec.energy]
    linarith only [mul_le_mul l r (A.pos (fun t => (vec_bounds (Y t)).2.2.2))
      (show 0 ≤ 3*a by linarith)]
  refine ⟨⟨A.pos (fun t => mul_nonneg (bayes t).lo (sq_nonneg _)),?_,?_⟩,?_,?_⟩
  · have z := A.mono (fun t => (pointwise (bayes t)).1)
    change A.ev (fun t => F₁ (X t) (Y t)) ≤ _ at z
    rw [sgn F₁] at z
    simp only [sym_first] at z
    rw [driftMean A X Y prod (fun x => x.i^2) (fun x => x.j^2) (fun x => x.k^2)
      Vec.cube (fun x => x.i^2) (fun x => x.j^2) (fun x => x.k^2) Vec.cube] at z
    exact z
  · have z := A.mono (fun t => tail_first (bayes t))
    rw [A.add,sgn F₁] at z
    simp only [sym_first] at z
    rw [driftMean A X Y prod (fun x => x.i^2) (fun x => x.j^2) (fun x => x.k^2)
      Vec.cube (fun x => x.i^2) (fun x => x.j^2) (fun x => x.k^2) Vec.cube] at z
    exact z.trans (add_le_add le_rfl (tail_mean A ha hb prod l r g h))
  · have z := A.mono (fun t => (pointwise (bayes t)).2.2.2)
    rw [A.sub,A.smul,show (fun t => d t * quart (X t) (Y t) (Z t)) =
      (fun t => W (X t) (Y t)) from funext fun t => (tangent_rewrite (bayes t)).2,sgn W] at z
    simp only [(fun x y => (sym_pure x y).2),A.add] at z
    linarith only [z,e,mul_nonneg ha hb]
  · have z := A.absBound _ _ (fun t => (pointwise (bayes t)).2.2.1)
    rw [A.sub,A.smul,show (fun t => d t * tri (X t) (Y t) (Z t)) =
      (fun t => T (X t) (Y t)) from funext fun t => (tangent_rewrite (bayes t)).1,sgn T] at z
    simp only [(fun x y => (sym_pure x y).1),A.add] at z
    have u := (abs_le.mp z)
    rw [abs_le]
    constructor <;> linarith only [u,e,mul_nonneg ha hb,
      le_abs_self (A.ev (fun t => (X t).cube)),le_abs_self (A.ev (fun t => (Y t).cube)),
      neg_le_abs (A.ev (fun t => (X t).cube)),neg_le_abs (A.ev (fun t => (Y t).cube))]

theorem cube_exchange (x : Vec) : x.exchange.cube = x.cube := by
  unfold Vec.exchange Vec.cube
  ring

theorem cube_rot (x : Vec) : x.rot.cube = x.cube := by
  unfold Vec.rot Vec.cube
  ring

namespace Signal
variable (X Y : Signal)

structure Small (a : ℝ) : Prop where
  energy : X.avg.ev (fun i => (X.obs i).energy) ≤ 3*a
  higher : X.avg.ev (fun i => (X.obs i).energy^2) ≤ 900000*a^2

structure Merge (a b : ℝ) : Prop where
  i : Interval a b X.second.i X.second.j X.second.k X.mixed
    Y.second.i Y.second.j Y.second.k Y.mixed (X.fork Y).second.i
  j : Interval a b X.second.j X.second.i X.second.k X.mixed
    Y.second.j Y.second.i Y.second.k Y.mixed (X.fork Y).second.j
  k : Interval a b X.second.k X.second.i X.second.j X.mixed
    Y.second.k Y.second.i Y.second.j Y.mixed (X.fork Y).second.k
  mixed : |(X.fork Y).mixed| ≤ |X.mixed| + |Y.mixed| + 100000*a*b
  fi : (X.fork Y).fourth.i ≤ X.fourth.i + Y.fourth.i + 200000*a*b
  fj : (X.fork Y).fourth.j ≤ X.fourth.j + Y.fourth.j + 200000*a*b
  fk : (X.fork Y).fourth.k ≤ X.fourth.k + Y.fourth.k + 200000*a*b

theorem merge {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (l : X.Small a) (r : Y.Small b) :
    X.Merge Y a b := by
  have el := (left_moments X Y Vec.energy).le.trans l.energy
  have er := (right_moments X Y Vec.energy).le.trans r.energy
  have fl := (left_moments X Y (fun x => x.energy^2)).le.trans l.higher
  have fr := (right_moments X Y (fun x => x.energy^2)).le.trans r.higher
  have i := axis (X.base Y) ha hb (equation X Y) (coeff_product X Y) (coeff_sign X Y)
    el er fl fr
  have u := reindex Vec.exchange (coeff_product X Y) (coeff_sign X Y) exchange_orbit
  have j := axis (X.base Y) ha hb (fun t => bayes_exchange (equation X Y t)) u.1 u.2
    (by simpa only [exchange_energy] using el) (by simpa only [exchange_energy] using er)
    (by simpa only [exchange_energy] using fl) (by simpa only [exchange_energy] using fr)
  have v := reindex Vec.rot (coeff_product X Y) (coeff_sign X Y) rot_orbit
  have k := axis (X.base Y) ha hb (fun t => (equation X Y t).rot) v.1 v.2
    (by simpa only [rot_energy] using el) (by simpa only [rot_energy] using er)
    (by simpa only [rot_energy] using fl) (by simpa only [rot_energy] using fr)
  simp only [cube_exchange] at j
  simp only [cube_rot] at k
  simp only [Vec.exchange,Vec.rot,base,Avg.prod,left,right,X.avg.const,Y.avg.const] at i j k
  exact ⟨i.1,j.1,k.1,i.2.2,i.2.1,j.2.1,k.2.1⟩

end Signal
end Coins.Fixed

