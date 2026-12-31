import Law
noncomputable section
namespace Coins

variable {α β : Type}

def Avg.prod (A : Avg α) (B : Avg β) : Avg (α × β) where
  ev := fun f => A.ev fun i => B.ev fun j => f (i,j)
  add := by intro f g; simp only [B.add,A.add]
  smul := by intro c f; simp only [B.smul,A.smul]
  const := by intro c; simp only [B.const,A.const]
  mono := by intro f g h; exact A.mono (fun i => B.mono (fun j => h (i,j)))

def Avg.tilt (A : Avg α) (d : α → ℝ) (lo : ∀ i, 0 ≤ d i) (one : A.ev d=1) : Avg α where
  ev := fun f => A.ev (fun i => d i*f i)
  add := by intro f g; simp only [mul_add,A.add]
  smul := by intro c f; simp only [mul_left_comm (d _) c,A.smul]
  const := by intro c; simp only [mul_comm (d _) c,A.smul,one,mul_one]
  mono := by intro f g h; exact A.mono (fun i => mul_le_mul_of_nonneg_left (h i) (lo i))

namespace Law
variable (X Y : Law)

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

def fork : Law where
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
  swap := by
    intro f
    have h := both X Y Vec.exchange X.swap Y.swap (fun x y => D x y * f (x.join y))
    simp only [fun x y => (join_exchange x y).1,fun x y => (join_exchange x y).2] at h
    exact h

theorem left_moments (f : Vec → ℝ) :
    (base X Y).ev (fun t => f (left X Y t)) = X.avg.ev (fun i => f (X.obs i)) := by
  simp only [base,Avg.prod,left,Y.avg.const]

theorem right_moments (f : Vec → ℝ) :
    (base X Y).ev (fun t => f (right X Y t)) = Y.avg.ev (fun i => f (Y.obs i)) := by
  simp only [base,Avg.prod,right,X.avg.const]

theorem fork_raw {a b E : ℝ}
    (l : Raw a (E-(a+b)^2+a^2) X.msg X.last)
    (r : Raw b (E-(a+b)^2+b^2) Y.msg Y.last) :
    Raw (a+b) E (X.fork Y).msg (X.fork Y).last := by
  refine Raw.fork (base X Y) (left X Y) (right X Y) (together X Y) (density X Y)
    ?_ ?_ (equation X Y) (coeff_product X Y) (coeff_sign X Y) ?_ ?_ ?_ ?_
  · simpa only [msg,last,moments,extra,base,left,Avg.prod,Y.avg.const] using l
  · simpa only [msg,last,moments,extra,base,right,Avg.prod,X.avg.const] using r
  · simpa only [swapLaw,base,left,Avg.prod,Y.avg.const,Vec.exchange] using X.swap (fun x => x.i^2)
  · simpa only [swapLaw,base,right,Avg.prod,X.avg.const,Vec.exchange] using Y.swap (fun x => x.i^2)
  · simpa only [swapFourth,base,left,Avg.prod,Y.avg.const,Vec.exchange] using X.swap (fun x => x.i^4)
  · simpa only [swapFourth,base,right,Avg.prod,X.avg.const,Vec.exchange] using Y.swap (fun x => x.i^4)

end Law
end Coins
