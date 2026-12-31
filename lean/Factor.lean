import Product
noncomputable section
namespace Coins

def flip (y : Vec) (a b : ℝ) : Vec := ⟨a*y.i,b*y.j,a*b*y.k⟩

def sym (f : Vec → Vec → ℝ) (x y : Vec) :=
  (f x y + f x (flip y 1 (-1)) + f x (flip y (-1) 1) + f x (flip y (-1) (-1)))/4

def F₁ (x y : Vec) := lin x.i x.j x.k y.i y.j y.k
def F₃ (x y : Vec) := lin x.k x.i x.j y.k y.i y.j

theorem sym_first (x y : Vec) : sym F₁ x y =
    drift (x.i^2) (x.j^2) (x.k^2) x.cube (y.i^2) (y.j^2) (y.k^2) y.cube := by
  simpa [sym,F₁,flip,Vec.cube] using orbit x.i x.j x.k y.i y.j y.k

theorem sym_last (x y : Vec) : sym F₃ x y =
    drift (x.k^2) (x.i^2) (x.j^2) x.cube (y.k^2) (y.i^2) (y.j^2) y.cube := by
  have p := orbit x.k x.i x.j y.k y.i y.j
  rw [show x.k*x.i*x.j = x.cube by unfold Vec.cube; ring,
      show y.k*y.i*y.j = y.cube by unfold Vec.cube; ring] at p
  simp only [sym,flip,F₃,one_mul,neg_mul,neg_neg]
  linarith only [p]

def D (x y : Vec) := 1+(x.i*y.i+x.j*y.j+x.k*y.k)
def T (x y : Vec) := D x y*(x.cube+y.cube) +
  ti x.i x.j x.k y.i y.j y.k + ti x.j x.i x.k y.j y.i y.k + ti x.k x.i x.j y.k y.i y.j
def W (x y : Vec) := D x y*(x.i^4+y.i^4)+4*qi x.i x.j x.k y.i y.j y.k

theorem tangent_rewrite {x y z : Vec} {d : ℝ} (h : Bayes x y z d) :
    d * tri x y z = T x y ∧ d * quart x y z = W x y := by
  have a := h.u
  have b := h.v
  have c := h.w
  have p := h.den
  subst d
  unfold tri quart T W D ti qi
  dsimp only
  constructor
  · linarith only [congrArg (fun t => (x.j*x.k+y.j*y.k)*t) a,
      congrArg (fun t => (x.i*x.k+y.i*y.k)*t) b,congrArg (fun t => (x.i*x.j+y.i*y.j)*t) c]
  · linarith only [congrArg (fun t => 4*(x.i^3+y.i^3)*t) a]

set_option maxHeartbeats 800000 in
theorem sym_pure (x y : Vec) :
    sym T x y = x.cube+y.cube ∧ sym W x y = x.i^4+y.i^4 := by
  simp only [sym,flip,T,W,D,Vec.cube,one_mul,neg_mul,neg_neg]
  have a := cancel_tangent x.i x.j x.k y.i y.j y.k
  have b := cancel_tangent x.j x.i x.k y.j y.i y.k
  have c := cancel_tangent x.k x.i x.j y.k y.i y.j
  constructor <;> linarith only [a,b,c]

variable {Ω : Type} (A : Avg Ω)

def moments (X : Ω → Vec) : Message :=
  ⟨A.ev (fun t => (X t).i^2),A.ev (fun t => (X t).k^2),A.ev (fun t => (X t).cube),
    A.ev (fun t => (X t).i^4)⟩

def independentXY (X Y : Ω → Vec) := ∀ f g : Vec → ℝ,
  A.ev (fun t => f (X t)*g (Y t)) = A.ev (fun t => f (X t)) * A.ev (fun t => g (Y t))

def signLaw (X Y : Ω → Vec) := ∀ f : Vec → Vec → ℝ,
  A.ev (fun t => f (X t) (Y t)) = A.ev (fun t => sym f (X t) (Y t))

def swapLaw (X : Ω → Vec) := A.ev (fun t => (X t).j^2) = A.ev (fun t => (X t).i^2)

theorem driftMean (X Y : Ω → Vec) (h : independentXY A X Y)
    (p a b u r c d g : Vec → ℝ) :
    A.ev (fun i => drift (p (X i)) (a (X i)) (b (X i)) (u (X i))
      (r (Y i)) (c (Y i)) (d (Y i)) (g (Y i))) =
    drift (A.ev (fun i => p (X i))) (A.ev (fun i => a (X i))) (A.ev (fun i => b (X i)))
      (A.ev (fun i => u (X i))) (A.ev (fun i => r (Y i))) (A.ev (fun i => c (Y i)))
      (A.ev (fun i => d (Y i))) (A.ev (fun i => g (Y i))) := by
  unfold drift
  simp only [mul_add,add_mul,mul_assoc,A.add,A.sub,A.smul,h a d,h b c,h p r,h u c,h u d,h a g,h b g,h u g]

theorem energyMean (X : Ω → Vec) (s : swapLaw A X) :
    A.ev (fun i => (X i).energy) = 2*(moments A X).p + (moments A X).q := by
  unfold swapLaw at s
  simp only [Vec.energy,size,A.add,s,moments]
  ring

theorem factor {X Y Z : Ω → Vec} {d : Ω → ℝ} (b : ∀ t, Bayes (X t) (Y t) (Z t) (d t))
    (f : independentXY A X Y) (s : signLaw A X Y) (l : swapLaw A X) (r : swapLaw A Y) :
    Inputs A X Y Z d (moments A X) (moments A Y) := by
  constructor
  · exact b
  · rw [f Vec.energy Vec.energy,energyMean A X l,energyMean A Y r]
  · change A.ev (fun t => F₁ (X t) (Y t)) = _
    rw [s F₁]
    simp only [sym_first]
    have e := driftMean A X Y f (fun x => x.i^2) (fun x => x.j^2) (fun x => x.k^2)
      Vec.cube (fun y => y.i^2) (fun y => y.j^2) (fun y => y.k^2) Vec.cube
    unfold swapLaw at l r
    rw [l,r] at e
    exact e
  · change A.ev (fun t => F₃ (X t) (Y t)) = _
    rw [s F₃]
    simp only [sym_last]
    have e := driftMean A X Y f (fun x => x.k^2) (fun x => x.i^2) (fun x => x.j^2)
      Vec.cube (fun y => y.k^2) (fun y => y.i^2) (fun y => y.j^2) Vec.cube
    unfold swapLaw at l r
    rw [l,r] at e
    exact e
  · rw [show (fun t => d t * tri (X t) (Y t) (Z t)) = (fun t => T (X t) (Y t)) from
      funext fun t => (tangent_rewrite (b t)).1, s T]
    simp only [(fun x y => (sym_pure x y).1),A.add,moments]
  · rw [show (fun t => d t * quart (X t) (Y t) (Z t)) = (fun t => W (X t) (Y t)) from
      funext fun t => (tangent_rewrite (b t)).2, s W]
    simp only [(fun x y => (sym_pure x y).2),A.add,moments]

end Coins
