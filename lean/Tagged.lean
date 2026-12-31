import Factor
import Charge
noncomputable section
namespace Coins

/-! Weak terminal data. The prior comparison uses an extra Potts step of
strength t before projection, never a full-rank claim about a projection. -/

def askU (a : ℝ) : Row := ⟨1,a,0,0⟩
def askV (b : ℝ) : Row := ⟨1,0,b,0⟩
def askX (c : ℝ) : Row := ⟨1,0,0,c⟩

theorem weaken (a t : ℝ) :
    pass t (askU a) = askU (t*a) ∧ pass t (askV a) = askV (t*a) := by
  simp [pass,askU,askV]

theorem tagged_leaf (t : ℝ) :
    (t^2+(-t)^2+0+0)/4=t^2/2 ∧ (0+0+t^2+(-t)^2)/4=t^2/2 ∧
    (t^4+(-t)^4+0+0)/4=(t^2)^2/2 := by
  constructor
  · ring
  · constructor <;> ring

theorem cube_le {x : Vec} (h : x.ok) : |x.cube| ≤ x.energy := by
  unfold Vec.cube Vec.energy size
  rw [abs_mul]
  apply le_trans (mul_le_of_le_one_right (abs_nonneg _) h.2.2)
  rw [abs_le]
  constructor <;> linarith only [sq_nonneg (x.i+x.j),sq_nonneg (x.i-x.j),
    sq_nonneg x.k,sq_nonneg x.i,sq_nonneg x.j]

variable {Ω : Type} {A : Avg Ω}

/-- Mixed second moments are the three conditional-expectation tower identities.
The complete signal bound is the external comparison at the weakened leaves. -/
structure Full (A : Avg Ω) (X : Ω → Vec) (s : ℝ) where
  more : Ω → Vec
  i : A.ev (fun t => (X t).i*(more t).i) = A.ev (fun t => (X t).i^2)
  j : A.ev (fun t => (X t).j*(more t).j) = A.ev (fun t => (X t).j^2)
  k : A.ev (fun t => (X t).k*(more t).k) = A.ev (fun t => (X t).k^2)
  ext : A.ev (fun t => (more t).energy) ≤ 3*s

theorem small_of_full {X : Ω → Vec} {s : ℝ} (f : Full A X s)
    (h : ∀ t, (X t).ok) (u : swapLaw A X) : (moments A X).Small s := by
  have i := weak_domination A _ _ f.i
  have j := weak_domination A _ _ f.j
  have k := weak_domination A _ _ f.k
  have d : A.ev (fun t => (X t).energy) ≤ 3*s := by
    apply le_trans _ f.ext
    simp only [Vec.energy,size,A.add]
    linarith only [i,j,k]
  refine ⟨A.pos fun _ => sq_nonneg _,A.pos fun _ => sq_nonneg _,?_,?_⟩
  · rwa [energyMean A X u] at d
  · exact le_trans (A.absBound _ _ (fun t => cube_le (h t))) d

/-- Local representation using product marginals for both inputs. -/
inductive Experiment : ℝ → ℝ → Message → Prop
  | tip (t E : ℝ) (en : (t^2)^2 ≤ E) : Experiment (t^2) E ⟨t^2/2,0,0,(t^2)^2/2⟩
  | step {x E : ℝ} {m : Message} (t : ℝ) (lo : 0 ≤ t) (hi : t ≤ 1)
      (child : Experiment x E m) : Experiment (t^2*x) E (m.scale t)
  | fork {a b E : ℝ} {Ω : Type} (A : Avg Ω) (X Y Z : Ω → Vec) (d : Ω → ℝ)
      (left : Experiment a (E-(a+b)^2+a^2) (moments A X))
      (right : Experiment b (E-(a+b)^2+b^2) (moments A Y))
      (bayes : ∀ t, Bayes (X t) (Y t) (Z t) (d t))
      (product : independentXY A X Y) (sign : signLaw A X Y)
      (swapX : swapLaw A X) (swapY : swapLaw A Y)
      (fullX : Full A X a) (fullY : Full A Y b) :
      Experiment (a+b) E (joint A Z d)

theorem reduce {x E : ℝ} {m : Message} (h : Experiment x E m) : Route x E m := by
  induction h with
  | tip t E e => exact Route.tip _ _ (sq_nonneg _) e
  | step t lo hi _ a => exact Route.step t lo hi a
  | fork A X Y Z d _ _ bayes product sign sx sy fx fy l r =>
    have u := small_of_full fx (fun t => (bayes t).bx) sx
    have v := small_of_full fy (fun t => (bayes t).by') sy
    exact Route.fork l r u v
      (combine A (run l).1 (run r).1 u v (factor A bayes product sign sx sy))

def TaggedClaim : Prop := ∀ {Ω : Type} (A : Avg Ω) (X : Ω → Vec) (C : ℝ),
    Experiment (C/10000) (1/100000000) (moments A X) →
    C ≤ 512000000000 * A.ev (fun t => |(X t).i|)^2

theorem tagged : TaggedClaim := by
  intro Ω A X C h
  have r := reduce h
  obtain ⟨a,b⟩ := coordinate _ _ _ r le_rfl
  have v := absolute _ _ _ _ (run r).1 (A.pos (f:=fun t => |(X t).i|) (fun _ => abs_nonneg _))
    a b (interpolation A (fun t => (X t).i))
  linarith only [v]

end Coins
