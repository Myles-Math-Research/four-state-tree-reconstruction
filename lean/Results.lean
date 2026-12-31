import MainResult
import Shapes
import Optimal
import Critical

/-!
The dependency root of the verification package. In addition to the
statements below, see the proof map for Coins.reconstruction,
Coins.Fixed.retained_tail, Coins.DesignVariance.balanced_tail,
Coins.threshold, Coins.crossover, Coins.FiveShape.all_trees,
Coins.reduced_five and Coins.six_reversal.
-/
noncomputable section
namespace Coins

theorem Plan.shape_tips (t : Plan) : t.shape.tips = t.tips := by
  induction t with
  | tip => rfl
  | step _ _ ih => exact ih
  | fork _ _ i j => simp only [shape,tips,i,j]

/-- Squared finite bound at the actual normalized capacity for three
or more terminals. The scores F and B below are advantages over guessing.
Only the upper bound needs Information, as isolated below. -/
theorem capacity_lower (t : Plan) {C B : ℝ} (h : Plan.Capacity 2 t C) (many : 3 ≤ t.tips)
    (tests : ∀ v : Plan, v.shape=t.shape → v.ready → 3 ≤ v.tips → Available v B) :
    C*(C-t.best) ≤ 128000*H^2*(2*B)^2 := by
  obtain ⟨v,s,g,e,m⟩ := (h.optimal (by decide)).attained
  have k : 3 ≤ v.tips := by rw [← v.shape_tips,s,t.shape_tips]; exact many
  have b : v.best=t.best := by rw [← v.shape_best,s,t.shape_best]
  have r := balanced_test v ⟨g,e⟩ B k (tests v s ⟨g,e⟩ k)
  rwa [m,b] at r

theorem capacity_upper (t : Plan) {C m F : ℝ} (h : Plan.Capacity 2 t C)
    (full : Plan.Information t m) (binary : F^2 ≤ m/4) : F^2 ≤ 15*C := by
  linarith only [h.information full,binary]

/-- Recover one coordinate at the full optimum, with a real terminal
experiment that may be simulated from complete observations. -/
theorem full_coordinate (t : Plan) {C : ℝ} (h : Plan.Capacity 2 t C) :
    ∃ (x : Trial) (q : ℝ) (l : 0 ≤ q) (u : q ≤ 1),
      x.plan.shape=t.shape ∧ q^2=1/100000 ∧
      C ≤ 5120000000000 * (x.dilute q l u).law.cor^2 := by
  obtain ⟨v,s,g,e,m⟩ := (h.optimal (by decide)).attained
  obtain ⟨x,p⟩ := Plan.lift real_roots g
  obtain ⟨q,l,u,z⟩ := real_roots (1/100000) (by norm_num) (by norm_num)
  subst v
  exact ⟨x,q,l,u,s,z,m ▸ (x.unit_profile e q l u z).1⟩

end Coins
