import Lift
noncomputable section
namespace Coins

/-- A square-root witness for the unit interval, using order completeness
alone. The set of subsolutions has an upper bound of one. -/
theorem real_roots : UnitRoots := by
  intro x lo hi
  let S : Set ℝ := {t | t^2 ≤ x}
  have z : (0:ℝ) ∈ S := by
    change (0:ℝ)^2 ≤ x
    simpa only [zero_pow (by decide : 2≠0)] using lo
  have one : (1:ℝ) ∈ upperBounds S := by
    intro t ht
    change t^2 ≤ x at ht
    linarith only [ht,hi,sq_nonneg (t-1)]
  obtain ⟨u,r⟩ := Real.exists_isLUB (s:=S) ⟨0,z⟩ ⟨1,one⟩
  have a : 0 ≤ u := r.1 z
  have b : u ≤ 1 := r.2 one
  refine ⟨u,a,b,le_antisymm ?_ ?_⟩
  · have smaller : u-(u^2-x)/2 ∈ upperBounds S := by
      intro t ht
      have h := r.1 ht
      change t^2 ≤ x at ht
      linarith only [ht,mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ 2-u-t by linarith only [h,b])]
    linarith only [r.2 smaller]
  · by_contra! bad
    let d := (x-u^2)/3
    have pos : 0 < d := by unfold d; linarith only [bad]
    have small : d ≤ 1 := by unfold d; linarith only [hi,sq_nonneg u]
    have larger : u+d ∈ S := by
      change (u+d)^2 ≤ x
      have e : 3*d=x-u^2 := by unfold d; ring
      linarith only [e,mul_nonneg pos.le (show 0 ≤ 3-2*u-d by linarith only [b,small])]
    linarith only [r.1 larger,pos]

end Coins
