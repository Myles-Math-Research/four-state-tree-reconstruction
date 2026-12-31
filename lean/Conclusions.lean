import Observed
noncomputable section
namespace Coins
namespace Trial

/-- The unscaled terminal correlation is a square root of the prescribed
leaf mass. On dilution only the terminal observations change. -/
def dilute (q : ℝ) (lo : 0 ≤ q) (hi : q ≤ 1) : Trial → Trial
  | ask t l h => ask (q*t) (mul_nonneg lo l) ((mul_le_of_le_one_left l hi).trans h)
  | step t l h x => step t l h (x.dilute q lo hi)
  | fork x y => fork (x.dilute q lo hi) (y.dilute q lo hi)

theorem dilute_plan (x : Trial) (q : ℝ) (lo : 0 ≤ q) (hi : q ≤ 1) :
    (x.dilute q lo hi).plan = x.plan.shrink (q^2) := by
  induction x with
  | ask => simp [dilute,plan,mul_pow,Plan.shrink]
  | step _ _ _ _ h => simp only [dilute,plan,Plan.shrink,h]
  | fork _ _ h k => simp only [dilute,plan,Plan.shrink,h,k]

theorem unit_profile (x : Trial) (e : x.plan.cost 2 ≤ 1)
    (q : ℝ) (lo : 0 ≤ q) (hi : q ≤ 1) (scale : q^2=1/100000) :
    let y := (x.dilute q lo hi).law
    x.plan.mass ≤ 5120000000000*y.avg.ev (fun i => |(y.obs i).i|)^2 ∧
      y.msg.p ≤ x.plan.mass/100000 := by
  have t : (x.dilute q lo hi).plan.cost 2 ≤ 1/10000000000 := by
    rw [dilute_plan,Plan.shrink_cost _ _ (sq_nonneg q),scale]
    linarith only [e]
  have u := (x.dilute q lo hi).recovery t
  rw [dilute_plan,Plan.shrink_mass,scale] at u
  dsimp only at u ⊢
  constructor <;> linarith only [u]

end Trial

/-- Combine the path selection with the two conditional tests. The
premise about tests is needed only when both blocks have positive mass.
The variable B measures advantage, hence twice B bounds correlations. -/
theorem finite_frontier (t : Plan) (h : t.good) (B : ℝ)
    (tests : ∀ z d s, Plan.Spine t z d s → 0 < d*z.mass → 0 < s →
        ∃ L u v : ℝ, L^2=d ∧ z.mass ≤ H*u^2 ∧ s ≤ 16000*H*v^2 ∧ |L*u*v| ≤ 2*B) :
    t.mass*(t.mass-t.best) ≤ 128000*H^2*(2*B)^2 := by
  have p := (Plan.nonneg t h).1
  obtain ⟨z,d,s,j,a,b,_⟩ := Plan.centroid t h p
  have ps := Plan.side_nonneg j h
  have n : 0 ≤ 128000*H^2*(2*B)^2 :=
    mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (sq_nonneg _)
  by_cases i : 0 < d*z.mass
  · rcases ps.eq_or_lt with e|v
    · exact (mul_nonpos_of_nonneg_of_nonpos p (by linarith)).trans n
    obtain ⟨L,u,w,g,c,k,r⟩ := tests z d s j i v
    subst d
    exact paired t z L s u w (2*B) j a b p ps c k r
  · have u : t.mass=0 := by linarith
    rw [u,zero_mul]; exact n

/-- The full comparison needs only the scalar saving hypothesis at forks
in Information. The remaining finite assumptions concern observable tests
and the maximality of the profile. -/
theorem main_limit (t : ℕ → Plan) (F D B m : ℕ → ℝ) (δ : ℝ) (p : 0 < δ)
    (given : ∀ n, δ ≤ F n ∧ 0 ≤ B n ∧ F n ^2 ≤ m n / 4 ∧
      (t n).best ≤ 4*D n ^2 ∧ (t n).good ∧
      Plan.Information (t n).shape (m n) ∧
      (∀ x, (t n).shape.carries x → x ≤ (t n).mass) ∧
      (∀ z d s, Plan.Spine (t n) z d s → 0 < d*z.mass → 0 < s →
        ∃ L u v : ℝ, L^2=d ∧ z.mass ≤ H*u^2 ∧ s ≤ 16000*H*v^2 ∧ |L*u*v| ≤ 2*B n))
    (direct : ∀ ε : ℝ, 0 < ε → ∃ N, ∀ n ≥ N, |D n| < ε) :
    ∃ b : ℝ, 0 < b ∧ ∃ N, ∀ n ≥ N, b ≤ B n := by
  apply limit_answer F D B (fun n => (t n).mass) (fun n => (t n).best) 15 (1024*H) δ
    (by norm_num) (by unfold H; norm_num) p _ direct
  intro n
  obtain ⟨a,b,c,d,h,i,j,k⟩ := given n
  have u := Plan.full_cost i j
  refine ⟨a,by linarith only [u,c],d,?_⟩
  intro r
  have y := diffuse (Plan.nonneg (t n) h).1 (by linarith : 0 ≤ 2*B n) r
    (finite_frontier (t n) h (B n) k)
  linarith only [y]

end Coins
