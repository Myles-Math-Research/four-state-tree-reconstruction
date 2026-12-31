import Forest
noncomputable section
namespace Coins

def starScore (xs : List BinaryVote) (q : ℝ) (lo : 0 ≤ q) (hi : q ≤ 1) :=
  let y := ((binaryStar xs).dilute q lo hi).binaryLaw
  y.avg.ev (fun i => |(y.obs i).k|)

/-- Operational interface. The correlation here is for the constructed
votes on the actual retained positions. The common-path identity and the
realization by balanced deterministic assignments are justified in the text.
No quantitative lower bound on either vote is assumed. -/
def Available (t : Plan) (B : ℝ) : Prop :=
  ∀ {z d l}, Plan.PathBlocks t z d l →
  ∀ (L : ℝ), 0 ≤ L → L^2=d →
  ∀ (u : Retained z.mass), Plan.Pruned u.profile.plan z →
  ∀ {xs n w}, Plan.Chosen l xs n w →
    2*(u.profile.plan.used+n) ≤ t.tips+1 →
  ∀ (q : ℝ) (lo : 0 ≤ q) (hi : q ≤ 1), |L*u.data.cor*starScore xs q lo hi| ≤ 2*B

theorem balanced_test (t : Plan) (h : t.ready) (B : ℝ) (many : 3 ≤ t.tips)
    (legal : Available t B) : t.mass*(t.mass-t.best) ≤ 128000*H^2*(2*B)^2 := by
  apply finite_frontier t h.1 B
  intro z d s p mz ps
  obtain ⟨l,c,e,k⟩ := Plan.separate p
  obtain ⟨i,j,a,b⟩ := Plan.path_budget c h
  obtain ⟨L,v,_,r⟩ := real_roots d a b
  obtain ⟨u,g,m⟩ := Plan.retained real_roots i.1 i.2
  obtain ⟨xs,n,w,f,y,take,num⟩ := Plan.votes_exist l j
  have space : 2*(u.profile.plan.used+n) ≤ t.tips+1 := by
    have := Plan.support z
    omega
  rw [e] at take
  obtain ⟨q,lo,hi,sc⟩ := star_scale real_roots y ps.le take
  have root : t.mass^2 ≤ 1 := (Plan.mass_bound t h.1).trans h.2
  have bound : s ≤ 1 := by linarith only [Plan.split p,mz,root,sq_nonneg (t.mass-1)]
  have small : s/H ≤ 1/2 := by unfold H; linarith only [bound]
  have st := binary_star xs q lo hi _ sc small
  exact ⟨L,u.data.cor,starScore xs q lo hi,r,u.vote.1,star bound st.1 st.2.1,
    legal c L v r u g f space q lo hi⟩

/-- Construct a feasible profile directly from the upstream second-moment
hypothesis. No extremizer or infinite-tree compactness premise is needed. -/
theorem level_test {t : Plan} {m B : ℝ} (i : Plan.Information t m) (p : 0 ≤ B)
    (legal : ∀ v : Plan, v.shape=t.shape → v.ready → 3 ≤ v.tips → Available v B)
    (small : 2*t.best ≤ m/120) : m/120 ≤ 1024*H*B := by
  obtain ⟨q,_,v,e,h,c,g⟩ := Plan.complete i
  have k : v.best=t.best := by rw [← v.shape_best,e,t.shape_best]
  have f := Plan.nonneg v h
  rcases q.eq_or_lt with zero|pos
  · rw [← zero,zero_div]
    exact mul_nonneg (by unfold H; norm_num) p
  have many : 3 ≤ v.tips := by
    by_contra bad
    have a : (v.tips:ℝ) ≤ 2 := by exact_mod_cast (show v.tips ≤ 2 by omega)
    linarith only [Plan.few v h,mul_le_mul_of_nonneg_right a f.2,k,small,g,pos]
  have z := diffuse f.1 (by linarith only [p] : 0 ≤ 2*B)
    (by linarith only [g,k,small,q] : 2*v.best ≤ v.mass)
    (balanced_test v ⟨h,c⟩ B many (legal v e ⟨h,c⟩ many))
  linarith only [z,g,q]

theorem reconstruction (t : ℕ → Plan) (F D B m : ℕ → ℝ) (δ : ℝ) (p : 0 < δ)
    (levels : ∀ n, δ ≤ F n ∧ 0 ≤ B n ∧ F n ^2 ≤ m n / 4 ∧
      (t n).best ≤ 4*D n ^2 ∧ Plan.Information (t n) (m n) ∧
      ∀ v : Plan, v.shape=(t n).shape → v.ready → 3 ≤ v.tips → Available v (B n))
    (direct : ∀ ε : ℝ, 0 < ε → ∃ N, ∀ n ≥ N, |D n| < ε) :
    ∃ b : ℝ, 0 < b ∧ ∃ N, ∀ n ≥ N, b ≤ B n := by
  apply limit_answer F D B (fun n => m n/120) (fun n => (t n).best) 30 (1024*H) δ
    (by norm_num) (by unfold H; norm_num) p _ direct
  intro n
  obtain ⟨a,b,c,d,h,i⟩ := levels n
  exact ⟨a,by linarith only [c],d,level_test h b i⟩

end Coins
