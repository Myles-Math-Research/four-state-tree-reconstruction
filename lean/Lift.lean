import Vote
import BinaryLaw
noncomputable section
namespace Coins

/-- The only scalar existence assumption needed to realize prescribed
terminal masses and to weaken a star to a chosen total. -/
def UnitRoots : Prop := ∀ x : ℝ, 0 ≤ x → x ≤ 1 → ∃ u : ℝ, 0 ≤ u ∧ u ≤ 1 ∧ u^2=x

namespace Plan

theorem lift (sqrt : UnitRoots) {t : Plan} (h : t.good) : ∃ x : Trial, x.plan=t := by
  induction t with
  | tip a =>
    obtain ⟨u,l,r,e⟩ := sqrt a h.1 h.2
    exact ⟨Trial.ask u l r,by rw [Trial.plan,e]⟩
  | step a t ih =>
    obtain ⟨u,l,r,e⟩ := sqrt a h.1 h.2.1
    obtain ⟨x,j⟩ := ih h.2.2
    exact ⟨Trial.step u l r x,by rw [Trial.plan,e,j]⟩
  | fork l r il ir =>
    obtain ⟨x,i⟩ := il h.1
    obtain ⟨y,j⟩ := ir h.2
    exact ⟨Trial.fork x y,by rw [Trial.plan,i,j]⟩

def used : Plan → ℕ
  | tip x => if x=0 then 0 else 1
  | step _ t => used t
  | fork a b => used a + used b

theorem pruned_good {v t : Plan} (p : Pruned v t) (h : t.good) : v.good := by
  induction p with
  | tip l k => exact ⟨l,k.trans h.2⟩
  | step _ ih => exact ⟨h.1,h.2.1,ih h.2.2⟩
  | fork _ _ i j => exact ⟨i h.1,j h.2⟩

theorem pruned_trans {v t s : Plan} (p : Pruned v t) (q : Pruned t s) : Pruned v s := by
  induction p generalizing s with
  | tip l k =>
    cases q with
    | tip _ u => exact .tip l (k.trans u)
  | step _ ih =>
    cases q with
    | step d => exact .step (ih d)
  | fork _ _ i j =>
    cases q with
    | fork a b => exact .fork (i a) (j b)

theorem halving {t : Plan} (h : t.good) :
    ∃ a b : Plan, Pruned a t ∧ Pruned b t ∧ a.mass+b.mass=t.mass ∧
      a.used+b.used=t.used ∧ a.used ≤ b.used ∧ b.used ≤ a.used+1 := by
  induction t with
  | tip x =>
    refine ⟨tip 0,tip x,.tip le_rfl h.1,.tip h.1 le_rfl,?_⟩
    simp [used,mass]
    split <;> decide
  | step r t ih =>
    obtain ⟨a,b,p,q,s,u,v,w⟩ := ih h.2.2
    exact ⟨step r a,step r b,.step p,.step q,by rw [mass,mass,mass,← mul_add,s],u,v,w⟩
  | fork x y ix iy =>
    obtain ⟨a,b,p,q,s,u,v,w⟩ := ix h.1
    obtain ⟨c,d,i,j,k,r,m,n⟩ := iy h.2
    by_cases cmp : a.used+d.used ≤ b.used+c.used
    · refine ⟨fork a d,fork b c,.fork p j,.fork q i,?_,?_,?_,?_⟩
      · simp only [mass]; linarith only [s,k]
      all_goals simp only [used]; omega
    · refine ⟨fork b c,fork a d,.fork q i,.fork p j,?_,?_,?_,?_⟩
      · simp only [mass]; linarith only [s,k]
      all_goals simp only [used]; omega

theorem keep_half {t : Plan} (h : t.good) :
    ∃ v, Pruned v t ∧ t.mass ≤ 2*v.mass ∧ 2*v.used ≤ t.used+1 := by
  obtain ⟨a,b,p,q,s,u,v,w⟩ := halving h
  rcases le_total a.mass b.mass with i|i
  · exact ⟨b,q,by linarith,by omega⟩
  · exact ⟨a,p,by linarith,by omega⟩

theorem keep_quarter {t : Plan} (h : t.good) :
    ∃ v, Pruned v t ∧ t.mass ≤ 4*v.mass ∧ 4*v.used ≤ t.used+3 := by
  obtain ⟨u,p,i,j⟩ := keep_half h
  obtain ⟨v,q,k,r⟩ := keep_half (pruned_good p h)
  exact ⟨v,pruned_trans q p,by linarith,by omega⟩

theorem retained (sqrt : UnitRoots) {t : Plan} (h : t.good) (e : t.cost 2 ≤ 1) :
    ∃ u : Retained t.mass, Pruned u.profile.plan t ∧ 4*u.profile.plan.used ≤ t.used+3 := by
  obtain ⟨v,p,k,n⟩ := keep_quarter h
  obtain ⟨x,r⟩ := lift sqrt (pruned_good p h)
  obtain ⟨q,l,b,d⟩ := sqrt (1/100000) (by norm_num) (by norm_num)
  subst v
  exact ⟨⟨x,(pruning p h).2.2.trans e,k,q,l,b,d⟩,p,n⟩

theorem shape_best (t : Plan) : t.shape.best = t.best := by
  induction t with
  | tip => rfl
  | step _ _ ih => simp [shape,best,ih]
  | fork _ _ il ir => simp [shape,best,il,ir]

end Plan

theorem Law.cor_bounds (x : Law) : 0 ≤ x.cor ∧ x.cor ≤ 1 := by
  refine ⟨x.avg.pos fun _ => abs_nonneg _,?_⟩
  have h := x.avg.mono (g:=fun _ => 1) (fun i => (row_bound (x.valid i)).2.1)
  rwa [x.avg.const] at h

theorem star_scale (sqrt : UnitRoots) {l xs} (s : Sources l (List.map BinaryVote.t xs))
    {m : ℝ} (pos : 0 ≤ m) (keep : m ≤ sideMass l) :
    ∃ q : ℝ, 0 ≤ q ∧ q ≤ 1 ∧ q^2*squaredVotes xs=m/H := by
  have h := sources_bound s
  have eq : sqMass (xs.map BinaryVote.t) = squaredVotes xs := by
    clear s h keep
    induction xs with
    | nil => rfl
    | cons x l ih =>
      simpa only [List.map_cons,sqMass,squaredVotes,weight] using congrArg (fun t => x.t^2+t) ih
  rw [eq] at h
  have p : 0 < H := by unfold H; norm_num
  have lo := div_nonneg pos p.le
  have hi : m/H ≤ squaredVotes xs := (div_le_iff₀ p).mpr (by linarith)
  rcases (lo.trans hi).eq_or_lt with e|v
  · exact ⟨0,le_rfl,zero_le_one,by rw [← e,mul_zero]; linarith⟩
  obtain ⟨q,b,c,f⟩ := sqrt _ (div_nonneg lo v.le) ((div_le_one v).mpr hi)
  exact ⟨q,b,c,by rw [f,div_mul_cancel₀ _ v.ne']⟩

end Coins
