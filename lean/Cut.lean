import Problem
noncomputable section
namespace Coins

/-- Binary expansion. tip 0 can also stand for an unused terminal.
step stores the square of the transmission parameter. -/
inductive Plan
  | tip : ℝ → Plan
  | step : ℝ → Plan → Plan
  | fork : Plan → Plan → Plan

namespace Plan
def mass : Plan → ℝ
  | tip x => x
  | step r t => r*t.mass
  | fork l r => l.mass+r.mass

def best : Plan → ℝ
  | tip _ => 1
  | step r t => r*t.best
  | fork l r => max l.best r.best

def good : Plan → Prop
  | tip x => 0 ≤ x ∧ x ≤ 1
  | step r t => 0 ≤ r ∧ r ≤ 1 ∧ t.good
  | fork l r => l.good ∧ r.good

inductive Spine : Plan → Plan → ℝ → ℝ → Prop
  | here (t : Plan) : Spine t t 1 0
  | edge {t v : Plan} {L S : ℝ} (r : ℝ) (p : Spine t v L S) :
    Spine (step r t) v (r*L) (r*S)
  | left {l v : Plan} {L S : ℝ} (r : Plan) (p : Spine l v L S) :
    Spine (fork l r) v L (S+r.mass)
  | right {r v : Plan} {L S : ℝ} (l : Plan) (p : Spine r v L S) :
    Spine (fork l r) v L (l.mass+S)

theorem split {t v : Plan} {L S : ℝ} (p : Spine t v L S) :
    t.mass = L*v.mass+S := by
  induction p with
  | here => simp
  | edge _ _ h => simp only [mass,h]; ring
  | left _ _ h => simp only [mass,h]; ring
  | right _ _ h => simp only [mass,h]; ring

theorem descend (t : Plan) (h : t.good) (C f : ℝ) (hf : 0 ≤ f) (hc : C/4 ≤ f*t.mass) :
    ∃ v L S, Spine t v L S ∧ C/4 ≤ f*(L*v.mass) ∧
       (f*(L*v.mass) ≤ C/2 ∨ f*(L*v.mass) ≤ f*t.best) := by
  induction t generalizing f with
  | tip x =>
    refine ⟨tip x,1,0,Spine.here _,?_,Or.inr ?_⟩
    · simpa only [one_mul] using hc
    · simp only [mass,best,one_mul]
      exact mul_le_mul_of_nonneg_left h.2 hf
  | step r t ih =>
    obtain ⟨v,L,S,p,a,b⟩ := ih h.2.2 (f*r) (mul_nonneg hf h.1) (by simpa [mass,mul_assoc] using hc)
    refine ⟨v,r*L,r*S,Spine.edge r p,?_,?_⟩
    · simpa only [mul_assoc] using a
    · simpa only [best,mul_assoc] using b
  | fork l r il ir =>
    by_cases stop : f*(fork l r).mass ≤ C/2
    · exact ⟨fork l r,1,0,Spine.here _,by simpa using hc,Or.inl (by simpa using stop)⟩
    simp only [mass] at stop
    by_cases a : C/4 ≤ f*l.mass
    · obtain ⟨v,L,S,p,u,w⟩ := il h.1 f hf a
      refine ⟨v,L,S+r.mass,Spine.left r p,u,?_⟩
      exact w.imp_right (fun q => le_trans q (mul_le_mul_of_nonneg_left (le_max_left _ _) hf))
    · obtain ⟨v,L,S,p,u,w⟩ := ir h.2 f hf (by linarith)
      refine ⟨v,L,l.mass+S,Spine.right l p,u,?_⟩
      exact w.imp_right (fun q => le_trans q (mul_le_mul_of_nonneg_left (le_max_right _ _) hf))

theorem nonneg (t : Plan) (h : t.good) : 0 ≤ t.mass ∧ 0 ≤ t.best := by
  induction t with
  | tip _ => exact ⟨h.1,zero_le_one⟩
  | step r t ih => exact ⟨mul_nonneg h.1 (ih h.2.2).1,mul_nonneg h.1 (ih h.2.2).2⟩
  | fork l r il ir =>
    exact ⟨add_nonneg (il h.1).1 (ir h.2).1,le_max_of_le_left (il h.1).2⟩

theorem side_nonneg {t v : Plan} {L S : ℝ} (p : Spine t v L S) (h : t.good) : 0 ≤ S := by
  induction p with
  | here => exact le_rfl
  | edge _ _ ih => exact mul_nonneg h.1 (ih h.2.2)
  | left _ _ ih => exact add_nonneg (ih h.1) (nonneg _ h.2).1
  | right _ _ ih => exact add_nonneg (nonneg _ h.1).1 (ih h.2)

theorem centroid (t : Plan) (h : t.good) (m : 0 ≤ t.mass) :
    ∃ v L S, Spine t v L S ∧ t.mass/4 ≤ L*v.mass ∧
      (t.mass - t.best)/2 ≤ S ∧ (2*t.best ≤ t.mass → t.mass/2 ≤ S) := by
  obtain ⟨v,L,S,p,a,b⟩ := descend t h t.mass 1 zero_le_one (by linarith)
  have pos := (nonneg t h).2
  have sn := side_nonneg p h
  have d := split p
  refine ⟨v,L,S,p,by linarith,?_,?_⟩
  · rcases b with b|b
    · linarith
    · by_cases e : t.best ≤ t.mass
      · linarith
      · linarith
  · intro c
    rcases b with b|b <;> linarith

end Plan
end Coins
