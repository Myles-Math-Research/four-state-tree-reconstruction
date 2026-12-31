import Cut
import Binary
noncomputable section
namespace Coins.Plan

/-- max residual budget at every leaf. The form with subtraction avoids
division on a zero edge. -/
def cost (d : ℕ) : Plan → ℝ
  | tip x => x^d
  | step _ t => cost d t
  | fork l r => (l.mass+r.mass)^d + max (cost d l-l.mass^d) (cost d r-r.mass^d)

theorem fork_budget (d : ℕ) (a b : Plan) (E : ℝ) :
    cost d (fork a b) ≤ E ↔
    cost d a ≤ E-(a.mass+b.mass)^d+a.mass^d ∧ cost d b ≤ E-(a.mass+b.mass)^d+b.mass^d := by
  rw [cost,add_comm,← le_sub_iff_add_le,max_le_iff]
  constructor <;> rintro ⟨p,q⟩ <;> constructor <;> linarith

theorem mass_bound {d : ℕ} (t : Plan) (h : t.good) : t.mass^d ≤ t.cost d := by
  induction t with
  | tip => exact le_rfl
  | step r t ih =>
    have a := (nonneg t h.2.2).1
    exact le_trans (pow_le_pow_left₀ (mul_nonneg h.1 a)
      (mul_le_of_le_one_left a h.2.1) d) (ih h.2.2)
  | fork l r il _ =>
    exact le_add_of_nonneg_right (le_max_of_le_left (sub_nonneg.mpr (il h.1)))

def shrink (c : ℝ) : Plan → Plan
  | tip x => tip (c*x)
  | step r t => step r (t.shrink c)
  | fork a b => fork (a.shrink c) (b.shrink c)

theorem shrink_mass (c : ℝ) (t : Plan) : (t.shrink c).mass = c*t.mass := by
  induction t with
  | tip => rfl
  | step _ _ h => simp only [shrink,mass,h]; ring
  | fork _ _ h k => simp only [shrink,mass,h,k]; ring

theorem shrink_cost (d : ℕ) (c : ℝ) (hc : 0 ≤ c) (t : Plan) :
    (t.shrink c).cost d = c^d*t.cost d := by
  induction t with
  | tip => exact mul_pow _ _ _
  | step _ _ h => exact h
  | fork l r h k =>
    simp only [shrink,cost,shrink_mass,h,k,← mul_add,mul_pow,← mul_sub]
    rw [mul_add,mul_max_of_nonneg _ _ (pow_nonneg hc d)]

/-- Removing flow cannot increase a fork surcharge. -/
theorem prune_charge (a b x y : ℝ) (p : 0 ≤ x) (q : 0 ≤ y) (h : x ≤ a) (k : y ≤ b) :
    (x+y)^2-x^2 ≤ (a+b)^2-a^2 ∧ (x+y)^2-y^2 ≤ (a+b)^2-b^2 := by
  have t := mul_le_mul h k q (le_trans p h)
  constructor <;> nlinarith [pow_le_pow_left₀ p h 2,pow_le_pow_left₀ q k 2]

inductive Pruned : Plan → Plan → Prop
  | tip {x a : ℝ} (p : 0 ≤ x) (h : x ≤ a) : Pruned (tip x) (tip a)
  | step {t v : Plan} {r : ℝ} (h : Pruned v t) : Pruned (step r v) (step r t)
  | fork {l r a b : Plan} (p : Pruned l a) (q : Pruned r b) :
      Pruned (fork l r) (fork a b)

theorem pruning {v t : Plan} (h : Pruned v t) (a : t.good) :
    0 ≤ v.mass ∧ v.mass ≤ t.mass ∧ v.cost 2 ≤ t.cost 2 := by
  induction h with
  | tip p h => exact ⟨p,h,pow_le_pow_left₀ p h 2⟩
  | step _ i =>
    obtain ⟨p,q,k⟩ := i a.2.2
    exact ⟨mul_nonneg a.1 p,mul_le_mul_of_nonneg_left q a.1,k⟩
  | @fork l r x y _ _ i j =>
    obtain ⟨p,q,k⟩ := i a.1
    obtain ⟨s,t,m⟩ := j a.2
    refine ⟨add_nonneg p s,add_le_add q t,?_⟩
    have u := (fork_budget 2 x y _).mp le_rfl
    rw [fork_budget]
    have z := prune_charge _ _ _ _ p s q t
    constructor <;> linarith only [z,k,m,u]

/-- Dehomogenized series/parallel rule. Branch j has inverse cost
one plus u_j^(-d). At the parallel optimum both residual budgets are tight. -/
theorem parallel_rule (d : ℕ) (hd : 0 < d) (a b x y t : ℝ)
    (ha : 0 < a) (hb : 0 < b) (_hx : 0 ≤ x) (_hy : 0 ≤ y) (ht : 0 ≤ t)
    (px : (x/a)^d ≤ t^d) (py : (y/b)^d ≤ t^d) :
    x+y ≤ t*(a+b) ∧ (t*a/a)^d=t^d ∧ (t*b/b)^d=t^d := by
  have i := le_of_pow_le_pow_left₀ hd.ne' ht px
  have j := le_of_pow_le_pow_left₀ hd.ne' ht py
  rw [div_le_iff₀ ha] at i
  rw [div_le_iff₀ hb] at j
  exact ⟨by linarith,by rw [mul_div_cancel_right₀ _ ha.ne'],by rw [mul_div_cancel_right₀ _ hb.ne']⟩

end Coins.Plan

namespace Coins

theorem binary_upper (a b p q r C : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (one : r ≤ 1) (left : a ≤ C) (right : b ≤ C)
    (cap : (1-a*b)*C=a+b-2*a*b)
    (hp : p ≤ 2*a) (hq : q ≤ 2*b) (h : q ≤ 1) (f : r ≤ p+q-p*q) : r ≤ 2*C := by
  by_cases u : 1 ≤ 2*a
  · linarith
  have e := mul_le_mul_of_nonneg_right hp (sub_nonneg.mpr h)
  have t := mul_le_mul_of_nonneg_right hq (show 0 ≤ 1-2*a by linarith)
  linarith only [e,t,f,cap,mul_nonneg (mul_nonneg ha hb) (le_trans hb right)]

end Coins
