import Many
import LogBound
noncomputable section
namespace Coins.Plan

/-! A finite proof of the known complete-information upper comparison,
conditional only on the indicated moment saving at each product. -/
def shape : Plan → Plan
  | tip _ => tip 1
  | step r t => step r t.shape
  | fork l r => fork l.shape r.shape

def carries (t : Plan) (a : ℝ) : Prop :=
  ∃ v : Plan, v.shape=t.shape ∧ v.good ∧ v.cost 2 ≤ 1 ∧ v.mass = a

theorem shrink_shape (t : Plan) (c : ℝ) : (t.shrink c).shape = t.shape := by
  induction t with
  | tip => rfl
  | step _ _ i => simp [shrink,shape,i]
  | fork _ _ i j => simp [shrink,shape,i,j]

theorem shrink_good {t : Plan} {c : ℝ} (h : t.good) (l : 0 ≤ c) (u : c ≤ 1) :
    (t.shrink c).good := by
  induction t with
  | tip _ => exact ⟨mul_nonneg l h.1,(mul_le_of_le_one_left h.1 u).trans h.2⟩
  | step _ _ i => exact ⟨h.1,h.2.1,i h.2.2⟩
  | fork _ _ i j => exact ⟨i h.1,j h.2⟩

theorem smaller {t : Plan} {a b : ℝ} (h : t.carries a) (l : 0 ≤ b) (u : b ≤ a) :
    t.carries b := by
  rcases (le_trans l u).eq_or_lt with hz|hp
  · rwa [show b=a by linarith]
  obtain ⟨v,f,g,k,e⟩ := h
  have c := div_nonneg l hp.le
  have d : b/a ≤ 1 := (div_le_one hp).mpr u
  refine ⟨v.shrink (b/a),(shrink_shape _ _).trans f,shrink_good g c d,?_,?_⟩
  · rw [shrink_cost _ _ c]
    exact (mul_le_of_le_one_right (sq_nonneg _) k).trans (by simpa using pow_le_pow_left₀ c d 2)
  · rw [shrink_mass,e,div_mul_cancel₀ _ hp.ne']

def tax (a b : ℝ) := 2*a*b+b^2

theorem tax_bounds {a b : ℝ} (pa : 0 ≤ a) (pb : 0 ≤ b)
    (ha : a ≤ 1/20) (hb : b ≤ 1/20) :
    0 ≤ 1-tax a b ∧ 1-tax a b ≤ 1 ∧ (1-tax a b)^2+tax a b ≤ 1 := by
  have lo : 0 ≤ tax a b := by unfold tax; nlinarith [sq_nonneg b]
  have hi : tax a b ≤ 1 := by
    unfold tax
    linarith only [mul_le_mul ha hb pb (by norm_num),pow_le_pow_left₀ pb hb 2]
  exact ⟨by linarith,by linarith,by nlinarith⟩

theorem paid_fork {l r : Plan} {a b : ℝ} (x : l.carries a) (y : r.carries b)
    (pa : 0 ≤ a) (pb : 0 ≤ b) (ha : a ≤ 1/20) (hb : b ≤ 1/20) :
    (fork l r).carries ((a+b)*(1-3*a*b)) := by
  obtain ⟨u,eu,gu,cu,mu⟩ := x
  obtain ⟨v,ev,gv,cv,mv⟩ := y
  obtain ⟨i,j,k⟩ := tax_bounds pa pb ha hb
  obtain ⟨p,q,s⟩ := tax_bounds pb pa hb ha
  let f := 1-tax a b
  let g := 1-tax b a
  refine ⟨fork (u.shrink f) (v.shrink g),?_,⟨shrink_good gu i j,shrink_good gv p q⟩,?_,?_⟩
  · simp only [shape,shrink_shape,eu,ev]
  · rw [fork_budget,shrink_cost 2 f i,shrink_cost 2 g p,shrink_mass,shrink_mass,mu,mv]
    have d := prune_charge a b (f*a) (g*b) (mul_nonneg i pa) (mul_nonneg p pb)
      (mul_le_of_le_one_left pa j) (mul_le_of_le_one_left pb q)
    have k' : f^2+(2*a*b+b^2) ≤ 1 := k
    have s' : g^2+(2*b*a+a^2) ≤ 1 := s
    constructor
    · linarith only [k',d.1,mul_le_of_le_one_right (sq_nonneg f) cu]
    · linarith only [s',d.2,mul_le_of_le_one_right (sq_nonneg g) cv]
  · rw [mass,shrink_mass,shrink_mass,mu,mv]
    dsimp [f,g,tax]; ring

/-- The only nontrivial external hypothesis is the saving in the fork
constructor, with A and B the means of squared posterior energies. -/
inductive Information : Plan → ℝ → Prop
  | tip (m : ℝ) (p : 0 ≤ m) (u : m ≤ 3) : Information (Plan.tip 1) m
  | step {m : ℝ} {t : Plan} (r : ℝ) (lo : 0 ≤ r) (hi : r ≤ 1) (h : Information t m) :
      Information (Plan.step r t) (r*m)
  | fork {a b : ℝ} {l r : Plan} (left : Information l a) (right : Information r b)
      (m A B : ℝ) (p : 0 ≤ m) (u : m ≤ 3) (x : a^2 ≤ A) (y : b^2 ≤ B)
      (saving : m ≤ a+b-(A*b+a*B)/1000) :
      Information (Plan.fork l r) m

theorem complete {t : Plan} {m : ℝ} (h : Information t m) :
    0 ≤ m ∧ m ≤ 3 ∧ t.carries (m/60) := by
  induction h with
  | tip m p u =>
    have c : 0 ≤ m/60 := by linarith
    have d : m/60 ≤ 1 := by linarith
    exact ⟨p,u,tip (m/60),rfl,⟨c,d⟩,by rw [cost]; nlinarith,rfl⟩
  | step r lo hi _ ih =>
    obtain ⟨p,u,v,f,g,c,e⟩ := ih
    exact ⟨mul_nonneg lo p,(mul_le_of_le_one_left p hi).trans u,step r v,
      by simp [shape,f],⟨lo,hi,g⟩,c,by rw [mass,e]; ring⟩
  | @fork a b l r _ _ m A B p u x y saving il ir =>
    obtain ⟨pa,ha,xl⟩ := il
    obtain ⟨pb,hb,xr⟩ := ir
    refine ⟨p,u,smaller (paid_fork xl xr (by linarith) (by linarith)
      (by linarith) (by linarith)) (by linarith) ?_⟩
    linarith only [saving,mul_le_mul_of_nonneg_right x pb,mul_le_mul_of_nonneg_left y pa,
      mul_nonneg (mul_nonneg pa pb) (add_nonneg pa pb)]

theorem full_cost {t : Plan} {m C : ℝ} (h : Information t m)
    (maximal : ∀ x, t.carries x → x ≤ C) : m ≤ 60*C := by
  linarith only [maximal _ (complete h).2.2]

end Coins.Plan
