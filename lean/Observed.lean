import CombineLaw
noncomputable section
namespace Coins

def questions : Avg (Bool × Bool) where
  ev := fun f => (f (true,true)+f (true,false)+f (false,true)+f (false,false))/4
  add := by intro f g; ring
  smul := by intro k f; ring
  const := by intro c; ring
  mono := by
    intro f g h
    linarith only [h (true,true),h (true,false),h (false,true),h (false,false)]

def reply (t : ℝ) : Bool × Bool → Vec
  | (true,true) => ⟨t,0,0⟩
  | (true,false) => ⟨-t,0,0⟩
  | (false,true) => ⟨0,t,0⟩
  | (false,false) => ⟨0,-t,0⟩

theorem either_sign {a : ℝ} (h : a^2=1) : a=1 ∨ a= -1 := by
  rcases mul_eq_zero.mp (show (a-1)*(a+1)=0 by linarith only [h]) with e|e
  · exact Or.inl (by linarith)
  · exact Or.inr (by linarith)

def questionLaw (t : ℝ) (lo : 0 ≤ t) (hi : t ≤ 1) : Law where
  space := Bool × Bool
  avg := questions
  obs := reply t
  valid := by
    rintro ⟨a,b⟩
    cases a <;> cases b <;> simp [Row.valid,Vec.row,atSpin,reply] <;>
      repeat' first | constructor | linarith
  signs := by
    intro a b i j f
    rcases either_sign i with rfl|rfl <;> rcases either_sign j with rfl|rfl <;>
      simp [questions,reply,flip] <;> ring
  swap := by
    intro f
    simp [questions,reply,Vec.exchange]
    ring

theorem question_moments (t : ℝ) (lo : 0 ≤ t) (hi : t ≤ 1) :
    (questionLaw t lo hi).msg = ⟨t^2/2,0,0,(t^2)^2/2⟩ ∧ (questionLaw t lo hi).last = 0 := by
  simp only [questionLaw,Law.msg,moments,Law.last,extra,questions,reply,Vec.cube,Message.mk.injEq]
  repeat' first | constructor | ring

/-- A finite observation tree. A terminal records the correlation of its
private output noise. An edge stores its copy probability. -/
inductive Trial
  | ask (t : ℝ) (lo : 0 ≤ t) (hi : t ≤ 1)
  | step (t : ℝ) (lo : 0 ≤ t) (hi : t ≤ 1) (x : Trial)
  | fork (x y : Trial)

namespace Trial

def plan : Trial → Plan
  | ask t _ _ => .tip (t^2)
  | step t _ _ x => .step (t^2) x.plan
  | fork x y => .fork x.plan y.plan

def law : Trial → Law
  | ask t lo hi => questionLaw t lo hi
  | step t lo hi x => x.law.step t lo hi
  | fork x y => x.law.fork y.law

theorem recursion (x : Trial) (E : ℝ) (e : x.plan.cost 2 ≤ E) :
    Raw x.plan.mass E x.law.msg x.law.last := by
  induction x generalizing E with
  | ask t lo hi =>
    rw [law,(question_moments t lo hi).1,(question_moments t lo hi).2]
    exact Raw.tip t E e
  | step t lo hi x ih =>
    rw [law,(Law.step_msg x.law t lo hi).1,(Law.step_msg x.law t lo hi).2]
    exact Raw.step t lo hi (ih E e)
  | fork x y ix iy =>
    rw [plan,Plan.fork_budget] at e
    exact Law.fork_raw x.law y.law (ix _ e.1) (iy _ e.2)

/-- The weak coordinate theorem, without hypotheses on posterior moments,
symmetry, independence or an external full-observation comparison. -/
theorem recovery (x : Trial) (e : x.plan.cost 2 ≤ 1/10000000000) :
    let v := x.law.avg.ev (fun t => |(x.law.obs t).i|)
    x.plan.mass ≤ 51200000*v^2 ∧ x.law.msg.p ≤ x.plan.mass := by
  have h := x.recursion _ e
  have u := bootstrap h
  obtain ⟨r,w,c⟩ := u.2 le_rfl
  have p := coordinate _ _ _ r (by norm_num)
  refine ⟨?_,le_trans c.first (capMax_small w u.1 le_rfl)⟩
  exact absolute _ _ _ _ u.1
    (x.law.avg.pos (f:=fun t => |(x.law.obs t).i|) (fun _ => abs_nonneg _))
    p.1 p.2 (interpolation x.law.avg (fun t => (x.law.obs t).i))

end Trial
end Coins
