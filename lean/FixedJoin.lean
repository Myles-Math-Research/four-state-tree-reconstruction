import SignOnly
import Roots
noncomputable section
namespace Coins.Fixed

/-! Simultaneous induction for the fixed-label posterior and the proxies
in the random design. The charge is signed and the off-path votes use
a sum of independent *designs*, not independence of the observed spins. -/

theorem proxies_agree (δ : ℝ) (x y : Vec) :
    join δ x y = DesignVariance.join δ x y ∧
    diff x = DesignVariance.diff x ∧ damping x = DesignVariance.damping x :=
  ⟨rfl,rfl,rfl⟩

structure Safe (a E u P : ℝ) (x : Vec) (S : Signal) : Prop where
  mass : 0 ≤ a
  energy : a^2 ≤ E
  aux : 0 ≤ u
  box : Box x S.second (capMax a E u)
  paid : reserve a E u ≤ pay x + P
  mixed : |S.mixed| ≤ 100000*a*u
  i : S.fourth.i ≤ 100000*a^2
  j : S.fourth.j ≤ 100000*a^2
  k : S.fourth.k ≤ 100000*a^2

namespace Safe
variable {a b E u v w P R : ℝ} {x y : Vec} {S T : Signal}

theorem leaf_control (t : ℝ) (lo : 0 ≤ t) (hi : t ≤ 1) (label : Bool)
    (en : (2*t^2)^2 ≤ E) :
    Safe (2*t^2) E 0 0 (tip label (2*t^2)) (Signal.ask t lo hi label) := by
  have pos : 0 ≤ 2*t^2 := by linarith only [sq_nonneg t]
  obtain ⟨s,h,i,j,k⟩ := Signal.ask_stats t lo hi label
  obtain ⟨l,p,_⟩ := leaf label pos en
  refine ⟨pos,en,le_rfl,?_,p,?_,i,j,k⟩
  · rw [s]; exact l
  · rw [h,abs_zero,mul_zero]

theorem step (t : ℝ) (lo : 0 ≤ t) (hi : t ≤ 1) (c : Safe a E u P x S) :
    Safe (t^2*a) E (t*u) (t^2*P) (x.attenuate (t^2)) (S.step t lo hi) := by
  have z := sq_nonneg t
  have ts : t^2 ≤ 1 := by nlinarith
  have p := mul_nonneg z c.mass
  obtain ⟨s,g,f⟩ := S.step_stats t lo hi
  obtain ⟨l,r,_⟩ := along c.mass lo hi c.box c.paid
  refine ⟨p,(pow_le_pow_left₀ p (mul_le_of_le_one_left c.mass ts) 2).trans c.energy,
    mul_nonneg lo c.aux,?_,r,?_,?_,?_,?_⟩
  · rw [s]; exact l
  · rw [g,abs_mul,abs_of_nonneg (pow_nonneg lo 3)]
    linarith only [mul_le_mul_of_nonneg_left c.mixed (pow_nonneg lo 3)]
  all_goals rw [f]; simp only [Vec.attenuate]
  · linarith only [mul_le_mul_of_nonneg_left c.i (pow_nonneg lo 4)]
  · linarith only [mul_le_mul_of_nonneg_left c.j (pow_nonneg lo 4)]
  · linarith only [mul_le_mul_of_nonneg_left c.k (pow_nonneg lo 4)]

theorem small (c : Safe a E u P x S) (en : E ≤ 1/10000000000) : S.Small a := by
  have h := capMax_small u c.mass en
  refine ⟨?_,fourth_all S.avg S.obs c.i c.j c.k⟩
  simp only [Vec.energy,size,S.avg.add]
  change S.second.i + S.second.j + S.second.k ≤ 3*a
  linarith only [h,c.box.1.2.2,c.box.2.1.2.2,c.box.2.2.2.2]

theorem ranges (c : Safe a E u P x S) (en : E ≤ 1/10000000000) :
    0 ≤ mid x ∧ mid x ≤ 1/2 ∧ 0 ≤ x.k ∧ x.k ≤ 1/2 := by
  have h := capMax_small u c.mass en
  have j := tiny c.energy (by linarith only [en])
  obtain ⟨⟨pi,xi,si⟩,⟨pj,xj,sj⟩,⟨pk,xk,sk⟩⟩ := c.box
  unfold mid
  exact ⟨by linarith,by linarith,pk,by linarith⟩

theorem damp (c : Safe a E u P x S) (en : E ≤ 1/10000000000) :
    DesignVariance.damping x ^ 2 ≤ 1 := by
  have sm := tiny c.energy (by linarith only [en])
  obtain ⟨p,h⟩ := damping_bounds c.box (capMax_small u c.mass en) (by linarith)
  change damping x ^ 2 ≤ 1
  exact (pow_le_pow_left₀ p h 2).trans (by norm_num)

theorem fork (en : E ≤ 1/10000000000) (hw : (a+b)*w=a*u+b*v+a*b) (pw : 0 ≤ w)
    (l : Safe a (E-(a+b)^2+a^2) u P x S) (r : Safe b (E-(a+b)^2+b^2) v R y T) :
    Safe (a+b) E w (P+R+2*(diff x*diff y)) (join (loss a b u v) x y) (S.fork T) := by
  have ab := mul_nonneg l.mass r.mass
  have el : E-(a+b)^2+a^2 ≤ 1/10000000000 := by
    linarith only [ab,en,sq_nonneg b]
  have er : E-(a+b)^2+b^2 ≤ 1/10000000000 := by
    linarith only [ab,en,sq_nonneg a]
  have m := S.merge T l.mass r.mass (l.small el) (r.small er)
  have hl := capMax_small u l.mass el
  have h := S.cube_cap a (l.box.1.2.2.trans hl) (l.box.2.2.2.2.trans hl) l.mass
  have energy : (a+b)^2 ≤ E := by linarith only [l.energy]
  have box := (fork_box l.mass r.mass l.aux r.aux en energy hw h l.mixed r.mixed
    l.box r.box m.i m.j m.k).1
  obtain ⟨i,j,k,d⟩ := l.ranges el
  obtain ⟨f,g,o,s⟩ := r.ranges er
  have p := fork_credit l.mass r.mass l.aux r.aux hw i j k d f g o s l.paid r.paid
  obtain ⟨t,h₁⟩ := higher_fork hw l.mixed r.mixed m.mixed l.i r.i m.fi
  have h₂ := (higher_fork hw l.mixed r.mixed m.mixed l.j r.j m.fj).2
  have h₃ := (higher_fork hw l.mixed r.mixed m.mixed l.k r.k m.fk).2
  exact ⟨add_nonneg l.mass r.mass,energy,pw,box,by linarith only [p],t,h₁,h₂,h₃⟩

theorem directional (c : Safe a E u P x S) :
    reserve a E u + diff x ≤ S.second.i + P ∧
    reserve a E u + (-1)*diff x ≤ S.second.j + P := by
  have m : reserve a E u ≤ mid x + P :=
    c.paid.trans (add_le_add (min_le_left _ _) le_rfl)
  unfold mid at m
  unfold diff
  constructor <;> linarith only [m,c.box.1.2.1,c.box.2.1.2.1]

end Safe

open DesignVariance (Design)

/-- The same index is used for a fixed-design posterior and its three
proxies. The order of the scalar arguments is mass, maximum leaf
contribution, energy budget and auxiliary quantity. -/
inductive Linked : (X : Design) → (X.space → Signal) → ℝ → ℝ → ℝ → ℝ → Plan → Prop
  | ask (t E : ℝ) (lo : 0 ≤ t) (hi : t ≤ 1) (e : (2*t^2)^2 ≤ E) :
    Linked (Design.tip (2*t^2)) (Signal.ask t lo hi) (2*t^2) (2*t^2) E 0 (.tip (2*t^2))
  | step {p : Plan} {X : Design} {S : X.space → Signal} {a w E u : ℝ}
      (t : ℝ) (lo : 0 ≤ t) (hi : t ≤ 1) (child : Linked X S a w E u p) :
    Linked (X.edge (t^2)) (fun i => (S i).step t lo hi) (t^2*a) (t^2*w) E (t*u) (.step (t^2) p)
  | fork {p q : Plan} {X Y : Design} {S : X.space → Signal} {T : Y.space → Signal}
      {a b m n E u v w : ℝ} (hw : (a+b)*w=a*u+b*v+a*b) (pw : 0 ≤ w)
      (left : Linked X S a m (E-(a+b)^2+a^2) u p)
      (right : Linked Y T b n (E-(a+b)^2+b^2) v q) :
    Linked (X.fork Y (loss a b u v)) (fun i => (S i.1).fork (T i.2))
      (a+b) (max m n) E w (.fork p q)

variable {profile : Plan} {X : Design} {S : X.space → Signal} {a w E u : ℝ}

/-- Fixed-label control and a variance witness are obtained together,
with no assumed moment bounds or exchange of a fixed assignment. -/
theorem linked_control (l : Linked X S a w E u profile) :
    0 ≤ a ∧ (E ≤ 1/10000000000 → X.Tree a w E ∧
      ∀ i, Safe a E u (X.charge i) (X.score i) (S i)) := by
  induction l with
  | ask t E lo hi e =>
    have p : 0 ≤ 2*t^2 := by linarith only [sq_nonneg t]
    exact ⟨p,fun _ => ⟨Design.Tree.tip _ _ p e,fun i => Safe.leaf_control t lo hi i e⟩⟩
  | step t lo hi _ ih =>
    refine ⟨mul_nonneg (sq_nonneg t) ih.1,fun en => ?_⟩
    obtain ⟨c,b⟩ := ih.2 en
    exact ⟨Design.Tree.edge _ (sq_nonneg t) c,fun i => Safe.step t lo hi (b i)⟩
  | @fork _ _ X Y S T a b m n E u v w hw pw _ _ il ir =>
    refine ⟨add_nonneg il.1 ir.1,fun en => ?_⟩
    have ab := mul_nonneg il.1 ir.1
    have el : E-(a+b)^2+a^2 ≤ 1/10000000000 := by
      linarith only [ab,en,sq_nonneg b]
    have er : E-(a+b)^2+b^2 ≤ 1/10000000000 := by
      linarith only [ab,en,sq_nonneg a]
    obtain ⟨tx,l⟩ := il.2 el
    obtain ⟨ty,r⟩ := ir.2 er
    exact ⟨Design.Tree.fork _ tx ty (fun i => (l i).damp el) (fun j => (r j).damp er),
      fun t => Safe.fork en hw pw (l t.1) (r t.2)⟩

theorem linked_votes (l : Linked X S a w E u profile) (en : E ≤ 1/10000000000) :
    X.Bound a w E ∧ X.Output a E 1 (fun i => (S i).first^2) ∧
    X.Output a E (-1) (fun i => (S i).other^2) := by
  obtain ⟨p,h⟩ := linked_control l
  obtain ⟨tree,c⟩ := h en
  refine ⟨X.variance tree,?_,?_⟩
  · refine X.output (u:=u) (fun i => (S i).second.i) (fun i => (S i).fourth.i)
      (fun i => (S i).first) p (fun i => (S i).avg.pos fun j => sq_nonneg _)
      (fun i => interpolation (S i).avg (fun t => ((S i).obs t).i)) (fun i => (c i).i) ?_
    intro i
    rw [one_mul]
    exact (c i).directional.1
  · refine X.output (u:=u) (fun i => (S i).second.j) (fun i => (S i).fourth.j)
      (fun i => (S i).other) p (fun i => (S i).avg.pos fun j => sq_nonneg _)
      (fun i => interpolation (S i).avg (fun t => ((S i).obs t).j)) (fun i => (c i).j) ?_
    intro i
    exact (c i).directional.2

theorem linked_tail (l : Linked X S a w E u profile) (en : E ≤ 1/10000000000) (pa : 0 < a) :
    a*X.avg.ev (fun i => Design.failure a ((S i).first^2)) ≤ 40*w ∧
    a*X.avg.ev (fun i => Design.failure a ((S i).other^2)) ≤ 40*w := by
  obtain ⟨b,f,g⟩ := linked_votes l en
  exact ⟨X.tail b pa en (by norm_num) f,X.tail b pa en (by norm_num) g⟩

/-- Largest terminal contribution, now including the mass put on that
terminal. The original maximum path product bounds it from above. -/
def atom : Plan → ℝ
  | .tip a => a
  | .step r t => r*atom t
  | .fork l r => max (atom l) (atom r)

theorem diluted (t : Plan) (h : t.good) :
    (t.shrink (1/100000)).good ∧ atom (t.shrink (1/100000)) ≤ t.best/100000 := by
  induction t with
  | tip a =>
    simp only [Plan.shrink,Plan.best,atom,Plan.good]
    exact ⟨⟨by linarith only [h.1],by linarith only [h.2]⟩,by linarith only [h.2]⟩
  | step r t ih =>
    obtain ⟨j,k⟩ := ih h.2.2
    exact ⟨⟨h.1,h.2.1,j⟩,by
      simp only [Plan.shrink,Plan.best,atom]
      linarith only [mul_le_mul_of_nonneg_left k h.1]⟩
  | fork l r il ir =>
    obtain ⟨i,j⟩ := il h.1
    obtain ⟨k,m⟩ := ir h.2
    simp only [Plan.shrink,Plan.best,atom,Plan.good]
    exact ⟨⟨i,k⟩,max_le (by linarith only [j,le_max_left l.best r.best])
      (by linarith only [m,le_max_right l.best r.best])⟩

/-- Realization fixes the entire input plan, including leaf masses,
edge strengths, and the locations of the forks. -/
theorem realize (t : Plan) (h : t.good) (cap : t.cost 2 ≤ E) :
    ∃ (D : Design) (F : D.space → Signal) (v : ℝ), 0 ≤ v ∧
      Linked D F t.mass (atom t) E v t := by
  induction t generalizing E with
  | tip a =>
    obtain ⟨q,l,r,e⟩ := real_roots (a/2) (by linarith only [h.1]) (by linarith only [h.2])
    have z : a = 2*q^2 := by linarith only [e]
    rw [z] at cap ⊢
    exact ⟨_,_,0,le_rfl,.ask q E l r cap⟩
  | step s t ih =>
    obtain ⟨X,F,u,p,c⟩ := ih h.2.2 cap
    obtain ⟨q,l,r,e⟩ := real_roots s h.1 h.2.1
    rw [← e]
    exact ⟨_,_,q*u,mul_nonneg l p,.step q l r c⟩
  | fork l r il ir =>
    rw [Plan.fork_budget] at cap
    obtain ⟨X,F,u,p,c⟩ := il h.1 cap.1
    obtain ⟨Y,G,v,q,d⟩ := ir h.2 cap.2
    have a := (Plan.nonneg l h.1).1
    have b := (Plan.nonneg r h.2).1
    obtain ⟨w,hw,pw⟩ : ∃ w, (l.mass+r.mass)*w=l.mass*u+r.mass*v+l.mass*r.mass ∧ 0 ≤ w := by
      rcases (add_nonneg a b).eq_or_lt with z|z
      · have i : l.mass=0 := by linarith
        have j : r.mass=0 := by linarith
        exact ⟨0,by simp [i,j],le_rfl⟩
      exact ⟨(l.mass*u+r.mass*v+l.mass*r.mass)/(l.mass+r.mass),mul_div_cancel₀ _ z.ne',
        div_nonneg (add_nonneg (add_nonneg (mul_nonneg a p) (mul_nonneg b q))
          (mul_nonneg a b)) z.le⟩
    exact ⟨_,_,w,pw,.fork hw pw c d⟩

/-- A direct finite statement on the original undiluted profile. Each
probability averages over fair independent choices of the question.
At a given choice the receiver uses its conditional posterior. -/
theorem profile_tail (t : Plan) (h : t.good) (cap : t.cost 2 ≤ 1) (p : 0 < t.mass) :
    ∃ (D : Design) (F : D.space → Signal) (v : ℝ),
      Linked D F (t.mass/100000) (atom (t.shrink (1/100000))) (1/10000000000)
        v (t.shrink (1/100000)) ∧
      t.mass*D.avg.ev (fun i => if H*(F i).first^2 < t.mass then 1 else 0) ≤ 40*t.best ∧
      t.mass*D.avg.ev (fun i => if H*(F i).other^2 < t.mass then 1 else 0) ≤ 40*t.best := by
  obtain ⟨g,ma⟩ := diluted t h
  have e : (t.shrink (1/100000)).cost 2 ≤ 1/10000000000 := by
    rw [Plan.shrink_cost _ _ (by norm_num)]
    linarith only [cap]
  obtain ⟨D,F,v,_,z⟩ := realize _ g e
  rw [Plan.shrink_mass,show 1/100000*t.mass=t.mass/100000 by ring] at z
  obtain ⟨x,y⟩ := linked_tail z le_rfl (by linarith only [p])
  simp only [Design.failure,show 100000*(t.mass/100000)=t.mass by ring] at x y
  exact ⟨D,F,v,z,by linarith only [x,ma],by linarith only [y,ma]⟩

def Signal.vote (S : Signal) : BinaryVote where
  t := S.other
  lo := S.avg.pos fun _ => abs_nonneg _
  hi := by
    have h := S.avg.mono (g:=fun _ => 1) (fun i => (row_bound (S.valid i)).2.2.1)
    rw [S.avg.const] at h
    exact h

/-- Independent label sets for the side votes. Their masses already
include any constant discount up to the branch departure. -/
inductive Forest : (D : Design) → (D.space → List BinaryVote) → ℝ → ℝ → ℝ → Prop
  | single {D : Design} {F : D.space → Signal} {p : Plan} {a w E u : ℝ}
      (x : Linked D F a w E u p) : Forest D (fun i => [(F i).vote]) a w E
  | pair {D J : Design} {F : D.space → List BinaryVote} {G : J.space → List BinaryVote}
      {a b w z E : ℝ} (x : Forest D F a w E) (y : Forest J G b z E) :
      Forest (D.sides J) (fun i => F i.1 ++ G i.2) (a+b) (max w z) E

theorem squared_append (x y : List BinaryVote) :
    squaredVotes (x++y) = squaredVotes x + squaredVotes y := by
  unfold squaredVotes
  induction x with
  | nil => simp [weight]
  | cons a t ih => simp only [List.cons_append,weight,ih,add_assoc]

theorem forest_votes {F : X.space → List BinaryVote} (h : Forest X F a w E)
    (en : E ≤ 1/10000000000) :
    X.Bound a w E ∧ X.Output a E (-1) (fun i => squaredVotes (F i)) := by
  induction h with
  | @single D G p a w E u l =>
    obtain ⟨b,_,g⟩ := linked_votes l en
    exact ⟨b,by simpa only [squaredVotes,weight,add_zero,Signal.vote] using g⟩
  | @pair D J F G a b m n E _ _ il ir =>
    obtain ⟨x,q⟩ := il en
    obtain ⟨y,r⟩ := ir en
    exact ⟨D.bound_sides J x y x.energy,by
      simp only [squared_append]
      exact D.output_sides J q r⟩

def side_score (xs : List BinaryVote) (q : ℝ) (lo : 0 ≤ q) (hi : q ≤ 1) :=
  let y := ((binaryStar xs).dilute q lo hi).binaryLaw
  y.avg.ev (fun t => |(y.obs t).k|)

theorem weak_star (xs : List BinaryVote) {s : ℝ} (pos : 0 < s) (cap : s ≤ 1) :
    ∃ v : ℝ, (∃ (q : ℝ) (lo : 0 ≤ q) (hi : q ≤ 1), side_score xs q lo hi = v) ∧
      (s ≤ H*squaredVotes xs → s ≤ 16000*H*v^2) := by
  by_cases t : s ≤ H*squaredVotes xs
  · have hp : 0 < H := by unfold H; norm_num
    have p := div_pos pos hp
    have u : s/H ≤ squaredVotes xs := (div_le_iff₀ hp).mpr (by linarith only [t])
    have w := lt_of_lt_of_le p u
    obtain ⟨q,lo,hi,e⟩ := real_roots _ (div_nonneg p.le w.le) ((div_le_one w).mpr u)
    have mass : q^2*squaredVotes xs = s/H := by rw [e,div_mul_cancel₀ _ w.ne']
    have small : s/H ≤ 1/2 := by unfold H; linarith only [cap]
    have h : s/H ≤ 16000*(side_score xs q lo hi)^2 :=
      (binary_star xs q lo hi _ mass small).2.2
    exact ⟨_,⟨q,lo,hi,rfl⟩,fun _ => by linarith only [(div_le_iff₀ hp).mp h]⟩
  · exact ⟨_,⟨0,le_rfl,zero_le_one,rfl⟩,fun e => (t e).elim⟩

/-- Conditional tail from generated fixed-label posterior laws and
independent common-sign simulations. The final test premise is the
operational path identity and optimality of the decoder. -/
theorem retained_tail {Y : Design} {F : Y.space → List BinaryVote}
    {C r m s L b z c : ℝ} (hc : 16000*H^2*c^2 = 1)
    (pos : 0 < C) (pm : C/16 ≤ m) (ps : C/16 ≤ s) (cap : s ≤ 1)
    (ma : m = 100000*L^2*a) (sb : s = 100000*b)
    (wm : 100000*L^2*w ≤ r) (zs : 100000*z ≤ r)
    (l : Linked X S a w (1/10000000000) u profile)
    (f : Forest Y F b z (1/10000000000))
    (B : X.space × Y.space → ℝ)
    (test : ∀ i j q lo hi, |L*(S i).first*side_score (F j) q lo hi| ≤ 2*B (i,j)) :
    C*(X.avg.prod Y.avg).ev (fun t => DesignVariance.miss c C (B t)) ≤ 1280*r := by
  obtain ⟨hx,ox,_⟩ := linked_votes l le_rfl
  obtain ⟨hy,oy⟩ := forest_votes f le_rfl
  have e := fun j => weak_star (F j) (show 0 < s by linarith only [pos,ps]) cap
  let v := fun j => Classical.choose (e j)
  have h := fun j => Classical.choose_spec (e j)
  refine DesignVariance.conditional_tail X Y hc pos pm ps ma sb wm zs hx hy
    (fun i => (S i).first) (fun j => squaredVotes (F j)) v B ox oy (fun j => (h j).2) ?_
  intro i j
  obtain ⟨q,lo,hi,eq⟩ := (h j).1
  change side_score (F j) q lo hi = v j at eq
  rw [← eq]
  exact test i j q lo hi

end Coins.Fixed
