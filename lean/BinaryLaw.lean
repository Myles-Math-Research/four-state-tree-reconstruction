import Conclusions
noncomputable section
namespace Coins

/-! Realizing binary reports inside the four-state experiment. A report about
the product has only its third Fourier coefficient. Both the coordinate swap
and the whole sign group therefore remain valid, even for a perfect report. -/

def binaryReplies : Avg Bool where
  ev := fun f => (f true + f false)/2
  add := by intro f g; ring
  smul := by intro c f; ring
  const := by intro c; ring
  mono := by intro f g h; linarith only [h true,h false]

def binaryReply (t : ℝ) : Bool → Vec
  | true => ⟨0,0,t⟩
  | false => ⟨0,0,-t⟩

def binaryLeaf (t : ℝ) (lo : 0 ≤ t) (hi : t ≤ 1) : Law where
  space := Bool
  avg := binaryReplies
  obs := binaryReply t
  valid := by
    intro b
    cases b <;> simp [Row.valid,Vec.row,atSpin,binaryReply] <;>
      repeat' first | constructor | linarith
  signs := by
    intro a b i j f
    rcases either_sign i with rfl|rfl <;> rcases either_sign j with rfl|rfl <;>
      simp [binaryReplies,binaryReply,flip] <;> ring
  swap := by intro f; rfl

theorem binary_leaf_row (t i j : ℝ) (lo : 0 ≤ t) (hi : t ≤ 1) :
    let x := binaryLeaf t lo hi
    atSpin (x.obs true).row i j / 2 = (1+t*(i*j))/2 ∧
    atSpin (x.obs false).row i j / 2 = (1-t*(i*j))/2 := by
  simp only [binaryLeaf,binaryReply,Vec.row,atSpin]
  constructor <;> ring

theorem binary_leaf_moments (t : ℝ) (lo : 0 ≤ t) (hi : t ≤ 1) :
    (binaryLeaf t lo hi).msg.q = t^2 ∧ (binaryLeaf t lo hi).last = (t^2)^2 := by
  simp only [binaryLeaf,Law.msg,moments,Law.last,extra,binaryReplies,binaryReply]
  constructor <;> ring

def Trial.binaryLaw : Trial → Law
  | ask t lo hi => binaryLeaf t lo hi
  | step t lo hi x => x.binaryLaw.step t lo hi
  | fork x y => x.binaryLaw.fork y.binaryLaw

def Vec.onlyX (x : Vec) : Prop := x.i = 0 ∧ x.j = 0
def Law.onlyX (X : Law) : Prop := ∀ t, (X.obs t).onlyX

theorem Trial.onlyX (x : Trial) : x.binaryLaw.onlyX := by
  induction x with
  | ask t lo hi => intro i; cases i <;> exact ⟨rfl,rfl⟩
  | step _ _ _ x h =>
    intro i
    simp [binaryLaw,Law.step,Vec.attenuate,Vec.onlyX,(h i).1,(h i).2]
  | fork x y h k =>
    rintro ⟨i,j⟩
    change ((x.binaryLaw.obs i).join (y.binaryLaw.obs j)).onlyX
    simp [Vec.onlyX,Vec.join,Row.post,tensor,Vec.row,(h i).1,(h i).2,(k j).1,(k j).2]

def bit2 (x : Vec) : ℝ := x.k^2
def bitPair (x y : Vec) : ℝ := (x.k+y.k)^2/(1+x.k*y.k)

theorem binary_density {x y : Vec} (ex : x.onlyX) (ey : y.onlyX)
    (vx : x.row.valid) (vy : y.row.valid) :
    D x y * (x.join y).k^2 = bitPair x y := by
  have h : D x y * (x.join y).k = x.k+y.k := by
    rw [← join_density]
    simpa only [Vec.join,ex.1,ex.2,zero_mul,add_zero] using (posterior vx vy).w
  rw [pow_two,← mul_assoc,h]
  simp only [Vec.join,Row.post,tensor,Vec.row,ex.1,ex.2,ey.1,ey.2,zero_mul,one_mul,mul_one,
    add_zero,bitPair]
  ring

theorem binary_orbit {x y : Vec} (vx : x.row.valid) (vy : y.row.valid) :
    sym bitPair x y = fused (bit2 x) (bit2 y) := by
  have a : |x.k| ≤ 1 := (row_bound vx).2.2.2
  have b : |y.k| ≤ 1 := (row_bound vy).2.2.2
  unfold bit2
  rw [← binary_pair x.k y.k a b]
  simp only [sym,flip,bitPair,one_mul,neg_mul,neg_neg,mul_neg]
  ring

theorem bit_range {x : Vec} (h : x.row.valid) : 0 ≤ bit2 x ∧ bit2 x ≤ 1 := by
  have b : |x.k| ≤ 1 := (row_bound h).2.2.2
  refine ⟨sq_nonneg _,?_⟩
  simpa only [bit2,sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg _) b 2

theorem Law.bit_range (X : Law) : 0 ≤ X.msg.q ∧ X.msg.q ≤ 1 := by
  refine ⟨X.avg.pos (fun _ => sq_nonneg _),?_⟩
  have h := X.avg.mono (fun t => (Coins.bit_range (X.valid t)).2)
  rw [X.avg.const] at h
  exact h

theorem Law.binary_second (X Y : Law) (ex : X.onlyX) (ey : Y.onlyX) :
    X.msg.q+Y.msg.q-2*X.msg.q*Y.msg.q ≤ (X.fork Y).msg.q ∧
    (X.fork Y).msg.q ≤ X.msg.q+Y.msg.q-X.msg.q*Y.msg.q := by
  let A := X.base Y
  let f := X.left Y
  let g := X.right Y
  have p : A.ev (fun t => bit2 (f t)) = X.msg.q := X.left_moments Y bit2
  have q : A.ev (fun t => bit2 (g t)) = Y.msg.q := X.right_moments Y bit2
  have m : A.ev (fun t => bit2 (f t)*bit2 (g t)) = X.msg.q*Y.msg.q :=
    (X.coeff_product Y bit2 bit2).trans (congrArg₂ (· * ·) p q)
  have e : (X.fork Y).msg.q = A.ev (fun t => fused (bit2 (f t)) (bit2 (g t))) := by
    change A.ev (fun t => D (f t) (g t)*((f t).join (g t)).k^2) = _
    have eq : ∀ t, D (f t) (g t)*((f t).join (g t)).k^2 = bitPair (f t) (g t) :=
      fun t => binary_density (ex t.1) (ey t.2) (X.valid t.1) (Y.valid t.2)
    simp only [eq]
    exact (X.coeff_sign Y bitPair).trans (congrArg A.ev
      (funext (fun t => binary_orbit (X.valid t.1) (Y.valid t.2))))
  have h (t : X.space × Y.space) := binary_bounds (bit2 (f t)) (bit2 (g t))
    (sq_nonneg _) (sq_nonneg _) (Coins.bit_range (X.valid t.1)).2 (Coins.bit_range (Y.valid t.2)).2
  have lo := A.mono (fun t => (h t).1)
  have hi := A.mono (fun t => (h t).2)
  rw [A.sub,A.add,show (fun t => 2*bit2 (f t)*bit2 (g t)) =
    (fun t => 2*(bit2 (f t)*bit2 (g t))) by funext; ring,A.smul,p,q,m] at lo
  rw [A.sub,A.add,p,q,m] at hi
  rw [e,mul_assoc]
  exact ⟨lo,hi⟩

theorem Law.binary_fourth (X Y : Law) (ex : X.onlyX) (ey : Y.onlyX) :
    (X.fork Y).last ≤ X.last+Y.last+4000*X.msg.q*Y.msg.q := by
  let A := X.base Y
  let f := X.left Y
  let g := X.right Y
  let z := X.together Y
  let d := X.density Y
  let W₃ := fun x y : Vec => W x.rot y.rot
  have pure : ∀ x y, sym W₃ x y = x.k^4+y.k^4 := by
    intro x y
    have t := (sym_pure x.rot y.rot).2
    simp only [W₃,sym,flip,Vec.rot,one_mul,neg_mul,neg_neg] at t ⊢
    linarith only [t]
  have w : A.ev (fun t => W₃ (f t) (g t)) = X.last+Y.last := by
    have a : A.ev (fun t => (f t).k^4) = X.last := X.left_moments Y (fun x => x.k^4)
    have b : A.ev (fun t => (g t).k^4) = Y.last := X.right_moments Y (fun x => x.k^4)
    apply (X.coeff_sign Y W₃).trans
    change A.ev (fun t => sym W₃ (f t) (g t)) = _
    simp only [pure,A.add,a,b]
  have p : X.avg.ev (fun t => (X.obs t).energy) = X.msg.q := by
    simp only [Vec.energy,size,fun t => (ex t).1,fun t => (ex t).2,
      zero_pow (by decide : 2≠0),zero_add,Law.msg,moments]
  have q : Y.avg.ev (fun t => (Y.obs t).energy) = Y.msg.q := by
    simp only [Vec.energy,size,fun t => (ey t).1,fun t => (ey t).2,
      zero_pow (by decide : 2≠0),zero_add,Law.msg,moments]
  have m : A.ev (fun t => (f t).energy*(g t).energy) = X.msg.q*Y.msg.q :=
    (X.coeff_product Y Vec.energy Vec.energy).trans (congrArg₂ (· * ·)
      ((X.left_moments Y Vec.energy).trans p) ((X.right_moments Y Vec.energy).trans q))
  have h : ∀ t, d t*(z t).k^4-W₃ (f t) (g t) ≤ 4000*((f t).energy*(g t).energy) := by
    intro t
    have u := (pointwise (X.equation Y t).rot).2.2.2
    rw [(tangent_rewrite (X.equation Y t).rot).2,rot_energy,rot_energy] at u
    exact u
  have r := A.mono h
  rw [A.sub,A.smul,w,m] at r
  change A.ev (fun t => d t*(z t).k^4) ≤ _
  linarith only [r]

theorem Trial.binary_recursion (x : Trial) (E : ℝ) (e : x.plan.cost 1 ≤ E) :
    Binary x.plan.mass E x.binaryLaw.msg.q x.binaryLaw.last := by
  induction x generalizing E with
  | ask t lo hi =>
    rw [binaryLaw,(binary_leaf_moments t lo hi).1,(binary_leaf_moments t lo hi).2]
    exact Binary.tip (t^2) E (sq_nonneg t) (by simpa only [plan,Plan.cost,pow_one] using e)
  | step t lo hi x ih =>
    rw [binaryLaw,(Law.step_msg x.binaryLaw t lo hi).1,(Law.step_msg x.binaryLaw t lo hi).2]
    exact Binary.step t lo hi (ih E e)
  | fork x y hx hy =>
    rw [plan,Plan.fork_budget] at e
    simp only [pow_one] at e
    obtain ⟨l,r⟩ := x.binaryLaw.binary_second y.binaryLaw x.onlyX y.onlyX
    exact Binary.fork (hx (E-y.plan.mass) (by linarith only [e.1]))
      (hy (E-x.plan.mass) (by linarith only [e.2]))
      (x.binaryLaw.fork y.binaryLaw).bit_range.1 l r
      (x.binaryLaw.binary_fourth y.binaryLaw x.onlyX y.onlyX)

theorem Trial.binary_recovery (x : Trial) (e : x.plan.cost 1 ≤ 1/2) :
    x.plan.mass ≤ 16000*x.binaryLaw.avg.ev (fun t => |(x.binaryLaw.obs t).k|)^2 :=
  binary_rate (x.binary_recursion _ e) le_rfl
    (interpolation x.binaryLaw.avg (fun t => (x.binaryLaw.obs t).k))

/-- The common attenuation applies to the terminal answers only. -/
theorem Trial.binary_unit (x : Trial) (e : x.plan.cost 1 ≤ 1)
    (q : ℝ) (lo : 0 ≤ q) (hi : q ≤ 1) (scale : q^2=1/2) :
    let y := (x.dilute q lo hi).binaryLaw
    x.plan.mass ≤ 32000*y.avg.ev (fun t => |(y.obs t).k|)^2 := by
  have f : (x.dilute q lo hi).plan.cost 1 ≤ 1/2 := by
    rw [dilute_plan,Plan.shrink_cost _ _ (sq_nonneg q),pow_one,scale]
    linarith only [e]
  have g := (x.dilute q lo hi).binary_recovery f
  rw [dilute_plan,Plan.shrink_mass,scale] at g
  dsimp only
  linarith only [g]

/-- The graph of the normalized binary capacity recursion. On a perfect pair
the equation alone would be vacuous, so the upper endpoint is specified. -/
inductive BinaryCapacity : Trial → ℝ → Prop
  | ask (t : ℝ) (lo : 0 ≤ t) (hi : t ≤ 1) : BinaryCapacity (.ask t lo hi) 1
  | step {x : Trial} {a : ℝ} (t : ℝ) (lo : 0 ≤ t) (hi : t ≤ 1)
      (h : BinaryCapacity x a) : BinaryCapacity (.step t lo hi x) (t^2*a)
  | fork {x y : Trial} {a b c : ℝ} (hx : BinaryCapacity x a) (hy : BinaryCapacity y b)
      (top : c ≤ 1) (left : a ≤ c) (right : b ≤ c) (eq : (1-a*b)*c=a+b-2*a*b) :
      BinaryCapacity (.fork x y) c

theorem binary_capacity_upper {x : Trial} {c : ℝ} (h : BinaryCapacity x c) :
    0 ≤ c ∧ x.binaryLaw.msg.q ≤ 2*c := by
  induction h with
  | ask t lo hi =>
    refine ⟨zero_le_one,?_⟩
    linarith only [(Trial.ask t lo hi).binaryLaw.bit_range.2]
  | step t lo hi _ ih =>
    refine ⟨mul_nonneg (sq_nonneg _) ih.1,?_⟩
    rw [Trial.binaryLaw,(Law.step_msg _ t lo hi).1]
    simp only [Message.scale]
    linarith only [mul_le_mul_of_nonneg_left ih.2 (sq_nonneg t)]
  | @fork x y a b c _ _ _ left right eq hx hy =>
    exact ⟨hx.1.trans left,binary_upper _ _ _ _ _ _ hx.1 hy.1
      (x.binaryLaw.fork y.binaryLaw).bit_range.2 left right eq hx.2 hy.2
      y.binaryLaw.bit_range.2 (x.binaryLaw.binary_second y.binaryLaw x.onlyX y.onlyX).2⟩

theorem binary_score_upper {x : Trial} {c : ℝ} (h : BinaryCapacity x c) :
    x.binaryLaw.avg.ev (fun t => |(x.binaryLaw.obs t).k|)^2 ≤ 2*c := by
  have j := upper x.binaryLaw.avg (fun t => |(x.binaryLaw.obs t).k|)
  simp only [sq_abs] at j
  exact j.trans (binary_capacity_upper h).2

structure BinaryVote where
  t : ℝ
  lo : 0 ≤ t
  hi : t ≤ 1

/-- On the empty list the independent fair answer carries zero information. -/
def binaryStar : List BinaryVote → Trial
  | [] => .ask 0 le_rfl zero_le_one
  | b::bs => .fork (.ask b.t b.lo b.hi) (binaryStar bs)

def squaredVotes (xs : List BinaryVote) := weight (fun b => b.t^2) xs

theorem binary_star_plan (xs : List BinaryVote) :
    (binaryStar xs).plan.mass = squaredVotes xs ∧
    (binaryStar xs).plan.cost 1 = squaredVotes xs := by
  induction xs with
  | nil => simp [binaryStar,Trial.plan,Plan.mass,Plan.cost,squaredVotes,weight]
  | cons b bs ih =>
    simp only [binaryStar,Trial.plan,Plan.cost,Plan.mass,pow_one,ih.1,ih.2,
      sub_self,max_self,add_zero]
    exact ⟨rfl,rfl⟩

theorem binary_star_upper (xs : List BinaryVote) :
    let y := (binaryStar xs).binaryLaw
    y.avg.ev (fun t => |(y.obs t).k|)^2 ≤ squaredVotes xs := by
  have h := binary_star_plan xs
  have r := (binaryStar xs).binary_recursion _ h.2.le
  have j := upper (binaryStar xs).binaryLaw.avg (fun t => |((binaryStar xs).binaryLaw.obs t).k|)
  simp only [sq_abs] at j
  exact j.trans ((binary_control r).2.2.1.trans h.1.le)

theorem binary_star (xs : List BinaryVote) (q : ℝ) (lo : 0 ≤ q) (hi : q ≤ 1)
    (s : ℝ) (mass : q^2*squaredVotes xs=s) (small : s ≤ 1/2) :
    let y := ((binaryStar xs).dilute q lo hi).binaryLaw
    Binary s s y.msg.q y.last ∧
    y.msg.q^3 ≤ y.avg.ev (fun t => |(y.obs t).k|)^2*y.last ∧
    s ≤ 16000*y.avg.ev (fun t => |(y.obs t).k|)^2 := by
  have h := binary_star_plan xs
  have e : ((binaryStar xs).dilute q lo hi).plan.cost 1 ≤ s := by
    rw [Trial.dilute_plan,Plan.shrink_cost _ _ (sq_nonneg q),pow_one,h.2,mass]
  have g := ((binaryStar xs).dilute q lo hi).binary_recursion s e
  rw [Trial.dilute_plan,Plan.shrink_mass,h.1,mass] at g
  dsimp only
  refine ⟨g,?_⟩
  let y := ((binaryStar xs).dilute q lo hi).binaryLaw
  have i := interpolation y.avg (fun t => (y.obs t).k)
  exact ⟨i,binary_rate g small i⟩

/-- The d = 1 parallel rule gives the same rational function as the
binary sign-orbit calculation, including the perfect-input convention. -/
theorem binary_parallel (a b : ℝ) (pa : 0 ≤ a) (pb : 0 ≤ b) (ua : a ≤ 1) (ub : b ≤ 1) :
    fused a b ≤ 1 ∧ a ≤ fused a b ∧ b ≤ fused a b ∧
    (1-a*b)*fused a b = a+b-2*a*b := by
  have top := (binary_bounds a b pa pb ua ub).2
  refine ⟨by linarith only [top,mul_nonneg (sub_nonneg.mpr ua) (sub_nonneg.mpr ub)],?_⟩
  have m := mul_le_of_le_one_right pa ub
  have n := mul_le_of_le_one_left pb ua
  unfold fused
  split
  next eq => exact ⟨ua,ub,by linarith only [eq,m,n,ua,ub]⟩
  next ne =>
    have pos : 0 < 1-a*b := sub_pos.mpr (lt_of_le_of_ne (m.trans ua) ne)
    rw [le_div_iff₀ pos,le_div_iff₀ pos,mul_div_cancel₀ _ pos.ne']
    exact ⟨by linarith only [mul_nonneg pb (sq_nonneg (1-a))],
      by linarith only [mul_nonneg pa (sq_nonneg (1-b))],rfl⟩

def Trial.binaryCap : Trial → ℝ
  | ask _ _ _ => 1
  | step t _ _ x => t^2*x.binaryCap
  | fork x y => fused x.binaryCap y.binaryCap

theorem Trial.binary_capacity (x : Trial) :
    BinaryCapacity x x.binaryCap ∧ 0 ≤ x.binaryCap ∧ x.binaryCap ≤ 1 := by
  induction x with
  | ask t lo hi => exact ⟨.ask t lo hi,zero_le_one,le_rfl⟩
  | step t lo hi x ih =>
    have b : t^2 ≤ 1 := by simpa only [one_pow] using pow_le_pow_left₀ lo hi 2
    exact ⟨.step t lo hi ih.1,mul_nonneg (sq_nonneg _) ih.2.1,
      (mul_le_of_le_one_left ih.2.1 b).trans ih.2.2⟩
  | fork x y hx hy =>
    obtain ⟨top,left,right,eq⟩ := binary_parallel _ _ hx.2.1 hy.2.1 hx.2.2 hy.2.2
    exact ⟨.fork hx.1 hy.1 top left right eq,hx.2.1.trans left,top⟩

theorem BinaryCapacity.value {x : Trial} {c : ℝ} (h : BinaryCapacity x c) :
    c = x.binaryCap := by
  induction h with
  | ask => rfl
  | step t _ _ _ ih => rw [Trial.binaryCap,ih]
  | @fork x y a b c _ _ top left _ eq hx hy =>
    rw [Trial.binaryCap,← hx,← hy]
    unfold fused
    split
    next one =>
      have pa : 0 ≤ a := hx.symm ▸ x.binary_capacity.2.1
      have ub : b ≤ 1 := hy.symm ▸ y.binary_capacity.2.2
      linarith only [one,top,left,mul_le_of_le_one_right pa ub]
    next ne =>
      apply (eq_div_iff (by intro zero; exact ne (by linarith only [zero]) : 1-a*b ≠ 0)).2
      rwa [mul_comm]

theorem Trial.binary_capacity_exists (x : Trial) : ∃! c, BinaryCapacity x c :=
  ⟨x.binaryCap,x.binary_capacity.1,fun _ h => h.value⟩

theorem Trial.binary_ceiling (x : Trial) :
    x.binaryLaw.avg.ev (fun t => |(x.binaryLaw.obs t).k|)^2 ≤ 2*x.binaryCap :=
  binary_score_upper x.binary_capacity.1

end Coins
