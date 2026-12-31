import Problem
noncomputable section
namespace Coins

def Q (x u : ℝ) := 6*x^2-8*x*u+3*u^2

theorem q_pos (x u : ℝ) : 0 ≤ Q x u := by
  unfold Q
  nlinarith [sq_nonneg (3*u-4*x), sq_nonneg x]

theorem q_channel (x u t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    Q (t^2*x) (t*u) ≤ Q x u := by
  have fac : 0 ≤ 2*(1-t)^2*(t^2+4*t+1)*x^2 :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _))
      (by nlinarith [sq_nonneg t])) (sq_nonneg _)
  have h := mul_nonneg (sub_nonneg.mpr ht')
    (add_nonneg (sq_nonneg (3*(1+t)*u-4*(1+t+t^2)*x)) fac)
  apply sub_nonneg.mp
  apply nonneg_of_mul_nonneg_left _ (show 0 < 3*(1+t) by linarith)
  unfold Q
  linarith only [h]

theorem q_fork (a b u v w : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : (a+b)*w = a*u+b*v+a*b) :
    (a+b)*Q (a+b) w + 2*a*b*(u+v) ≤ a*Q a u + b*Q b v + 30*a*b*(a+b) := by
  have hab := mul_nonneg ha hb
  have hx := add_nonneg ha hb
  have j : (a+b)*w^2 ≤ a*u^2+b*v^2+2*a*b*(u+v)+a*b*(a+b) := by
    rcases hx.eq_or_lt with he|hp
    · have na : a=0 := by linarith
      have nb : b=0 := by linarith
      simp [na,nb]
    apply le_of_mul_le_mul_left _ hp
    have hw2 := congrArg (fun z : ℝ => z^2) hw
    linarith only [hw2, mul_nonneg hab (sq_nonneg (u-v)),
       mul_nonneg (mul_nonneg hab hb) hu, mul_nonneg (mul_nonneg hab ha) hv,
       mul_nonneg hab (sq_nonneg a), mul_nonneg hab (sq_nonneg b), sq_nonneg (a*b)]
  unfold Q
  linarith only [j,congrArg (fun z => (a+b)*z) hw, mul_nonneg hab hx]

def budget (x E u : ℝ) := x/4 + 1200000*x*(Q x u-10*E)

theorem credit (a b E u v w : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : (a+b)*w = a*u+b*v+a*b) :
    budget (a+b) E w ≤ budget a (E-(a+b)^2+a^2) u +
      budget b (E-(a+b)^2+b^2) v - 1200000*a*b*(u+v) := by
  unfold budget
  linarith only [q_fork a b u v w ha hb hu hv hw,
    mul_nonneg (mul_nonneg ha hb) (add_nonneg hu hv)]

/-- Each sign of the anisotropy is paid for by a different slack. -/
theorem slack (p q A z : ℝ) (h₁ : A ≤ p) (h₂ : 2*A ≤ p+q)
    (hz : 0 ≤ z) (hz' : z ≤ 1/2) :
    A ≤ p+z*(q-p) ∧ 2*A ≤ p+q+z*(p-q) := by
  rcases le_total p q with h|h
  · constructor
    · linarith [mul_nonneg hz (sub_nonneg.mpr h)]
    · nlinarith [mul_nonneg (show 0 ≤ 1-z by linarith) (sub_nonneg.mpr h)]
  · constructor
    · nlinarith [mul_nonneg (sub_nonneg.mpr hz') (sub_nonneg.mpr h)]
    · linarith [mul_nonneg hz (sub_nonneg.mpr h)]

structure Control (x E : ℝ) (m : Message) (u : ℝ) : Prop where
  mass : 0 ≤ x
  en : x^2 ≤ E
  yn : 0 ≤ u
  third : |m.h| ≤ 100000*x*u
  first : budget x E u ≤ m.p
  both : 2*budget x E u ≤ m.p+m.q
  fourth : m.k ≤ 100000*x^2

theorem tiny {x E : ℝ} (h : x^2 ≤ E) (hE : E ≤ 1/100000000) :
    3*x ≤ 1/2 := by nlinarith [sq_nonneg (x-1/6)]

theorem control_fork {a b E u v : ℝ} {l r m : Message}
    (e : E ≤ 1/100000000) (sl : l.Small a) (sr : r.Small b) (j : Merge a b l r m)
    (L : Control a (E-(a+b)^2+a^2) l u) (R : Control b (E-(a+b)^2+b^2) r v) :
    ∃ w, Control (a+b) E m w := by
  have ha := L.mass
  have hb := R.mass
  have hab := mul_nonneg ha hb
  have he : (a+b)^2 ≤ E := by linarith [L.en]
  obtain ⟨w,hw₀,hw⟩ : ∃ w : ℝ, 0 ≤ w ∧ (a+b)*w = a*u+b*v+a*b := by
    rcases (add_nonneg ha hb).eq_or_lt with hz|hp
    · have na : a=0 := by linarith
      have nb : b=0 := by linarith
      exact ⟨0,le_rfl,by simp [na,nb]⟩
    refine ⟨(a*u+b*v+a*b)/(a+b), div_nonneg ?_ hp.le, mul_div_cancel₀ _ hp.ne'⟩
    exact add_nonneg (add_nonneg (mul_nonneg ha L.yn) (mul_nonneg hb R.yn)) hab
  refine ⟨w,add_nonneg ha hb,he,hw₀,?_,?_,?_,?_⟩
  · linarith only [j.mixed,L.third,R.third,hw]
  all_goals
    have hp : penalty a b l r ≤ 1200000*a*b*(u+v) := by
      unfold penalty
      linarith only [mul_le_mul_of_nonneg_left L.third hb, mul_le_mul_of_nonneg_left R.third ha]
    have hs := credit a b E u v w ha hb L.yn R.yn hw
    obtain ⟨pl,ql,tl,_⟩ := sl
    obtain ⟨pr,qr,tr,_⟩ := sr
    have sm := tiny he e
  · have gl := (slack _ _ _ _ L.first L.both pr (by linarith)).1
    have gr := (slack _ _ _ _ R.first R.both pl (by linarith)).1
    linarith only [gl,gr,j.first,hp,hs]
  · have gl := (slack _ _ _ _ L.first L.both qr (by linarith)).2
    have gr := (slack _ _ _ _ R.first R.both ql (by linarith)).2
    linarith only [gl,gr,j.third,j.first,hp,hs]
  · linarith only [L.fourth,R.fourth,j.fourth]

theorem run {x E : ℝ} {m : Message} (r : Route x E m) :
    0 ≤ x ∧ (E ≤ 1/100000000 → ∃ u, Control x E m u) := by
  induction r with
  | tip x E pos en =>
    refine ⟨pos, fun _ => ⟨0,pos,en,le_rfl,?_,?_,?_,?_⟩⟩
    · simp
    · simp only [budget,Q]
      linarith only [pos,mul_le_mul_of_nonneg_left en pos, mul_nonneg pos (sq_nonneg x)]
    · simp only [budget,Q]
      linarith only [pos,mul_le_mul_of_nonneg_left en pos, mul_nonneg pos (sq_nonneg x)]
    · simp only
      nlinarith [sq_nonneg x]
  | @step x E m t lo hi _ ih =>
    have tn := sq_nonneg t
    have ts : t^2 ≤ 1 := by nlinarith
    refine ⟨mul_nonneg tn ih.1,fun e => ?_⟩
    obtain ⟨u,c⟩ := ih.2 e
    have a := mul_le_mul_of_nonneg_right ts c.mass
    have b : budget (t^2*x) E (t*u) ≤ t^2*budget x E u := by
      unfold budget
      linarith only [mul_le_mul_of_nonneg_left (q_channel x u t lo hi) (mul_nonneg tn c.mass)]
    refine ⟨t*u,mul_nonneg tn c.mass, ?_,mul_nonneg lo c.yn,?_,?_,?_,?_⟩
    · exact le_trans (pow_le_pow_left₀ (mul_nonneg tn c.mass) (by linarith : t^2*x ≤ x) 2) c.en
    · simp only [Message.scale, abs_mul, abs_of_nonneg (pow_nonneg lo 3)]
      linarith only [mul_le_mul_of_nonneg_left c.third (pow_nonneg lo 3)]
    · exact le_trans b (mul_le_mul_of_nonneg_left c.first tn)
    · simp only [Message.scale]
      linarith only [b,mul_le_mul_of_nonneg_left c.both tn]
    · simp only [Message.scale]
      linarith only [mul_le_mul_of_nonneg_left c.fourth (pow_nonneg lo 4)]
  | @fork a b E l r m _ _ sl sr join il ir =>
    have h := mul_nonneg il.1 ir.1
    refine ⟨add_nonneg il.1 ir.1, fun e => ?_⟩
    obtain ⟨u,L⟩ := il.2 (by nlinarith [sq_nonneg a,sq_nonneg b])
    obtain ⟨v,R⟩ := ir.2 (by nlinarith [sq_nonneg a,sq_nonneg b])
    exact control_fork e sl sr join L R

theorem coordinate : CoordinateClaim := by
  intro x E m r h
  obtain ⟨u,c⟩ := (run r).2 h
  refine ⟨le_trans ?_ c.first,c.fourth⟩
  unfold budget
  linarith only [mul_le_mul_of_nonneg_left h c.mass, mul_nonneg c.mass (q_pos x u),c.mass]

theorem absolute : AbsoluteClaim := by
  intro x p k v hx _ hp hk h
  rcases hx.eq_or_lt with he|hp'
  · rw [← he]
    exact mul_nonneg (by norm_num) (sq_nonneg _)
  apply le_of_mul_le_mul_left _ (pow_pos hp' 2)
  have p3 := pow_le_pow_left₀ (show 0 ≤ x/8 by linarith) hp 3
  linarith only [p3,h,mul_le_mul_of_nonneg_left hk (sq_nonneg v)]

theorem limit_answer : LimitClaim := by
  intro F D B C r A K δ ha hk hd data lim
  obtain ⟨N,hN⟩ := lim (δ/(8*A+8)) (div_pos hd (by linarith))
  refine ⟨δ^2/(A*K),div_pos (pow_pos hd 2) (mul_pos ha hk),N,?_⟩
  intro n hn
  obtain ⟨f,c,d,b⟩ := data n
  have fe := le_trans (pow_le_pow_left₀ hd.le f 2) c
  have u := (lt_div_iff₀ (show 0 < 8*A+8 by linarith)).mp (hN n hn)
  have w := pow_le_pow_left₀ (mul_nonneg (abs_nonneg (D n))
    (show 0 ≤ 8*A+8 by linarith)) u.le 2
  rw [mul_pow, sq_abs] at w
  have bound : 2*r n ≤ C n := by
    apply le_of_mul_le_mul_left _ ha
    linarith only [w,fe,mul_le_mul_of_nonneg_left d ha.le,
      mul_nonneg (sq_nonneg (D n)) (show 0 ≤ (8*A+8)^2-8*A by nlinarith [sq_nonneg A])]
  apply (div_le_iff₀ (mul_pos ha hk)).mpr
  linarith only [fe,mul_le_mul_of_nonneg_left (b bound) ha.le]

end Coins
