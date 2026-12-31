import Ceiling
noncomputable section
namespace Coins

/-- The second proof starts only from the symmetries of the projected experiment.
The last index is the fourth moment of the product character. -/
inductive Raw : ℝ → ℝ → Message → ℝ → Prop
  | tip (t E : ℝ) (en : (t^2)^2 ≤ E) : Raw (t^2) E ⟨t^2/2,0,0,(t^2)^2/2⟩ 0
  | step {x E j : ℝ} {m : Message} (t : ℝ) (lo : 0 ≤ t) (hi : t ≤ 1)
      (child : Raw x E m j) : Raw (t^2*x) E (m.scale t) (t^4*j)
  | fork {a b E : ℝ} {Ω : Type} (A : Avg Ω) (X Y Z : Ω → Vec) (d : Ω → ℝ)
      (left : Raw a (E-(a+b)^2+a^2) (moments A X) (extra A X))
      (right : Raw b (E-(a+b)^2+b^2) (moments A Y) (extra A Y))
      (bayes : ∀ t, Bayes (X t) (Y t) (Z t) (d t))
      (prod : independentXY A X Y) (sign : signLaw A X Y)
      (sx : swapLaw A X) (sy : swapLaw A Y)
      (fx : swapFourth A X) (fy : swapFourth A Y) :
      Raw (a+b) E (joint A Z d) (extraOut A Z d)

theorem bootstrap_fork {Ω : Type} (A : Avg Ω) {X Y Z : Ω → Vec} {d : Ω → ℝ}
    {a b E u v : ℝ} (e : E ≤ 1/10000000000)
    (l : Route a (E-(a+b)^2+a^2) (moments A X))
    (r : Route b (E-(a+b)^2+b^2) (moments A Y))
    (L : Ceiling a (E-(a+b)^2+a^2) (moments A X) (extra A X) u)
    (R : Ceiling b (E-(a+b)^2+b^2) (moments A Y) (extra A Y) v)
    (bayes : ∀ t, Bayes (X t) (Y t) (Z t) (d t))
    (prod : independentXY A X Y) (sign : signLaw A X Y)
    (sx : swapLaw A X) (sy : swapLaw A Y)
    (fx : swapFourth A X) (fy : swapFourth A Y) :
    Route (a+b) E (joint A Z d) ∧
    ∃ w, Ceiling (a+b) E (joint A Z d) (extraOut A Z d) w := by
  have ha := (run l).1
  have hb := (run r).1
  have hab := mul_nonneg ha hb
  have ea : E-(a+b)^2+a^2 ≤ 1/100000000 := by linarith [sq_nonneg b]
  have eb : E-(a+b)^2+b^2 ≤ 1/100000000 := by linarith [sq_nonneg a]
  have data := factor A bayes prod sign sx sy
  have j := combine A ha hb L.basic R.basic data
  refine ⟨Route.fork l r L.basic R.basic j,?_⟩
  have highX := four_mean A fx (coordinate _ _ _ l ea).2 L.extra
  have highY := four_mean A fy (coordinate _ _ _ r eb).2 R.extra
  have i : A.ev (fun t => (X t).energy) ≤ 3*a := (energyMean A X sx).trans_le L.basic.2.2.1
  have k : A.ev (fun t => (Y t).energy) ≤ 3*b := (energyMean A Y sy).trans_le R.basic.2.2.1
  have extraXY : A.ev (fun t => (X t).energy*(Y t).energy) ≤ 9*a*b := by
    rw [prod Vec.energy Vec.energy]
    linarith only [mul_le_mul i k (A.pos (fun t => (vec_bounds (Y t)).2.2.2))
      (show 0 ≤ 3*a by linarith)]
  have last := fourth_last A ha hb bayes sign extraXY
  have err := tail_mean A ha hb prod i k highX highY
  obtain ⟨_,h'⟩ := (run l).2 ea
  have sm := tiny (show (a+b)^2 ≤ E by linarith [h'.en]) (by linarith)
  obtain ⟨di,dk⟩ := drift_bounds ha hb sm L R
  rw [← data.fst] at di
  rw [← data.last] at dk
  obtain ⟨w,hw₀,hw⟩ : ∃ w : ℝ, 0 ≤ w ∧ (a+b)*w = a*u+b*v+a*b := by
    rcases (add_nonneg ha hb).eq_or_lt with hz|hp
    · have na : a=0 := by linarith
      have nb : b=0 := by linarith
      exact ⟨0,le_rfl,by simp [na,nb]⟩
    refine ⟨(a*u+b*v+a*b)/(a+b), div_nonneg ?_ hp.le, mul_div_cancel₀ _ hp.ne'⟩
    exact add_nonneg (add_nonneg (mul_nonneg ha L.yn) (mul_nonneg hb R.yn)) hab
  have cap := capMax_fork (E:=E) ha hb L.yn R.yn hw
  have mx := capMax_small w (add_nonneg ha hb) e
  have first : (joint A Z d).p ≤ capMax (a+b) E w := by
    have p := A.mono fun t => tail_first (bayes t)
    rw [A.add] at p
    apply le_trans p
    exact le_trans (add_le_add di err) cap
  have third : (joint A Z d).q ≤ capMax (a+b) E w := by
    have p := A.mono fun t => tail_last (bayes t)
    rw [A.add] at p
    apply le_trans p
    exact le_trans (add_le_add dk err) cap
  refine ⟨w,joint_small A bayes (first.trans mx) (third.trans mx),hw₀,?_,first,third,?_⟩
  · linarith only [j.mixed,L.third,R.third,hw]
  · linarith only [last,L.extra,R.extra]

theorem bootstrap {x E j : ℝ} {m : Message} (h : Raw x E m j) :
    0 ≤ x ∧ (E ≤ 1/10000000000 → Route x E m ∧ ∃ u, Ceiling x E m j u) := by
  induction h with
  | tip t E e =>
    have a := sq_nonneg t
    refine ⟨a,fun _ => ⟨Route.tip _ _ a e,0,?_,le_rfl,?_,?_,?_,?_⟩⟩
    · simp only [Message.Small,abs_zero]
      exact ⟨by linarith,le_rfl,by linarith,by linarith⟩
    · simp
    · simp only [capMax,Q]
      linarith only [mul_le_mul_of_nonneg_left e a,mul_nonneg a (sq_nonneg (t^2))]
    · simp only [capMax,Q]
      linarith only [a,mul_le_mul_of_nonneg_left e a,mul_nonneg a (sq_nonneg (t^2))]
    · exact mul_nonneg (by norm_num) (sq_nonneg _)
  | @step x E j m t lo hi _ ih =>
    have tn := sq_nonneg t
    refine ⟨mul_nonneg tn ih.1,fun e => ?_⟩
    obtain ⟨r,u,c⟩ := ih.2 e
    have b : t^2*capMax x E u ≤ capMax (t^2*x) E (t*u) := by
      unfold capMax
      linarith only [mul_le_mul_of_nonneg_left (q_channel x u t lo hi) (mul_nonneg tn ih.1)]
    refine ⟨Route.step t lo hi r,t*u,?_,mul_nonneg lo c.yn,?_,?_,?_,?_⟩
    · obtain ⟨p,q,y,z⟩ := c.basic
      simp only [Message.Small,Message.scale,abs_mul,abs_of_nonneg (pow_nonneg lo 3)]
      refine ⟨mul_nonneg tn p,mul_nonneg tn q,?_,?_⟩
      · linarith only [mul_le_mul_of_nonneg_left y tn]
      · linarith only [mul_le_mul_of_nonneg_left z tn,
          mul_le_mul_of_nonneg_right hi (mul_nonneg tn (abs_nonneg m.h))]
    · simp only [Message.scale,abs_mul,abs_of_nonneg (pow_nonneg lo 3)]
      linarith only [mul_le_mul_of_nonneg_left c.third (pow_nonneg lo 3)]
    · exact le_trans (mul_le_mul_of_nonneg_left c.first tn) b
    · exact le_trans (mul_le_mul_of_nonneg_left c.last tn) b
    · linarith only [mul_le_mul_of_nonneg_left c.extra (pow_nonneg lo 4)]
  | @fork a b E Ω A X Y Z d _ _ bayes prod sign sx sy fx fy il ir =>
    have h := mul_nonneg il.1 ir.1
    refine ⟨add_nonneg il.1 ir.1, fun e => ?_⟩
    obtain ⟨l,u,L⟩ := il.2 (by linarith [sq_nonneg b])
    obtain ⟨r,v,R⟩ := ir.2 (by linarith [sq_nonneg a])
    exact bootstrap_fork A e l r L R bayes prod sign sx sy fx fy

theorem recover {Ω : Type} (A : Avg Ω) (X : Ω → Vec) (C : ℝ)
    (h : Raw (C/100000) (1/10000000000) (moments A X) (extra A X)) :
    C ≤ 5120000000000 * A.ev (fun t => |(X t).i|)^2 := by
  have r := ((bootstrap h).2 le_rfl).1
  obtain ⟨a,b⟩ := coordinate _ _ _ r (by norm_num)
  have v := absolute _ _ _ _ (run r).1 (A.pos (f:=fun t => |(X t).i|) (fun _ => abs_nonneg _))
    a b (interpolation A (fun t => (X t).i))
  linarith only [v]

end Coins
