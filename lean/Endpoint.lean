import Complete
noncomputable section
namespace Coins

/-! Observation rows and optimal decision rules. The following identities
include observations of zero likelihood. -/

def Row.valid (x : Row) :=
  0 ≤ atSpin x 1 1 ∧ 0 ≤ atSpin x 1 (-1) ∧
  0 ≤ atSpin x (-1) 1 ∧ 0 ≤ atSpin x (-1) (-1)

theorem row_bound {x : Row} (h : x.valid) :
    0 ≤ x.mass ∧ |x.u| ≤ x.mass ∧ |x.v| ≤ x.mass ∧ |x.w| ≤ x.mass := by
  simp only [Row.valid,atSpin] at h
  simp only [abs_le]
  repeat' first | constructor | linarith only [h]

theorem tensor_valid {x y : Row} (i : x.valid) (j : y.valid) : (tensor x y).valid := by
  unfold Row.valid
  rw [independent x y _ _ (by norm_num) (by norm_num),
      independent x y _ _ (by norm_num) (by norm_num),
      independent x y _ _ (by norm_num) (by norm_num),
      independent x y _ _ (by norm_num) (by norm_num)]
  exact ⟨mul_nonneg i.1 j.1,mul_nonneg i.2.1 j.2.1,mul_nonneg i.2.2.1 j.2.2.1,
    mul_nonneg i.2.2.2 j.2.2.2⟩

def Vec.row (x : Vec) : Row := ⟨1,x.i,x.j,x.k⟩
def Row.post (x : Row) : Vec := ⟨x.u/x.mass,x.v/x.mass,x.w/x.mass⟩

theorem normalize (m x : ℝ) (p : 0 ≤ m) (b : |x| ≤ m) :
    |x/m| ≤ 1 ∧ m*(x/m) = x := by
  rcases p.eq_or_lt with e|h
  · rw [← e] at b ⊢
    have v : x=0 := by linarith [abs_le.mp b]
    simp [v]
  · rw [abs_div,abs_of_pos h,div_le_iff₀ h]
    exact ⟨by linarith,mul_div_cancel₀ _ h.ne'⟩

theorem posterior {x y : Vec} (p : x.row.valid) (q : y.row.valid) :
    Bayes x y (tensor x.row y.row).post (tensor x.row y.row).mass := by
  obtain ⟨_,x1,x2,x3⟩ := row_bound p
  obtain ⟨_,y1,y2,y3⟩ := row_bound q
  have bx : x.ok := ⟨x1,x2,x3⟩
  have by' : y.ok := ⟨y1,y2,y3⟩
  obtain ⟨m,u,v,w⟩ := row_bound (tensor_valid p q)
  obtain ⟨a,i⟩ := normalize _ _ m u
  obtain ⟨b,j⟩ := normalize _ _ m v
  obtain ⟨c,k⟩ := normalize _ _ m w
  refine ⟨bx,by',⟨a,b,c⟩,?_,m,?_,?_,?_,?_⟩
  · simp only [tensor,Vec.row]; ring
  · have g := cs3 x.i x.j x.k y.i y.j y.k
    have h := mul_le_mul (energy_three bx) (energy_three by') (vec_bounds y).2.2.2 (by norm_num)
    change _ ≤ x.energy*y.energy at g
    simp only [tensor,Vec.row]
    nlinarith only [g,h,sq_nonneg (x.i*y.i+x.j*y.j+x.k*y.k-3)]
  all_goals
    simp only [tensor,Vec.row,Row.post,one_mul,mul_one] at i j k ⊢
    first | exact i | exact j | exact k

/-- A fixed assignment of only U or only V reveals no product sign.
The label-averaged single-terminal row also has zero product coefficient. -/
theorem complementary (u v t : ℝ) :
    (pass t (askU u)).w = 0 ∧ (pass t (askV v)).w = 0 ∧
    (tensor (askU u) (askV v)).w = u*v := by simp [tensor,pass,askU,askV]

theorem reveal_one (u v w : ℝ) :
    ((|v+w|+|v-w|)/2)^2 ≤ size u v w := by
  unfold size
  have t := sq_nonneg (|v+w|-|v-w|)
  have h : (|v+w|+|v-w|)^2 + (|v+w|-|v-w|)^2 = 2*(v+w)^2+2*(v-w)^2 := by
    rw [show (|v+w|+|v-w|)^2+(|v+w|-|v-w|)^2=2*|v+w|^2+2*|v-w|^2 by ring,
      sq_abs,sq_abs]
  linarith only [t,h,sq_nonneg u]

variable {Ω : Type} (A : Avg Ω)

theorem side_coin (X : Ω → Vec) :
    A.ev (fun t => (|(X t).j+(X t).k|+|(X t).j-(X t).k|)/2)^2 ≤
      A.ev (fun t => (X t).energy) := by
  apply le_trans (upper A _)
  exact A.mono fun _ => reveal_one _ _ _

theorem four_score (X : Ω → Vec) (v : Ω → ℝ)
    (lo : ∀ t, |(X t).k| ≤ v t)
    (hi : ∀ t, v t ≤ |(X t).i|+|(X t).j|+|(X t).k|) :
    A.ev (fun t => |(X t).k|)/2 ≤ 2*(A.ev v/4) ∧
    (A.ev v/4)^2 ≤ 3*A.ev (fun t => (X t).energy)/16 := by
  constructor
  · linarith only [A.mono lo]
  · have e : ∀ t, v t^2 ≤ 3*(X t).energy := by
      intro t
      have g := pow_le_pow_left₀ ((abs_nonneg _).trans (lo t)) (hi t) 2
      have h := cs3 |(X t).i| |(X t).j| |(X t).k| 1 1 1
      unfold size at h
      simp only [sq_abs,mul_one] at h
      unfold Vec.energy size
      linarith only [g,h]
    have f := A.mono e
    rw [A.smul] at f
    linarith only [f,upper A v]

theorem one_score (X : Ω → Vec) :
    (A.ev (fun t => |(X t).k|)/2)^2 ≤ A.ev (fun t => (X t).energy)/4 := by
  have h := upper A (fun t => |(X t).k|)
  simp only [sq_abs] at h
  linarith only [h,A.mono (fun t => (vec_bounds (X t)).2.2.1)]

theorem exact_kernel (i j s t u v w : ℝ) (a : u ≠ 0) (b : v ≠ 0) (c : w ≠ 0) :
    out (u*s/u) (v*t/v) (w*(s*t)/w) i j =
      (1-1/72)/4 + 1/72*((1+i*s)/2 * ((1+j*t)/2)) := by
  rw [mul_div_cancel_left₀ _ a,mul_div_cancel_left₀ _ b,mul_div_cancel_left₀ _ c]
  exact potts _ _ _ _

end Coins
