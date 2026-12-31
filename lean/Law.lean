import Endpoint
noncomputable section
namespace Coins

/-! Explicit posterior experiment. Every leaf has four equally likely
observations (two labels times two answers). No assumption on the mass
of incompatible output pairs is needed. -/

def Vec.exchange (x : Vec) : Vec := ⟨x.j,x.i,x.k⟩
def Vec.attenuate (t : ℝ) (x : Vec) : Vec := ⟨t*x.i,t*x.j,t*x.k⟩
def Vec.join (x y : Vec) : Vec := (tensor x.row y.row).post

theorem valid_step {x : Vec} (h : x.row.valid) (t : ℝ) (lo : 0 ≤ t) (hi : t ≤ 1) :
    (x.attenuate t).row.valid := by
  have m : ∀ i j, 0 ≤ atSpin x.row i j → 0 ≤ atSpin (x.attenuate t).row i j := by
    intro i j p
    have e : atSpin (x.attenuate t).row i j = 1-t+t*atSpin x.row i j := by
      unfold Vec.row atSpin Vec.attenuate; ring
    rw [e]
    exact add_nonneg (sub_nonneg.mpr hi) (mul_nonneg lo p)
  exact ⟨m _ _ h.1,m _ _ h.2.1,m _ _ h.2.2.1,m _ _ h.2.2.2⟩

theorem valid_post {x : Row} (h : x.valid) : x.post.row.valid := by
  have d := (row_bound h).1
  rcases d.eq_or_lt with he|hp
  · simp [Row.valid,atSpin,Row.post,Vec.row,← he]
  have u : ∀ i j, 0 ≤ atSpin x i j → 0 ≤ atSpin x.post.row i j := by
    intro i j q
    have e : atSpin x.post.row i j = atSpin x i j / x.mass := by
      unfold atSpin Vec.row Row.post
      field_simp
    rw [e]
    exact div_nonneg q hp.le
  exact ⟨u _ _ h.1,u _ _ h.2.1,u _ _ h.2.2.1,u _ _ h.2.2.2⟩

theorem join_density (x y : Vec) : (tensor x.row y.row).mass = D x y := by
  unfold tensor Vec.row D; ring

theorem join_flip (x y : Vec) (a b : ℝ) (i : a^2=1) (j : b^2=1) :
    D (flip x a b) (flip y a b) = D x y ∧
    (flip x a b).join (flip y a b) = flip (x.join y) a b := by
  have den : D (flip x a b) (flip y a b) = D x y := by
    unfold D flip
    ring_nf
    rw [i,j]
    ring
  refine ⟨den,?_⟩
  simp only [Vec.join,Row.post,join_density,den]
  simp only [flip,Vec.mk.injEq,tensor,Vec.row,← mul_div_assoc,one_mul,mul_one]
  refine ⟨?_,?_,?_⟩
  · congr 1
    ring_nf
    rw [j]
    ring
  · congr 1
    ring_nf
    rw [i]
    ring
  · congr 1
    ring

theorem join_exchange (x y : Vec) : D x.exchange y.exchange = D x y ∧
    x.exchange.join y.exchange = (x.join y).exchange := by
  have d : D x.exchange y.exchange = D x y := by
    unfold Vec.exchange D; ring
  refine ⟨d,?_⟩
  simp only [Vec.join,Row.post,join_density,d]
  simp only [Vec.exchange,tensor,Vec.row,Vec.mk.injEq]
  repeat' first | constructor | ring

structure Law where
  space : Type
  avg : Avg space
  obs : space → Vec
  valid : ∀ i, (obs i).row.valid
  signs : ∀ a b : ℝ, a^2=1 → b^2=1 → ∀ f : Vec → ℝ,
    avg.ev (fun i => f (flip (obs i) a b)) = avg.ev (fun i => f (obs i))
  swap : ∀ f : Vec → ℝ,
    avg.ev (fun i => f (obs i).exchange) = avg.ev (fun i => f (obs i))

def Law.msg (x : Law) := moments x.avg x.obs
def Law.last (x : Law) := extra x.avg x.obs

theorem Law.center (x : Law) (y : Vec) :
    x.avg.ev (fun i => D y (x.obs i)) = 1 := by
  have e (a b : ℝ) (u : a^2=1) (v : b^2=1) := x.signs a b u v (D y)
  have f : ∀ z, D y z+D y (flip z 1 (-1))+D y (flip z (-1) 1)+D y (flip z (-1) (-1))=4 := by
    intro z; unfold D flip; ring
  have h := congrArg x.avg.ev (funext (fun i => f (x.obs i)))
  rw [x.avg.add,x.avg.add,x.avg.add,x.avg.const,e _ _ (by norm_num) (by norm_num),
    e _ _ (by norm_num) (by norm_num),e _ _ (by norm_num) (by norm_num)] at h
  linarith

def Law.step (x : Law) (t : ℝ) (lo : 0 ≤ t) (hi : t ≤ 1) : Law where
  space := x.space
  avg := x.avg
  obs := fun i => (x.obs i).attenuate t
  valid := fun i => valid_step (x.valid i) t lo hi
  signs := by
    intro a b ha hb f
    have r : ∀ y : Vec, flip (y.attenuate t) a b = (flip y a b).attenuate t := by
      intro y; simp only [Vec.attenuate,flip,Vec.mk.injEq]; repeat' first | constructor | ring
    simp only [r]
    exact x.signs a b ha hb (fun y => f (y.attenuate t))
  swap := by
    intro f
    exact x.swap (fun y => f (y.attenuate t))

theorem Law.step_msg (x : Law) (t : ℝ) (lo : 0 ≤ t) (hi : t ≤ 1) :
    (x.step t lo hi).msg = x.msg.scale t ∧ (x.step t lo hi).last = t^4*x.last := by
  simp only [Law.step,Law.msg,Law.last,extra,moments,Message.scale,Vec.attenuate,
    Vec.cube,mul_pow,x.avg.smul,Message.mk.injEq]
  have h : ∀ i, (t*(x.obs i).i)*(t*(x.obs i).j)*(t*(x.obs i).k) =
      t^3*((x.obs i).i*(x.obs i).j*(x.obs i).k) := by intro i; ring
  simp only [h,x.avg.smul,and_true]

end Coins
