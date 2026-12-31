import Scale
noncomputable section
namespace Coins
namespace ScaleTree

/-! A single report of one coordinate, with arbitrary many reports of
the other coordinate, cannot outperform the all-product experiment.
We use unnormalized likelihoods, including on words of zero mass. -/

def count (u : Bool) : ScaleTree → ℕ
  | .leaf b => if b = u then 1 else 0
  | .step _ x => x.count u
  | .fork x y => x.count u + y.count u

/-- Sum of the path products for one color, used when that color
occurs at most once. -/
def track (u : Bool) : ScaleTree → ℝ
  | .leaf b => if b = u then 1 else 0
  | .step t x => t * x.track u
  | .fork x y => x.track u + y.track u

theorem swap_avg (T : ScaleTree) {Ω : Type} (A : Avg Ω) (f : T.words → Ω → ℝ) :
    T.avg.ev (fun i => A.ev (f i)) = A.ev (fun j => T.avg.ev (fun i => f i j)) := by
  induction T with
  | leaf b => simp only [avg,scaleBit,div_eq_inv_mul,A.smul,A.add]
  | step _ _ ih => exact ih f
  | fork x y ix iy =>
    simp only [avg,Avg.prod]
    have h (i : x.words) := iy (fun k j => f (i,k) j)
    exact (congrArg x.avg.ev (funext h)).trans (ix _)

theorem fork_swap (x y : ScaleTree) (split : Bool) (f : Row → ℝ) :
    (fork x y).avg.ev (fun b => f ((fork x y).obs split b)) =
    (fork y x).avg.ev (fun b => f ((fork y x).obs split b)) := by
  have comm (p q : Row) : tensor p q = tensor q p := by
    simp only [tensor,Row.mk.injEq]
    repeat' first | constructor | ring
  have h := x.swap_avg y.avg (fun i j => f (tensor (x.obs split i) (y.obs split j)))
  simp only [avg,obs,Avg.prod]
  rw [h]
  simp only [fun i j => comm (x.obs split i) (y.obs split j)]

theorem fork_increase (x y : ScaleTree) (split : Bool) :
    x.corr split ≤ (fork x y).corr split := by
  have a := y.normal split 1 1 (by norm_num) (by norm_num)
  have b := y.normal split 1 (-1) (by norm_num) (by norm_num)
  have c := y.normal split (-1) 1 (by norm_num) (by norm_num)
  have d := y.normal split (-1) (-1) (by norm_num) (by norm_num)
  simp only [atSpin,y.avg.add,y.avg.smul] at a b c d
  have u : y.avg.ev (fun j => (y.obs split j).u) = 0 := by linarith only [a,b,c,d]
  have v : y.avg.ev (fun j => (y.obs split j).v) = 0 := by linarith only [a,b,c,d]
  have w : y.avg.ev (fun j => (y.obs split j).w) = 0 := by linarith only [a,b,c,d]
  have e (p : Row) : y.avg.ev (fun j => (tensor p (y.obs split j)).w) = p.w := by
    simp only [tensor,y.avg.add,y.avg.smul,u,v,w,y.mass_one split]
    ring
  apply x.avg.mono
  intro i
  have k := y.avg.absBound (fun j => (tensor (x.obs split i) (y.obs split j)).w)
    (fun j => |(tensor (x.obs split i) (y.obs split j)).w|) (fun _ => le_rfl)
  rw [e] at k
  exact k

def coord (u : Bool) (p : Row) : ℝ := if u then p.u else p.v

theorem absent (T : ScaleTree) (u : Bool) (z : T.count u = 0) :
    T.track u = 0 ∧ ∀ i, coord u (T.obs true i) = 0 ∧ (T.obs true i).w = 0 := by
  induction T with
  | leaf b =>
    cases b <;> cases u <;> simp [count,track,coord,obs,askU,askV] at z ⊢
  | step t x ih =>
    obtain ⟨h,p⟩ := ih z
    refine ⟨by simp [track,h],fun i => ?_⟩
    obtain ⟨a,b⟩ := p i
    cases u <;> simp [obs,pass,coord] at a ⊢ <;> simp [a,b]
  | fork x y ix iy =>
    rw [count] at z
    obtain ⟨hx,p⟩ := ix (by omega)
    obtain ⟨hy,q⟩ := iy (by omega)
    refine ⟨by simp [track,hx,hy],fun i => ?_⟩
    obtain ⟨a,b⟩ := p i.1
    obtain ⟨c,d⟩ := q i.2
    cases u <;> simp [obs,tensor,coord] at a c ⊢ <;> simp [a,b,c,d]

/-- At a fixed value of the other coordinate, the signed bias is
multiplied by the entire sibling likelihood, including its mass. -/
def contrast (u : Bool) (s : ℝ) (p : Row) := coord u p + s*p.w

theorem contrast_fork (u : Bool) (s : ℝ) (hs : s^2=1) (p q : Row)
    (z : coord u q = 0 ∧ q.w = 0) :
    contrast u s (tensor p q) = contrast u s p *
      atSpin q (if u then 1 else s) (if u then s else 1) := by
  obtain ⟨a,b⟩ := z
  rcases either_sign hs with rfl|rfl <;> cases u <;>
    simp [coord] at a <;> simp [contrast,coord,tensor,atSpin,a,b] <;> ring

def exposure (T : ScaleTree) (u : Bool) (s : ℝ) :=
  T.avg.ev (fun i => |contrast u s (T.obs true i)|)

theorem fork_exposure (x y : ScaleTree) (u : Bool) (s : ℝ)
    (hs : s^2=1) (ok : y.legal) (z : y.count u = 0) :
    (fork x y).exposure u s = x.exposure u s := by
  have a : (if u then (1:ℝ) else s)^2 = 1 := by cases u <;> simp [hs]
  have b : (if u then s else (1:ℝ))^2 = 1 := by cases u <;> simp [hs]
  have f (p : Row) (j : y.words) := contrast_fork u s hs p _ ((y.absent u z).2 j)
  have g (j : y.words) := abs_of_nonneg (y.nonnegative ok true j _ _ a b)
  simp only [exposure,avg,obs,Avg.prod,f,abs_mul,g,y.avg.smul,y.normal true _ _ a b,mul_one]

theorem lone_path (T : ScaleTree) (u : Bool) (s : ℝ) (hs : s^2=1)
    (ok : T.legal) (k : T.count u = 1) :
    T.exposure u s = T.track u ∧ T.track u ≤ T.corr false := by
  induction T with
  | leaf b =>
    have h : b=u := by simpa [count] using k
    subst b
    cases u <;>
      norm_num [exposure,contrast,coord,track,corr,avg,scaleBit,obs,
        scaleSign,askX,askU,askV]
  | step t x ih =>
    obtain ⟨lo,_,hx⟩ := ok
    obtain ⟨a,b⟩ := ih hx k
    have h (p : Row) : contrast u s (pass t p) = t * contrast u s p := by
      cases u <;> simp [contrast,coord,pass] <;> ring
    constructor
    · simp only [track,exposure,avg,obs,h,abs_mul,abs_of_nonneg lo]
      exact (x.avg.smul t (fun i => |contrast u s (x.obs true i)|)).trans (congrArg (t * ·) a)
    · simp only [track,corr,avg,obs,pass,abs_mul,abs_of_nonneg lo]
      exact (mul_le_mul_of_nonneg_left b lo).trans_eq
        (x.avg.smul t (fun i => |(x.obs false i).w|)).symm
  | fork x y ix iy =>
    rw [count] at k
    by_cases z : y.count u = 0
    · obtain ⟨a,b⟩ := ix ok.1 (by omega)
      rw [track,(y.absent u z).1,add_zero,fork_exposure x y u s hs ok.2 z]
      exact ⟨a,b.trans (x.fork_increase y false)⟩
    · have w : x.count u = 0 := by omega
      obtain ⟨a,b⟩ := iy ok.2 (by omega)
      have m : (fork x y).exposure u s = (fork y x).exposure u s :=
        x.fork_swap y true (fun p => |contrast u s p|)
      have n : (fork x y).corr false = (fork y x).corr false :=
        x.fork_swap y false (fun p => |p.w|)
      rw [track,(x.absent u w).1,zero_add,m,n,fork_exposure y x u s hs ok.1 w]
      exact ⟨a,b.trans (y.fork_increase x false)⟩

theorem lone_bounds (T : ScaleTree) (u : Bool) (ok : T.legal) (k : T.count u = 1) :
    T.corr true ≤ T.track u ∧ T.track u ≤ T.corr false := by
  obtain ⟨a,b⟩ := T.lone_path u 1 (by norm_num) ok k
  have c := (T.lone_path u (-1) (by norm_num) ok k).1
  have e (p : Row) : 2*|p.w| ≤ |contrast u 1 p| + |contrast u (-1) p| := by
    have h : contrast u 1 p - contrast u (-1) p = 2*p.w := by unfold contrast; ring
    have d := abs_sub (contrast u 1 p) (contrast u (-1) p)
    rw [h,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)] at d
    exact d
  have g := T.avg.mono (fun i => e (T.obs true i))
  rw [T.avg.smul,T.avg.add] at g
  unfold exposure at a c
  refine ⟨?_,b⟩
  unfold corr
  linarith only [g,a,c]

/-- Covers either color, any number of leaves, and zero or perfect edges. -/
theorem at_most_one (T : ScaleTree) (u : Bool) (ok : T.legal) (k : T.count u ≤ 1) :
    T.success true ≤ T.success false := by
  rw [bayes,bayes]
  have e : T.corr true ≤ T.corr false := by
    by_cases z : T.count u = 0
    · have h (i : T.words) := ((T.absent u z).2 i).2
      simp only [corr,h,abs_zero,T.avg.const]
      exact T.avg.pos (fun _ => abs_nonneg _)
    · obtain ⟨a,b⟩ := T.lone_bounds u ok (by omega)
      exact a.trans b
  linarith only [e]

end ScaleTree
end Coins
