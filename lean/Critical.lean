import LogBound
noncomputable section
namespace Coins

/-- A score of inverse-square order from its capacity and inverse energy. -/
theorem binary_order {D C W I c d a b : ℝ}
    (lo : c*C ≤ D^2) (hi : D^2 ≤ d*C) (p : 0 ≤ C) (pow : C*W=1)
    (h : 0 ≤ I) (lower : a*W ≤ I) (upper : I ≤ b*W)
    (pc : 0 ≤ c) (pd : 0 ≤ d) :
    a*c ≤ I*D^2 ∧ I*D^2 ≤ b*d := by
  have s := mul_le_mul_of_nonneg_right lower (mul_nonneg pc p)
  have t := mul_le_mul_of_nonneg_right upper (mul_nonneg pd p)
  constructor
  · linarith only [s,mul_le_mul_of_nonneg_left lo h,congrArg (fun z => a*c*z) pow]
  · linarith only [t,mul_le_mul_of_nonneg_left hi h,congrArg (fun z => b*d*z) pow]

def diverges (u : ℕ → ℝ) := ∀ k : ℝ, ∃ n, ∀ i ≥ n, k < u i

/-- The form of the integral is immaterial after the power bounds.
Specialize to d=2 for all-direct and d=4 for parity. -/
theorem threshold (d : ℕ) (hd : 1 ≤ d) (F I : ℕ → ℝ) (a b : ℝ) (p : 0 < a)
    (bound : ∀ n, 0 ≤ F n ∧ F n ≤ 1 ∧ 0 ≤ I n ∧ a ≤ I n * F n ^ d ∧ I n * F n ^ d ≤ b) :
    ((∃ M : ℝ, ∀ i, I i ≤ M) → ∃ c : ℝ, 0 < c ∧ ∀ i, c ≤ F i) ∧
    (diverges I → ∀ ε : ℝ, 0 < ε → ∃ n, ∀ i ≥ n, F i < ε) := by
  constructor
  · rintro ⟨M,u⟩
    have pm : 0 < M+1 := by linarith only [(bound 0).2.2.1,u 0]
    refine ⟨a/(M+1),div_pos p pm,?_⟩
    intro i
    obtain ⟨l,h,v,w,_⟩ := bound i
    have le : F i ^ d ≤ F i := by
      have high := pow_le_pow_of_le_one l h hd
      simpa only [pow_one] using high
    exact (div_le_iff₀ pm).mpr (by
      linarith only [w,l,mul_le_mul_of_nonneg_left le v,mul_le_mul_of_nonneg_right (u i) l])
  · intro large ε pos
    have r := pow_pos pos d
    obtain ⟨n,hn⟩ := large (b / ε^d)
    refine ⟨n,fun i hi => ?_⟩
    by_contra! h
    have g := (div_lt_iff₀ r).mp (hn i hi)
    linarith only [g,(bound i).2.2.2.2,
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ pos.le h d) (bound i).2.2.1]

/-- The ratio diverges even when both advantages vanish. Here I and W
are the direct and parity comparison integrals, with W ≤ I. -/
theorem crossover (D J I W : ℕ → ℝ) (a b : ℝ) (pa : 0 < a)
    (bound : ∀ i, 0 ≤ D i ∧ 0 ≤ J i ∧ 0 ≤ I i ∧ W i ≤ I i ∧
      a ≤ W i * J i ^ 4 ∧ I i * D i ^ 2 ≤ b)
    (large : diverges I) : ∀ k : ℝ, 0 ≤ k → ∃ n, ∀ i ≥ n, k*D i < J i := by
  intro k pk
  obtain ⟨n,h⟩ := large (k^4*b^2/a)
  refine ⟨n,fun i hi => ?_⟩
  obtain ⟨x,y,z,w,u,v⟩ := bound i
  have pos := (div_lt_iff₀ pa).mp (h i hi)
  have inf : 0 < I i := pos_of_mul_pos_left (lt_of_le_of_lt
    (mul_nonneg (pow_nonneg pk _) (sq_nonneg _)) pos) pa.le
  have t := pow_le_pow_left₀ (mul_nonneg z (sq_nonneg _)) v 2
  by_contra! le
  have j := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ y le 4) (sq_nonneg (I i))
  have r := mul_le_mul_of_nonneg_right w (pow_nonneg y 4)
  linarith only [pos,j,mul_le_mul_of_nonneg_left t (pow_nonneg pk 4),
    mul_le_mul_of_nonneg_left (u.trans r) inf.le]

end Coins

namespace Coins.Plan

/-- Append the same channel, of squared strength s, to every terminal.
The old leaf masses are kept behind the new edges. -/
def extendAll (s : ℝ) : Plan → Plan
  | tip x => step s (tip x)
  | step r t => step r (extendAll s t)
  | fork l r => fork (extendAll s l) (extendAll s r)

theorem extend_mass (t : Plan) (s : ℝ) : (t.extendAll s).mass = s*t.mass := by
  induction t with
  | tip => rfl
  | step _ _ i => simp only [extendAll,mass,i]; ring
  | fork _ _ i j => simp only [extendAll,mass,i,j,mul_add]

theorem extend_budget (t : Plan) (s : ℝ) (lo : 0 ≤ s) (hi : s ≤ 1) (h : t.good) :
    (t.extendAll s).cost 2 ≤ 1-s^2+s^2*t.cost 2 := by
  have v : s^2 ≤ 1 := by simpa only [one_pow] using pow_le_pow_left₀ lo hi 2
  induction t with
  | tip x =>
    have u : x^2 ≤ 1 := by simpa only [one_pow] using pow_le_pow_left₀ h.1 h.2 2
    simp only [extendAll,cost]
    linarith only [mul_nonneg (sub_nonneg.mpr u) (sub_nonneg.mpr v)]
  | step _ _ i => exact i h.2.2
  | fork l r i j =>
    have p := (fork_budget 2 l r _).mp le_rfl
    rw [extendAll,fork_budget,extend_mass,extend_mass]
    constructor
    · linarith only [i h.1,mul_le_mul_of_nonneg_left p.1 (sq_nonneg s)]
    · linarith only [j h.2,mul_le_mul_of_nonneg_left p.2 (sq_nonneg s)]

theorem simulated (t : Plan) (s : ℝ) (lo : 0 ≤ s) (hi : s ≤ 1)
    (h : t.good) (e : t.cost 2 ≤ 1) :
    (t.extendAll s).good ∧ (t.extendAll s).cost 2 ≤ 1 ∧ (t.extendAll s).mass = s*t.mass := by
  refine ⟨?_,by linarith only [extend_budget t s lo hi h,
      mul_le_mul_of_nonneg_left e (sq_nonneg s)],extend_mass t s⟩
  clear e
  induction t with
  | tip => exact ⟨lo,hi,h⟩
  | step _ _ ih => exact ⟨h.1,h.2.1,ih h.2.2⟩
  | fork _ _ i j => exact ⟨i h.1,j h.2⟩

end Coins.Plan
