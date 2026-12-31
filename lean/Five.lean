import Vert
noncomputable section
namespace Coins.Vert

theorem vertex (v : ℕ) (hv : v < 384) :
    index v < 23 ∧ form v = (row (index v)).1 ∧
      ∀ j < 8, (row (index v)).2.getD j 0 ≤ (pairs v).getD j 0 := by
  have p := List.all_eq_true.mp verify_rows v (List.mem_range.mpr hv)
  simp only [certifies,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,List.all_eq_true,
    List.mem_range] at p
  exact ⟨p.1.1,p.1.2,p.2⟩

theorem sign_rule (n : ℕ) (hn : n < 256) (r : ℕ) (hr : r < 23) :
    2*dot n (row r).1 ≤ (row r).2.getD (choice n) 0 := by
  have p := List.all_eq_true.mp verify_signs n (List.mem_range.mpr hn)
  exact of_decide_eq_true (List.all_eq_true.mp p r (List.mem_range.mpr hr))

theorem eight (n : ℕ) : choice n < 8 := by
  unfold choice
  exact Nat.lt_succ_of_le Nat.and_le_right

def complementary (k n i : ℕ) := dot n (form (128*k+i))
def majorityPair (k j i : ℕ) := (pairs (128*k+i)).getD j 0

theorem certificate (k : ℕ) (hk : k < 3) :
    ∀ n < 256, ∃ j < 8, ∀ i < 128, 2*complementary k n i ≤ majorityPair k j i := by
  intro n hn
  refine ⟨choice n,eight n,?_⟩
  intro i hi
  obtain ⟨hr,eq,b⟩ := vertex (128*k+i) (by omega)
  unfold complementary majorityPair
  rw [eq]
  exact le_trans (sign_rule n hn _ hr) (b _ (eight n))

/-- Exact comparison for the three reduced shapes. The two identities
link the finite Walsh sums to response densities as in the paper. -/
theorem five_compare (k : ℕ) (hk : k < 3) (A : Avg Five.Word)
    (B D : Five.Word → ℝ) (p q : ℕ → Five.Word → ℝ)
    (ts : List ℝ) (len : ts.length = 7) (ok : ∀ t ∈ ts, 0 ≤ t ∧ t ≤ 1)
    (oddSym : Five.OddBoth B)
    (split : ∀ n < 256, Five.blend ts (fun i => 2*(complementary k n i : ℝ)) =
      16*A.ev (fun w => Five.decode n w * B w))
    (direct : ∀ j < 8, Five.blend ts (fun i => (majorityPair k j i : ℝ)) =
      16*A.ev (fun w => Five.mixed (p j w) (q j w) * D w)) :
    A.ev (fun w => |B w|) ≤ A.ev (fun w => |D w|) :=
  Five.sufficient A B D p q ts len ok _ _ oddSym split direct (certificate k hk)

end Coins.Vert
