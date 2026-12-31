import Conclusions
noncomputable section
namespace Coins

/-! The root sends three copies through channels 1/3, 1/3 and 3/5.
Each child has two perfect descendants. Complementary siblings reveal the
child; direct siblings give two identical copies of its agreement bit. -/

/-- Order each color as (agreement, first coin). -/
abbrev SixColor := Bool × Bool
def sixEncode (u v : Bool) : SixColor := (u == v, u)
def sixDecode (p : SixColor) : Bool × Bool := (p.2, if p.1 then p.2 else !p.2)

theorem six_relabel (u v : Bool) :
    sixDecode (sixEncode u v) = (u,v) ∧
    sixEncode (sixDecode (u,v)).1 (sixDecode (u,v)).2 = (u,v) := by
  cases u <;> cases v <;> decide

def sixFactor (boost : ℕ) (r y : SixColor) : ℕ := if r = y then boost else 1
def sixMass (r a b c : SixColor) : ℕ :=
  sixFactor 3 r a * sixFactor 3 r b * sixFactor 7 r c

def sixChannel (t : ℝ) (r y : SixColor) : ℝ := (1-t)/4 + if r = y then t else 0

/-- Joint law of the root color and the three child colors, including
the prior factor. The common denominator is 4 * 6 * 6 * 10. -/
theorem six_joint (r a b c : SixColor) :
    (sixMass r a b c : ℝ)/1440 =
      1/4 * sixChannel (1/3) r a * sixChannel (1/3) r b * sixChannel (3/5) r c := by
  unfold sixMass sixFactor sixChannel
  split_ifs <;> norm_num

def sixBitSum (f : Bool → ℕ) := f false + f true
def sixColorSum (f : SixColor → ℕ) := sixBitSum fun s => sixBitSum fun u => f (s,u)
def sixTriple {α : Type} (total : (α → ℕ) → ℕ) (f : α → α → α → ℕ) : ℕ :=
  total fun a => total fun b => total fun c => f a b c

/-- The score for a decision x sums the two root colors in that class. -/
def sixSplit (x : Bool) (a b c : SixColor) : ℕ :=
  sixBitSum fun u => sixMass (x,u) a b c

/-- Direct data pool all eight choices of the hidden first coins. -/
def sixDirect (x a b c : Bool) : ℕ :=
  sixTriple sixBitSum fun i j k => sixSplit x (a,i) (b,j) (c,k)

theorem six_pooled (x a b c : Bool) :
    sixDirect x a b c = 16 * (if x = a then 2 else 1) *
      (if x = b then 2 else 1) * (if x = c then 4 else 1) := by
  cases x <;> cases a <;> cases b <;> cases c <;> decide

theorem six_strongest (a b c : Bool) :
    max (sixDirect false a b c) (sixDirect true a b c) = sixDirect c a b c := by
  cases a <;> cases b <;> cases c <;> decide

/-- Reverse the strong vote precisely when both weak colors coincide
and their agreement bit contradicts that vote. -/
abbrev sixReverse (a b c : SixColor) : Prop := a = b ∧ a.1 ≠ c.1

def sixPredict (a b c : SixColor) : Bool :=
  if sixReverse a b c then a.1 else c.1

theorem six_optimal (a b c : SixColor) :
    max (sixSplit false a b c) (sixSplit true a b c) =
      sixSplit (sixPredict a b c) a b c ∧
    sixSplit (sixPredict a b c) a b c =
      sixSplit c.1 a b c + if sixReverse a b c then 2 else 0 := by
  obtain ⟨x,i⟩ := a
  obtain ⟨y,j⟩ := b
  obtain ⟨z,k⟩ := c
  cases x <;> cases i <;> cases y <;> cases j <;> cases z <;> cases k <;> decide

def sixTotal {α : Type} (total : (α → ℕ) → ℕ) (mass : Bool → α → α → α → ℕ) :=
  sixTriple total fun a b c => mass false a b c + mass true a b c

def sixWins {α : Type} (total : (α → ℕ) → ℕ) (mass : Bool → α → α → α → ℕ) :=
  sixTriple total fun a b c => max (mass false a b c) (mass true a b c)

theorem six_counts :
    sixTotal sixBitSum sixDirect = 1440 ∧
    sixTotal sixColorSum sixSplit = 1440 ∧
    (sixTriple sixColorSum fun a b c => if sixReverse a b c then 1 else 0) = 8 ∧
    sixWins sixBitSum sixDirect = 1152 ∧
    sixWins sixColorSum sixSplit = 1152 + 8 * 2 := by
  decide

/-- Exact Bayes probabilities, with the same normalization in both experiments. -/
theorem six_reversal :
    (sixWins sixBitSum sixDirect : ℝ) / (sixTotal sixBitSum sixDirect : ℝ) = 4/5 ∧
    (sixWins sixColorSum sixSplit : ℝ) / (sixTotal sixColorSum sixSplit : ℝ) = 73/90 ∧
    (4:ℝ)/5 + 1/90 = 73/90 ∧ (4:ℝ)/5 < 73/90 := by
  obtain ⟨a,b,_,c,d⟩ := six_counts
  rw [a,b,c,d]
  norm_num

end Coins
