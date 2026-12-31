import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-!
Independent targets. Scores in this file are correlations, twice binary advantages.
The route bound allows scaling by 10⁻⁴ or less. The bootstrap uses 10⁻⁵. E includes its incoming x².
The finite probability calculations feeding the scalar recursion are checked
separately. The full-observation bound is an external input.
-/
noncomputable section
namespace Coins

structure Message where
  p : ℝ
  q : ℝ
  h : ℝ
  k : ℝ

def Message.scale (t : ℝ) (m : Message) : Message :=
  ⟨t^2*m.p, t^2*m.q, t^3*m.h, t^4*m.k⟩

def Message.Small (m : Message) (x : ℝ) : Prop :=
  0 ≤ m.p ∧ 0 ≤ m.q ∧ 2*m.p + m.q ≤ 3*x ∧ |m.h| ≤ 3*x

def penalty (a b : ℝ) (l r : Message) := 12 * (b * |l.h| + a * |r.h|)

structure Merge (a b : ℝ) (l r m : Message) : Prop where
  first : l.p+r.p+l.p*r.q+l.q*r.p-2*l.p*r.p-penalty a b l r ≤ m.p
  third : l.q+r.q+2*l.p*r.p-2*l.q*r.q-penalty a b l r ≤ m.q
  mixed : |m.h| ≤ |l.h| + |r.h| + 100000*a*b
  fourth : m.k ≤ l.k + r.k + 200000*a*b

inductive Route : ℝ → ℝ → Message → Prop
  | tip (x E : ℝ) (pos : 0 ≤ x) (en : x^2 ≤ E) :
      Route x E ⟨x/2,0,0,x^2/2⟩
  | step {x E : ℝ} {m : Message} (t : ℝ) (lo : 0 ≤ t) (hi : t ≤ 1)
      (child : Route x E m) : Route (t^2*x) E (m.scale t)
  | fork {a b E : ℝ} {l r m : Message}
      (left : Route a (E - (a+b)^2 + a^2) l)
      (right : Route b (E - (a+b)^2 + b^2) r)
      (sl : l.Small a) (sr : r.Small b) (join : Merge a b l r m) :
      Route (a+b) E m

def CoordinateClaim : Prop := ∀ (x E : ℝ) (m : Message), Route x E m →
  E ≤ 1/100000000 → x/8 ≤ m.p ∧ m.k ≤ 100000*x^2

def AbsoluteClaim : Prop := ∀ (x p k v : ℝ), 0 ≤ x → 0 ≤ v → x/8 ≤ p →
  k ≤ 100000*x^2 → p^3 ≤ v^2 * k → x ≤ 51200000 * v^2

def LimitClaim : Prop := ∀ (F D B C r : ℕ → ℝ) (A K δ : ℝ),
  0 < A → 0 < K → 0 < δ →
  (∀ n, δ ≤ F n ∧ F n ^ 2 ≤ A*C n ∧ r n ≤ 4*D n ^ 2 ∧
     (2*r n ≤ C n → C n ≤ K*B n)) →
  (∀ ε : ℝ, 0 < ε → ∃ N, ∀ n ≥ N, |D n| < ε) →
  ∃ b : ℝ, 0 < b ∧ ∃ N, ∀ n ≥ N, b ≤ B n

end Coins
