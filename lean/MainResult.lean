import Bridge
import FixedJoin
import ParityExtra
import Checks
import Single
import Cherry
import Walsh
import Five
import FiveWalsh

/-!
Main entry points. See README.md for the probability interpretations,
scope of the certificate, and the external complete-observation premise.

* Coins.reconstruction (Bridge) derives the limiting guarantee.
* Coins.balanced_test (Bridge) handles the constructive finite bound.
* Coins.Fixed.retained_tail and Coins.DesignVariance.balanced_tail control
  failure probabilities over the random positions and questions.
* Coins.Vert.certificate verifies all reduced five-terminal vertices.
* Coins.six_reversal computes both optimal six-terminal scores exactly.
-/
noncomputable section
namespace Coins

theorem reduced_five (k : ℕ) (hk : k < 3) (A : Avg Five.Word)
    (B D : Five.Word → ℝ) (ts : List ℝ) (len : ts.length = 7)
    (ok : ∀ t ∈ ts, 0 ≤ t ∧ t ≤ 1) (symmetry : Five.OddBoth B)
    (split : Walsh.SplitInput k A B ts) (direct : Walsh.DirectInput k A D ts) :
    A.ev (fun w => |B w|) ≤ A.ev (fun w => |D w|) :=
  Walsh.reduced_comparison k A B D ts len ok symmetry split direct (Vert.certificate k hk)

/-- Second moment to success probability for a fixed retained set.
The scale s is a lower bound for the mean correlation. -/
theorem design_hit {Ω : Type} (A : Avg Ω) (f b : Ω → ℝ) (s : ℝ) (pos : 0 < s)
    (mean : s ≤ A.ev f)
    (second : 10000000000*A.ev (fun i => f i^2) ≤ 16000*5120000000000^2*s^2)
    (event : ∀ i, b i^2=b i) (cut : ∀ i, f i ≤ s/2 + b i*f i) :
    10000000000/(64000*5120000000000^2) ≤ A.ev b := by
  have y := good_probability A f b s (16000*5120000000000^2/10000000000)
    pos mean (by linarith only [second]) event cut
  linarith only [y]

end Coins
