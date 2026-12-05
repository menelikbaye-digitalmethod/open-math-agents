import Mathlib

/-!
# Stephan's identity between minimax trees and odd ordered partitions
Sources: https://oeis.org/A080795 and https://oeis.org/A006154
Credit: @rgoldman73-dev (Codex).

The sequences are specified by their published exponential generating
functions: the exponential quotient for A080795 (Foata and Han, 2001,
Section 3), and 1/(1-sinh(x)) for A006154. Coefficients are multiplied
by n! to recover sequence terms. These definitions are independent of
the conjectured even-index identity. They use real coefficients to retain
the source's square root of two exactly; no rounding is involved.

This formulation uses the known generating functions. It does not define
or count labeled trees or ordered set partitions within Lean.
The source's full range n>0 is retained.
-/

namespace OMA.S_oeis_a080795

noncomputable def sqrtTwo : ℝ := Real.sqrt 2

noncomputable def exponential : PowerSeries ℝ := PowerSeries.exp ℝ

noncomputable def minimaxEGF : PowerSeries ℝ :=
  PowerSeries.C (sqrtTwo / 2) *
    (1 + PowerSeries.C (3 - 2 * sqrtTwo) * PowerSeries.rescale (2 * sqrtTwo) exponential) *
    (1 - PowerSeries.C (3 - 2 * sqrtTwo) * PowerSeries.rescale (2 * sqrtTwo) exponential)⁻¹

noncomputable def oddPartitionEGF : PowerSeries ℝ :=
  (1 - PowerSeries.C (1 / 2 : ℝ) *
    (exponential - PowerSeries.rescale (-1) exponential))⁻¹

noncomputable def minimaxCount (n : ℕ) : ℝ :=
  n.factorial * PowerSeries.coeff n minimaxEGF

noncomputable def oddPartitionCount (n : ℕ) : ℝ :=
  n.factorial * PowerSeries.coeff n oddPartitionEGF

theorem main : ∀ n : ℕ, 0 < n →
    minimaxCount (2 * n) = 2 ^ n * oddPartitionCount (2 * n) := by
  sorry

end OMA.S_oeis_a080795
