import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.Normed.Operator.Compact.Basic

/-!
# Quasi-compact operators on ℓ¹

Source: https://mathoverflow.net/questions/335301

The author uses quasi-compactness to mean that the essential spectral radius
is strictly smaller than the spectral radius. We express the radii using
the infimum form of Gelfand's formula in the operator and Calkin algebras.
At each positive power, the Calkin quotient norm is the infimum of the
distances to compact operators.

The criterion applies to every bounded operator on complex ℓ¹, including the
complexifications of the real nonnegative matrices in the question. It gives
both the spectral radius from the full column sums of absolute values and a
necessary and sufficient condition for the gap using the tails of those sums.
The exponent `n + 1` ranges over all positive powers. On nonnegative matrices
the absolute values give the entries themselves, including in the powers.
The final assertion gives a counterexample in the irreducible nearest-neighbor
class requested in the author's follow-up.
-/

namespace OMA.S_mo_335301

open scoped ENNReal NNReal

noncomputable abbrev Sequence := lp (fun _ : ℕ => ℂ) 1

noncomputable abbrev Operator := Sequence →L[ℂ] Sequence

noncomputable def entry (T : Operator) (i j : ℕ) : ℂ :=
  (T (lp.single 1 j 1)) i

noncomputable def columnTail (T : Operator) (N j : ℕ) : ℝ :=
  ∑' k : ℕ, ‖entry T (k + N) j‖

noncomputable def operatorSpectralRadius (T : Operator) : ℝ≥0∞ :=
  ⨅ n : ℕ, (‖T ^ (n + 1)‖₊ : ℝ≥0∞) ^ (1 / ((n + 1 : ℕ) : ℝ))

noncomputable def essentialSpectralRadius (T : Operator) : ℝ≥0∞ :=
  ⨅ n : ℕ, ⨅ K : {K : Operator // IsCompactOperator K},
    (‖T ^ (n + 1) - (K : Operator)‖₊ : ℝ≥0∞) ^ (1 / ((n + 1 : ℕ) : ℝ))

theorem main :
    (∀ T : Operator,
      operatorSpectralRadius T =
        ⨅ n : ℕ, (⨆ j : ℕ, ENNReal.ofReal (columnTail (T ^ (n + 1)) 0 j)) ^
          (1 / ((n + 1 : ℕ) : ℝ))) ∧
    (∀ T : Operator,
      essentialSpectralRadius T < operatorSpectralRadius T ↔
        ∃ n N : ℕ, (⨆ j : ℕ, ENNReal.ofReal (columnTail (T ^ (n + 1)) N j)) <
          operatorSpectralRadius T ^ (n + 1)) ∧
    (∃ T : Operator,
      (∀ i j : ℕ, 0 ≤ (entry T i j).re ∧ (entry T i j).im = 0) ∧
      (∀ i j : ℕ, 0 < (entry T i j).re ↔ i + 1 = j ∨ j + 1 = i) ∧
      (∀ i j : ℕ, ∃ n : ℕ, 0 < n ∧ 0 < (entry (T ^ n) i j).re) ∧
      essentialSpectralRadius T = 1 ∧ operatorSpectralRadius T = 1) := by sorry

end OMA.S_mo_335301
