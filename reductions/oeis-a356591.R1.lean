import OMAStatements.S_oeis_a356591
import Mathlib

/-! The even terms are the terms that are not odd, so their relative density is `1 - φ⁻¹`, and
`1 - φ⁻¹ = φ⁻²` because `φ² = φ + 1`. `H2` is the odd-density statement; `H1` is the bridge
from it to the even-density statement. -/

-- Credit: @dogaozden

namespace OMA.R_oeis_a356591_R1
open OMA.S_oeis_a356591

/-- Bridge: odd relative density `φ⁻¹` forces even relative density `φ⁻²`. -/
def H1 : Prop :=
  Filter.Tendsto
      (fun N : ℕ => ({k | k ∈ S ∧ k ≤ N ∧ Odd k}.ncard : ℝ) / {k | k ∈ S ∧ k ≤ N}.ncard)
      Filter.atTop (nhds (Real.goldenRatio⁻¹)) →
    Filter.Tendsto
      (fun N : ℕ => ({k | k ∈ S ∧ k ≤ N ∧ Even k}.ncard : ℝ) / {k | k ∈ S ∧ k ≤ N}.ncard)
      Filter.atTop (nhds (Real.goldenRatio⁻¹ ^ 2))

/-- The odd terms of A356591 have relative density `φ⁻¹`. -/
def H2 : Prop :=
  Filter.Tendsto
    (fun N : ℕ => ({k | k ∈ S ∧ k ≤ N ∧ Odd k}.ncard : ℝ) / {k | k ∈ S ∧ k ≤ N}.ncard)
    Filter.atTop (nhds (Real.goldenRatio⁻¹))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a356591.main :=
  fun h1 h2 => ⟨h2, h1 h2⟩

end OMA.R_oeis_a356591_R1
