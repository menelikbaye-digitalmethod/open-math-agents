import OMAStatements.S_oeis_a213686
import Mathlib

namespace OMA.A213686proof
open OMA.S_oeis_a213686

theorem thm : type_of% @OMA.S_oeis_a213686.main := by
  intro k t
  refine ⟨by unfold esValue; omega, by unfold firstDenominator; omega, ?_⟩
  simp only [esValue, firstDenominator, factorB, factorC]
  push_cast
  have h1 : (0 : ℚ) < 13 + 24 * k + 20 * t + 32 * k * t := by positivity
  have h2 : (0 : ℚ) < 6 * k + 8 * k * t + 4 + 6 * t := by positivity
  have h3 : (0 : ℚ) < 5 + 8 * k := by positivity
  have h4 : (0 : ℚ) < 3 * k + 4 * k * t + 2 + 3 * t := by positivity
  field_simp
  ring

end OMA.A213686proof

theorem OMA.solution : type_of% @OMA.S_oeis_a213686.main := OMA.A213686proof.thm
