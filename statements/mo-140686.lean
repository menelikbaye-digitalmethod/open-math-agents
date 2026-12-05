import Mathlib

/-!
# The Poisson multinomial distribution

Source: https://mathoverflow.net/questions/140686
Credit: @marcusbuffett
Naming and context: Daskalakis, Kamath and Tzamos, arXiv:1504.08363.
-/

open MeasureTheory ProbabilityTheory

namespace OMA.S_mo_140686

/-- The count vector for independent categorical draws has the Poisson multinomial
distribution. Its point mass sums the products of the individual category probabilities
over precisely the assignments with the specified counts. -/
theorem main :
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (n k : ℕ) (X : Fin n → Ω → Fin k)
    (hX : ∀ i, Measurable (X i)) (hInd : iIndepFun X P) (c : Fin k → ℕ),
    P {ω | ∀ j, (Finset.univ.filter fun i => X i ω = j).card = c j} =
      ∑ a ∈ Finset.univ.filter
        (fun a : Fin n → Fin k => ∀ j, (Finset.univ.filter fun i => a i = j).card = c j),
        ∏ i, P {ω | X i ω = a i} := by
  sorry

end OMA.S_mo_140686
