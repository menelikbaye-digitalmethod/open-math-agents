import Mathlib

namespace OMA.S_mo_154534

open Matrix
open scoped NNReal Matrix

abbrev State := Fin 2
abbrev Density := State → ℝ≥0

/-- Conditional joint weight of the remaining observations along one hidden path.
Each vector gives the two conditional emission likelihoods at the observed history. -/
def weight (P : Matrix State State ℝ≥0) (i : State) :
    (fs : List Density) → (Fin fs.length → State) → ℝ≥0
  | [], _ => 1
  | f :: fs, t => P i (t 0) * f (t 0) * weight P (t 0) fs (fun j => t j.succ)

/-- Marginal likelihood from summation over all hidden state sequences. -/
noncomputable def likelihood (π : Density) (P : Matrix State State ℝ≥0)
    (first : Density) (rest : List Density) : ℝ≥0 :=
  ∑ i, π i * first i * ∑ t : Fin rest.length → State, weight P i rest t

noncomputable def matrixValue (π : Density) (P : Matrix State State ℝ≥0)
    (emissions : List Density) : ℝ≥0 :=
  dotProduct π (((emissions.map (fun f => P * diagonal f)).prod) *ᵥ (fun _ => 1))

theorem main : ∀ (π : Density) (P : Matrix State State ℝ≥0),
    (∑ i, π i) = 1 → (∀ i, (∑ j, P i j) = 1) → π ᵥ* P = π →
    ∀ (first : Density) (rest : List Density),
      likelihood π P first rest = matrixValue π P (first :: rest) ∧
      (0 < likelihood π P first rest →
        Real.log (likelihood π P first rest : ℝ) =
          Real.log (matrixValue π P (first :: rest) : ℝ)) := by
  sorry

end OMA.S_mo_154534
