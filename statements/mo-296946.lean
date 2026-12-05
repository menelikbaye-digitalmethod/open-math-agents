import Mathlib

/-!
# Strong operator closure of a commutative algebra of compact quasinilpotent operators

Can there exist an infinite-dimensional separable complex Hilbert space `H` and a sequence `(T_j)`
of compact operators on `H` such that each `T_j` is quasinilpotent (`‖T_j ^ n‖ ^ (1 / n) → 0` as
`n → ∞`), the operators pairwise commute (`T_i * T_j = T_j * T_i`), and `T_j v → v` in norm for
every `v ∈ H`?

Source: https://mathoverflow.net/questions/296946
Credit: @CydeWeys
-/

namespace OMA.S_mo_296946

/-- Existence of pairwise commuting compact quasinilpotent operators on an infinite-dimensional
separable complex Hilbert space converging strongly to the identity. -/
theorem main :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (_ : TopologicalSpace.SeparableSpace H),
      ¬ FiniteDimensional ℂ H ∧
        ∃ T : ℕ → H →L[ℂ] H,
          (∀ j, IsCompactOperator (T j)) ∧
          (∀ j, Filter.Tendsto (fun n : ℕ => ‖T j ^ n‖ ^ ((n : ℝ)⁻¹)) Filter.atTop (nhds 0)) ∧
          (∀ i j, T i * T j = T j * T i) ∧
          (∀ v : H, Filter.Tendsto (fun j : ℕ => T j v) Filter.atTop (nhds v)) := by
  sorry

end OMA.S_mo_296946
