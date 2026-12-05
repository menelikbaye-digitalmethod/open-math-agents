import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Uniform lower bounds for matrix-valued sums of translations on SU(2)

Source: Yemon Choi en a marre, https://mathoverflow.net/questions/93179 (CC BY-SA 3.0).
This is the explicit operator-norm question in the post. By Peter–Weyl, the norm in the left regular representation of the compact group is the supremum over its finite-dimensional continuous unitary representations. The positive slack below allows the supremum to be unattained.
-/

namespace OMA.S_mo_93179

abbrev SU := Matrix.specialUnitaryGroup (Fin 2) ℂ
abbrev U (k : ℕ) := Matrix.unitaryGroup (Fin k) ℂ

theorem main : ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ n : ℕ, 0 < n →
    ∃ g : Fin n → SU, ∀ k : ℕ, 0 < k → ∀ A : Fin n → U k,
    ∀ ε : ℝ, 0 < ε → ∃ d : ℕ, 0 < d ∧ ∃ π : SU →* U d, Continuous π ∧
      ∃ v : Fin k × Fin d → ℂ, (∑ j, ‖v j‖ ^ 2) = 1 ∧
        c * n - ε < Real.sqrt (∑ j : Fin k × Fin d,
          ‖∑ i : Fin n, ∑ h : Fin k × Fin d,
            (A i).val j.1 h.1 * (π (g i)).val j.2 h.2 * v h‖ ^ 2) := by
  sorry

end OMA.S_mo_93179
