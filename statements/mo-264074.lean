import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open scoped BigOperators
open Matrix

namespace OMA.S_mo_264074

/-- A positive dimension-only lower bound for the best permitted smallest singular value.
The squared-norm inequality describes a lower bound on the smallest singular value
of the trailing block after swapping row `i` with row `k - 1`. -/
theorem main :
    ∀ (m n k : ℕ) (_ : n ≤ m) (hk : 0 < k) (hkn : k ≤ n),
    ∃ c : ℝ, 0 < c ∧
      ∀ (A : Matrix (Fin m) (Fin n) ℝ) (U : Matrix (Fin m) (Fin m) ℝ)
        (V : Matrix (Fin n) (Fin n) ℝ) (s : Fin n → ℝ),
        Uᵀ * U = 1 → Vᵀ * V = 1 →
        Antitone s → (∀ j, 0 ≤ s j) → (∀ j, 0 < s j ↔ j.val < k) →
        A = U * (Matrix.of fun (r : Fin m) (j : Fin n) => if r.val = j.val then s j else 0) * Vᵀ →
        LinearIndependent ℝ (fun j : Fin k => A.col (Fin.castLE hkn j)) →
        (∀ j, A.col j ∈ Submodule.span ℝ
          (Set.range fun l : Fin k => A.col (Fin.castLE hkn l))) →
        ∃ i : Fin k, ∀ x : Fin n → ℝ, (∀ j, j.val < k - 1 → x j = 0) →
          c ^ 2 * ∑ j, x j ^ 2 ≤
            ∑ r ∈ Finset.univ.filter (fun r : Fin n => k - 1 ≤ r.val),
              (∑ j, V (Equiv.swap (Fin.castLE hkn i) ⟨k - 1, by omega⟩ r) j * x j) ^ 2 := by
  sorry

end OMA.S_mo_264074
