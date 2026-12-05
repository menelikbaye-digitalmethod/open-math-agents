import Mathlib

/-! Source: https://mathoverflow.net/questions/164163 -/

namespace OMA.S_mo_164163

open Matrix
open scoped BigOperators Matrix

/-- The copy of the inverse block acting on the vector with the given block index. -/
noncomputable def solveBlock {n k : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (v : Fin n × Fin k → ℝ) : Fin n × Fin k → ℝ :=
  fun i => (Q⁻¹ *ᵥ (fun j => v (j, i.2))) i.1

/-- A repeated-block KKT factorization with a positive-definite Schur operator that can be applied using a single reusable block solver. -/
theorem main : ∀ {n k m : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin m) (Fin n × Fin k) ℝ), Q.PosDef →
    Function.Injective (Bᵀ).mulVec →
    let A := blockDiagonal (fun _ : Fin k => Q)
    let D := blockDiagonal (fun _ : Fin k => Q⁻¹)
    let S := B * D * Bᵀ
    S.PosDef ∧
      (∀ v : Fin m → ℝ, S *ᵥ v = B *ᵥ solveBlock Q (Bᵀ *ᵥ v)) ∧
      fromBlocks A Bᵀ B 0 =
        fromBlocks 1 0 (B * D) 1 * fromBlocks A 0 0 (-S) * fromBlocks 1 (D * Bᵀ) 0 1 := by sorry

end OMA.S_mo_164163
