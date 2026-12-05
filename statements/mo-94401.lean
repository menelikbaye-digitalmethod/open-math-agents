import Mathlib

namespace OMA.S_mo_94401

open Matrix

/-- All integer matrices in the entrywise search box determined by `A` and `B`. -/
noncomputable def candidates {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) :
    Finset (Matrix (Fin n) (Fin n) ℤ) :=
  Fintype.piFinset fun i => Fintype.piFinset fun j =>
    let r : ℤ := ⌊Real.sqrt (A i i * B⁻¹ j j)⌋
    Finset.Icc (-r) r

/-- Integral equivalence of positive definite real forms is detected by a finite search. -/
theorem main : ∀ {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ), A.PosDef → B.PosDef →
    ((∃ U : (Matrix (Fin n) (Fin n) ℤ)ˣ,
        let P := (U : Matrix (Fin n) (Fin n) ℤ).map (Int.cast : ℤ → ℝ)
        A = P * B * Pᵀ) ↔
      ∃ Q ∈ candidates A B, (Q.det = 1 ∨ Q.det = -1) ∧
        let P := Q.map (Int.cast : ℤ → ℝ)
        A = P * B * Pᵀ) := by sorry

end OMA.S_mo_94401
