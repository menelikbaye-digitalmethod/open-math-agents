import Mathlib

open Filter MeasureTheory Set
open scoped ENat ENNReal Topology

namespace OMA.S_mo_332665

def disk : Set (ℝ × ℝ) := {p | p.1 ^ 2 + p.2 ^ 2 ≤ 1}

def matrixField (p : ℝ × ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![p.1, -p.2; p.2, p.1]

-- Source https://mathoverflow.net/questions/332665 (Asaf Shachar).
-- The integral here is the square of the L² norm with the Frobenius norm on matrices.
theorem main :
    ∃ F : ℕ → (ℝ × ℝ) → Matrix (Fin 2) (Fin 2) ℝ,
      (∀ n i j, ContDiffOn ℝ (↑(⊤ : ℕ∞)) (fun p => F n p i j) disk) ∧
      (∀ n p, p ∈ disk → 0 < (F n p).det) ∧
      Tendsto
        (fun n => ∫⁻ p in disk, ENNReal.ofReal
          (∑ i : Fin 2, ∑ j : Fin 2, (F n p i j - matrixField p i j) ^ 2))
        atTop (𝓝 0) := by sorry

end OMA.S_mo_332665
