import Mathlib.Analysis.Matrix.Normed
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Sufficient conditions for invertibility of a block tridiagonal matrix

Source: https://mathoverflow.net/questions/389328

Feingold-Varga strict block diagonal dominance condition for invertibility of a
block-tridiagonal real matrix `M` with invertible square diagonal blocks `B i` of
varying sizes `m i × m i`, subdiagonal blocks `A`, and superdiagonal blocks `C`.
-/

namespace OMA.S_mo_389328

open scoped Matrix.Norms.Operator

/-- A block-tridiagonal real matrix indexed by `Σ i : Fin n, Fin (m i)` with
diagonal blocks `B i`, subdiagonal blocks `A i j` (when `i.val = j.val + 1`),
and superdiagonal blocks `C i j` (when `j.val = i.val + 1`). -/
def blockTridiag {n : ℕ} (m : Fin n → ℕ)
    (B : ∀ i, Matrix (Fin (m i)) (Fin (m i)) ℝ)
    (A C : ∀ i j, Matrix (Fin (m i)) (Fin (m j)) ℝ) :
    Matrix (Σ i, Fin (m i)) (Σ i, Fin (m i)) ℝ :=
  fun ⟨i, r⟩ ⟨j, c⟩ =>
    if h : i = j then B i r (h ▸ c)
    else if i.val = j.val + 1 then A i j r c
    else if j.val = i.val + 1 then C i j r c
    else 0

/-- If every diagonal block `B i` is invertible and for every block row `i` the sum
of operator norms `‖(B i)⁻¹ * A i j‖ + ‖(B i)⁻¹ * C i k‖` over adjacent blocks is
strictly less than `1`, then `blockTridiag m B A C` is invertible. -/
theorem main :
    ∀ (n : ℕ) (m : Fin n → ℕ)
      (B : ∀ i, Matrix (Fin (m i)) (Fin (m i)) ℝ)
      (A C : ∀ i j, Matrix (Fin (m i)) (Fin (m j)) ℝ),
      (∀ i, IsUnit (B i).det) →
      (∀ i,
        (∑ j : Fin n, if i.val = j.val + 1 then ‖(B i)⁻¹ * A i j‖ else 0) +
        (∑ k : Fin n, if k.val = i.val + 1 then ‖(B i)⁻¹ * C i k‖ else 0) < 1) →
      IsUnit (blockTridiag m B A C).det := by
  sorry

end OMA.S_mo_389328
