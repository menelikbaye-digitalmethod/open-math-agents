import OMAStatements.S_mo_295932
import Mathlib

/-!
Disproof of MathOverflow 295932 as stated: `t` need not be symmetric.

Take `A = M₂(ℚ)` with the standard separability idempotent `e₁₁ ⊗ e₁₁ + e₂₁ ⊗ e₁₂`, that is
`u = (e₁₁, e₂₁)` and `v = (e₁₁, e₁₂)`. Then `∑ u i * x * v i = x₁₁ • 1`. For `x = e₁₂` and
`y = e₂₁` we get `t (x * y) = T_C 1 = finrank ℚ C ≠ 0`, while `t (y * x) = T_C 0 = 0`.
-/

open OMA.S_mo_295932
open scoped TensorProduct

namespace OMA.P295932

/-- The algebra `M₂(ℚ)`. -/
abbrev A : Type := Matrix (Fin 2) (Fin 2) ℚ

/-- The matrix unit `e_{ij}` (0-indexed). -/
noncomputable abbrev E (i j : Fin 2) : A := Matrix.single i j 1

noncomputable def u : Fin 2 → A := ![E 0 0, E 1 0]
noncomputable def v : Fin 2 → A := ![E 0 0, E 0 1]

lemma mul_E00 (a : A) : a * E 0 0 = a 0 0 • E 0 0 + a 1 0 • E 1 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Matrix.single]

lemma mul_E10 (a : A) : a * E 1 0 = a 0 1 • E 0 0 + a 1 1 • E 1 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Matrix.single]

lemma E00_mul (a : A) : E 0 0 * a = a 0 0 • E 0 0 + a 0 1 • E 0 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Matrix.single]

lemma E01_mul (a : A) : E 0 1 * a = a 1 0 • E 0 0 + a 1 1 • E 0 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Matrix.single]

lemma hsep (a : A) : ∑ i, (a * u i) ⊗ₜ[ℚ] v i = ∑ i, u i ⊗ₜ[ℚ] (v i * a) := by
  simp only [Fin.sum_univ_two, u, v, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, mul_E00, mul_E10, E00_mul, E01_mul,
    TensorProduct.add_tmul, TensorProduct.tmul_add, ← TensorProduct.smul_tmul',
    TensorProduct.tmul_smul]
  abel

lemma hone : ∑ i, u i * v i = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Fin.sum_univ_two, u, v, Matrix.mul_apply, Matrix.single]

lemma avg_xy : ∑ i, u i * (E 0 1 * E 1 0) * v i = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Fin.sum_univ_two, u, v, Matrix.mul_apply, Matrix.single]

lemma avg_yx : ∑ i, u i * (E 1 0 * E 0 1) * v i = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Fin.sum_univ_two, u, v, Matrix.mul_apply, Matrix.single]

theorem disproof : ¬ (type_of% @OMA.S_mo_295932.main) := by
  intro h
  have hsym := (h ℚ A 2 u v hsep hone).1 (E 0 1) (E 1 0)
  have h1 : t ℚ A 2 u v (E 0 1 * E 1 0) =
      Algebra.trace ℚ (Subalgebra.center ℚ A) 1 := by
    unfold t
    rw [dif_pos (by rw [avg_xy]; exact Subalgebra.one_mem _)]
    congr 1
    exact Subtype.ext avg_xy
  have h0 : t ℚ A 2 u v (E 1 0 * E 0 1) = 0 := by
    unfold t
    rw [dif_pos (by rw [avg_yx]; exact Subalgebra.zero_mem _)]
    have : (⟨∑ i, u i * (E 1 0 * E 0 1) * v i, by rw [avg_yx]; exact Subalgebra.zero_mem _⟩ :
        Subalgebra.center ℚ A) = 0 := Subtype.ext avg_yx
    rw [this, map_zero]
  rw [h1, h0, ← map_one (algebraMap ℚ (Subalgebra.center ℚ A)), Algebra.trace_algebraMap,
    nsmul_eq_mul, mul_one, Nat.cast_eq_zero] at hsym
  exact (Module.finrank_pos (R := ℚ) (M := Subalgebra.center ℚ A)).ne' hsym

end OMA.P295932

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_295932.main) := OMA.P295932.disproof
