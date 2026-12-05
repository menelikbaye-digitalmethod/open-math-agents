import Mathlib

namespace OMA.S_mo_335458

open Matrix

/-!
MathOverflow 335458, "Is the character of the adjoint representation of `SU(n)` non-vanishing
on regular elements of the maximal torus?" (https://mathoverflow.net/questions/335458).

The asker asks (second question): "Can such a character [the character of the adjoint
representation of `SU(n)`] vanish at some regular point of a maximal torus `T`?"

We take the maximal torus of diagonal matrices in `SU(n)`; a point of it is regular when its
diagonal entries (eigenvalues) are pairwise distinct. The adjoint representation is
`Ad g : X ↦ g X g⋆` on the real Lie algebra `su(n) = {X | Xᴴ = -X, tr X = 0}`, and its
character is the (real) trace of `Ad g`. The answer (found by the asker for `SU(2)`) is yes.
The first question (the extreme values of the character on `T`) is open-ended and not
formalised.
-/

/-- the real Lie algebra `su(n)` of traceless skew-Hermitian matrices -/
def su (n : ℕ) : Submodule ℝ (Matrix (Fin n) (Fin n) ℂ) where
  carrier := {X | Xᴴ = -X ∧ X.trace = 0}
  add_mem' := by
    rintro X Y ⟨h1, h2⟩ ⟨h3, h4⟩
    exact ⟨by rw [conjTranspose_add, h1, h3, neg_add], by rw [trace_add, h2, h4, add_zero]⟩
  zero_mem' := ⟨by simp, by simp⟩
  smul_mem' := by
    rintro c X ⟨h1, h2⟩
    exact ⟨by rw [conjTranspose_smul, h1]; simp, by rw [trace_smul, h2, smul_zero]⟩

/-- the adjoint representation `Ad g : X ↦ g X g⋆` of `SU(n)` on `su(n)` -/
def Ad {n : ℕ} (g : specialUnitaryGroup (Fin n) ℂ) : su n →ₗ[ℝ] su n where
  toFun X := ⟨(g : Matrix (Fin n) (Fin n) ℂ) * X * star (g : Matrix (Fin n) (Fin n) ℂ),
    by
      obtain ⟨h1, h2⟩ := X.2
      refine ⟨?_, ?_⟩
      · rw [conjTranspose_mul, conjTranspose_mul, star_eq_conjTranspose,
          conjTranspose_conjTranspose, h1]
        simp [Matrix.mul_assoc]
      · rw [trace_mul_cycle, (mem_unitaryGroup_iff'.mp g.2.1), Matrix.one_mul, h2]⟩
  map_add' X Y := by
    apply Subtype.ext
    simp [Matrix.mul_add, Matrix.add_mul]
  map_smul' c X := by
    apply Subtype.ext
    simp

/-- the character of the adjoint representation -/
noncomputable def adChar {n : ℕ} (g : specialUnitaryGroup (Fin n) ℂ) : ℝ :=
  LinearMap.trace ℝ (su n) (Ad g)

theorem main :
    ∃ n ≥ 2, ∃ g : specialUnitaryGroup (Fin n) ℂ,
      (∃ d : Fin n → ℂ, (g : Matrix (Fin n) (Fin n) ℂ) = diagonal d ∧ Function.Injective d) ∧
      adChar g = 0 := by
  sorry

end OMA.S_mo_335458
