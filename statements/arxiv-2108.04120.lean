import Mathlib

/-!
# Eisenstein metrics: the lemma on diagonal unitary monodromy at the cusp

Source: https://arxiv.org/abs/2108.04120 (Cameron Franc, Eisenstein metrics, Section 5
(Unitary monodromy at the cusp), Lemma 5.1)

> Now let ρ be a representation with ρ(T) unitary. Then we can write ρ(T) = e^{2πi L} where L
> is Hermitian and real. In fact, we may and shall suppose that ρ(T) and L are both diagonal.
>
> Lemma. Suppose that ρ(T) and L are both diagonal. If h ∈ Pos(ρ) then h satisfies
> e(−Lz) h e(Lz) = h for all z ∈ ℂ.

Here (Notation and conventions, Definitions 2.4 and 2.5 of the paper) Γ = SL₂(ℤ),
T = [[1, 1], [0, 1]], e(M) = e^{2πi M} for complex matrices M, a choice of exponents for ρ is a
matrix L with ρ(T) = e(L), and
Pos(ρ) = {h ∈ Herm_d | h is positive definite and ρ(−I)ᵗ h conj(ρ(−I)) = h}.

What is stated: the lemma exactly as written, for every dimension d, every representation
ρ : SL₂(ℤ) → GL_d(ℂ), every real Hermitian diagonal L with ρ(T) = e(L) and ρ(T) diagonal, every
h ∈ Pos(ρ) and every z ∈ ℂ.

Conventions:
* Γ = `Matrix.SpecialLinearGroup (Fin 2) ℤ`, a representation is a group homomorphism
  `ρ : Γ →* Matrix.GeneralLinearGroup (Fin d) ℂ`; `-1` is −I in Γ and `T` is defined below.
* e(M) = `NormedSpace.exp ((2πi) • M)`, the matrix exponential; L z is written `z • L`.
* "L Hermitian and real": `L.IsHermitian` and every entry has imaginary part 0; "diagonal" is
  `Matrix.IsDiag`.
* Pos(ρ): `Matrix.PosDef` (which includes being Hermitian, with the order on ℂ from
  `ComplexOrder`) together with `(ρ (-1))ᵀ * h * (ρ (-1)).map star = h`, where `map star` is the
  entrywise complex conjugate.
-/

open scoped ComplexOrder

namespace OMA.S_arxiv_2108_04120

/-- The matrix `T = [[1, 1], [0, 1]]` in `SL₂(ℤ)`. -/
def T : Matrix.SpecialLinearGroup (Fin 2) ℤ :=
  ⟨!![1, 1; 0, 1], by simp [Matrix.det_fin_two]⟩

/-- `e(M) = exp(2πi M)`, the matrix exponential. -/
noncomputable def e {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ :=
  NormedSpace.exp ((2 * (Real.pi : ℂ) * Complex.I) • M)

/-- `Pos(ρ)`: positive definite Hermitian `h` with `ρ(−I)ᵗ h conj(ρ(−I)) = h`. -/
def Pos {d : ℕ}
    (ρ : Matrix.SpecialLinearGroup (Fin 2) ℤ →* Matrix.GeneralLinearGroup (Fin d) ℂ) :
    Set (Matrix (Fin d) (Fin d) ℂ) :=
  {h | h.PosDef ∧
    Matrix.transpose (ρ (-1) : Matrix (Fin d) (Fin d) ℂ) * h *
      (ρ (-1) : Matrix (Fin d) (Fin d) ℂ).map star = h}

theorem main : ∀ (d : ℕ)
    (ρ : Matrix.SpecialLinearGroup (Fin 2) ℤ →* Matrix.GeneralLinearGroup (Fin d) ℂ)
    (L : Matrix (Fin d) (Fin d) ℂ),
    L.IsHermitian → (∀ i j, (L i j).im = 0) → L.IsDiag →
    (ρ T : Matrix (Fin d) (Fin d) ℂ).IsDiag →
    (ρ T : Matrix (Fin d) (Fin d) ℂ) = e L →
    ∀ h ∈ Pos ρ, ∀ z : ℂ, e (-(z • L)) * h * e (z • L) = h := by
  sorry

end OMA.S_arxiv_2108_04120
