import Mathlib

/-!
# MathOverflow 339353: Minimal localization need it to "diagonalize" a matrix

Source: https://mathoverflow.net/questions/339353
Credit: @YevhenDiachenko0

For an `n × n` matrix `A` over `ℤ[t, t⁻¹]`, let `S(A)` be the set of natural numbers `m` for which
there are `P, Q ∈ GL(n, ℤ_(m)[t, t⁻¹])` with `P A Q` diagonal, and let `T(A)` be the set of those
`m ∈ S(A)` such that no `d ∈ S(A)` with `d ∣ m`, `d ≠ m` exists. The question asks: is `T(A)` a
finite set? (Its second sentence, whether `T(A)` is easy to compute, is open-ended.) `main` asserts
finiteness for every `n` and `A`. Conventions: `ℤ_(m)` is read as `ℤ[1/m]`, Mathlib's
`Localization.Away (m : ℤ)`: the post obtains `m` by clearing the denominators of matrices over
`ℚ[t, t⁻¹]`, so `S(A)` is closed under multiples and its divisibility-minimal elements are the
minimal localizations of the title; `ℕ` is the positive integers (`0 < m`); Laurent polynomials are
Mathlib's `LaurentPolynomial`, `A` is transported by the coefficient map `baseChange m`; diagonal
means `Matrix.IsDiag`. The post allows restricting to square-free `m`; this does not change `T(A)`.
-/

namespace OMA.S_mo_339353

open LaurentPolynomial

/-- The coefficient extension `ℤ[t, t⁻¹] → ℤ[1/m][t, t⁻¹]`. -/
noncomputable def baseChange (m : ℕ) : ℤ[T;T⁻¹] →+* (Localization.Away (m : ℤ))[T;T⁻¹] :=
  AddMonoidAlgebra.mapRingHom ℤ (algebraMap ℤ (Localization.Away (m : ℤ)))

/-- `S(A)`: the positive integers `m` such that `P * A * Q` is diagonal for some
`P, Q ∈ GL(n, ℤ[1/m][t, t⁻¹])`. -/
def S {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ[T;T⁻¹]) : Set ℕ :=
  {m | 0 < m ∧ ∃ P Q : GL (Fin n) ((Localization.Away (m : ℤ))[T;T⁻¹]),
    ((P : Matrix (Fin n) (Fin n) ((Localization.Away (m : ℤ))[T;T⁻¹])) * A.map (baseChange m) *
      (Q : Matrix (Fin n) (Fin n) ((Localization.Away (m : ℤ))[T;T⁻¹]))).IsDiag}

/-- `T(A)`: the elements of `S(A)` that are minimal for divisibility. -/
def Tmin {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ[T;T⁻¹]) : Set ℕ :=
  {m | m ∈ S A ∧ ¬ ∃ d ∈ S A, d ∣ m ∧ d ≠ m}

theorem main : ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℤ[T;T⁻¹]), (Tmin A).Finite := by
  sorry

end OMA.S_mo_339353
