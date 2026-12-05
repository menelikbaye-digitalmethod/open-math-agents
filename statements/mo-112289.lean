import Mathlib

/-!
# Simultaneous monomialization of a set of operators

Source: https://mathoverflow.net/questions/112289
Credit: @yhay81

A matrix is monomial if it is `D P` with `D` diagonal and `P` a permutation matrix. The question
asks when a set of diagonalizable complex matrices `A_i` can be simultaneously put in monomial
form, i.e. `C⁻¹ A_i C` is monomial for all `i` and one invertible `C`, and in particular whether
condition (a) suffices: there are `n_i > 0` such that the powers `A_i ^ n_i` are diagonalizable
and pairwise commute.

Stated here is the claim that (a) suffices. Condition (b) and the later variant with at most
`n` generators are not stated.
-/

namespace OMA.S_mo_112289

open Matrix

/-- `A` is diagonalizable over `ℂ`: some invertible `P` makes `P⁻¹ A P` diagonal. -/
def IsDiagonalizable {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  ∃ P : Matrix (Fin n) (Fin n) ℂ, IsUnit P.det ∧ (P⁻¹ * A * P).IsDiag

/-- `M` is monomial: `M = D P` with `D` diagonal and `P` a permutation matrix. -/
def IsMonomial {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  ∃ (d : Fin n → ℂ) (σ : Equiv.Perm (Fin n)), M = diagonal d * σ.permMatrix ℂ

theorem main :
    ∀ (n : ℕ) (ι : Type) (A : ι → Matrix (Fin n) (Fin n) ℂ),
      (∀ i, IsDiagonalizable (A i)) →
      (∃ m : ι → ℕ, (∀ i, 0 < m i) ∧ (∀ i, IsDiagonalizable (A i ^ m i)) ∧
        ∀ i j, A i ^ m i * A j ^ m j = A j ^ m j * A i ^ m i) →
      ∃ C : Matrix (Fin n) (Fin n) ℂ, IsUnit C.det ∧ ∀ i, IsMonomial (C⁻¹ * A i * C) := by
  sorry

end OMA.S_mo_112289
