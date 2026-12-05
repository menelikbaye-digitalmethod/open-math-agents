import Mathlib

/-! # Monogenic function fields
https://mathoverflow.net/questions/415067

A Dedekind-style non-monogeneity criterion: above a fixed residue specialization
of the polynomial ring, more distinct maps to the residue field than there are
residue elements obstruct a power integral basis. For a prime of degree one
these maps to the constant field count the degree-one places above it.
-/
namespace OMA.S_mo_415067
open Polynomial

theorem main : ∀ (k : Type*) [Field k] [Fintype k]
    (L : Type*) [Field L] [Algebra (RatFunc k) L] [FiniteDimensional (RatFunc k) L]
    [Algebra k[X] L] [IsScalarTower k[X] (RatFunc k) L]
    (κ : Type*) [Field κ] [Fintype κ] [Algebra k[X] κ]
    (n : ℕ), Fintype.card κ < n →
    ∀ (φ : Fin n → integralClosure k[X] L →ₐ[k[X]] κ), Function.Injective φ →
    ¬ ∃ a : integralClosure k[X] L, Algebra.adjoin k[X] {a} = ⊤ := by sorry
end OMA.S_mo_415067
