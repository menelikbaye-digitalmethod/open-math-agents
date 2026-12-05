import Mathlib

/-! # If n is not a power of 2 then the dual Stiefel–Whitney class is zero
Source: https://mathoverflow.net/questions/358318

An algebraic finite-dimensional formulation of the inverse Wu identity: `H i`
is degree `i`, `ev` is evaluation on the fundamental class, `sq` is total
Steenrod square, and `dual` is the inverse total class. The stated conclusion
is the degree `n-1` component, using the required Poincaré-duality detection.
The adjunction is precisely the identity in the question applied to `Sq a`.
-/
namespace OMA.S_mo_358318

theorem main : ∀ (n : ℕ), 0 < n → (∀ k : ℕ, n ≠ 2 ^ k) →
    ∀ (A : Type*) [CommRing A] [Algebra (ZMod 2) A]
    (H : ℕ → Submodule (ZMod 2) A),
    (∀ i j (a b : A), a ∈ H i → b ∈ H j → a * b ∈ H (i + j)) →
    (∀ i, n < i → H i = ⊥) →
    (ev : A →ₗ[ZMod 2] ZMod 2) →
    (∀ i (a : A), i ≠ n → a ∈ H i → ev a = 0) →
    (sq : A →+* A) →
    (∀ x : A, x ∈ H 1 → sq x = x + x ^ 2) →
    (dual : ℕ → A) → (∀ i, dual i ∈ H i) →
    (∀ a : A, ev (∑ i ∈ Finset.range (n + 1), dual i * sq a) = ev a) →
    (∀ a : A, a ∈ H (n - 1) →
      (∀ x : A, x ∈ H 1 → ev (a * x) = 0) → a = 0) →
    dual (n - 1) = 0 := by sorry

end OMA.S_mo_358318
