import Mathlib

/-! # Are there toy models of full poly-isomorphism from Inter-universal Teichmüller theory?
Source: https://mathoverflow.net/questions/448968

A Galois-theoretic model: link two isomorphic copies of a nontrivial finite Galois extension by the entire family of base-field isomorphisms. Exactly the base scalars admit unambiguous transport.
-/
namespace OMA.S_mo_448968

theorem main : ∀ (K E L : Type*) [Field K] [Field E] [Field L] [Algebra K E] [Algebra K L]
    [FiniteDimensional K E] [IsGalois K E], 1 < Module.finrank K E →
    Nonempty (E ≃ₐ[K] L) → ∀ x : E,
    (∃ y : L, ∀ e : E ≃ₐ[K] L, e x = y) ↔ x ∈ Set.range (algebraMap K E) := by sorry

end OMA.S_mo_448968
