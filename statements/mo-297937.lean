import Mathlib

/-!
# Inverse Galois problem for 2-groups with an involution as complex conjugation

Source: https://mathoverflow.net/questions/297937
Credit: ＠StanislavHronek94
Problem by orangeskid (MathOverflow; CC BY-SA 4.0).

The question: *It is known that the inverse Galois problem for solvable groups was solved by
Shafarevich. My question is the following: given G a finite 2-group and s an element of order 2
in G. Can we find a Galois extension K of ℚ with Galois group G such that s "is" the complex
conjugation on K?* This file states the affirmative answer.

Conventions: `G : Type` is a finite group whose order is a power of `2`, and `s : G` has
`orderOf s = 2`. `K` is a subfield of `ℂ` (`IntermediateField ℚ ℂ`), finite and Galois over `ℚ`;
every finite Galois extension of `ℚ` is isomorphic to one of these, and such a `K` is stable
under complex conjugation. *s is the complex conjugation on K* means: there is a group
isomorphism `φ : (K ≃ₐ[ℚ] K) ≃* G` and an automorphism `σ` of `K` that agrees with complex
conjugation on `K`, with `φ σ = s`. Since `s ≠ 1`, such a `K` is not contained in `ℝ`.
-/

namespace OMA.S_mo_297937

theorem main : ∀ (G : Type) [Group G] [Finite G] (s : G), (∃ n : ℕ, Nat.card G = 2 ^ n) →
    orderOf s = 2 →
    ∃ (K : IntermediateField ℚ ℂ) (φ : (K ≃ₐ[ℚ] K) ≃* G) (σ : K ≃ₐ[ℚ] K),
      FiniteDimensional ℚ K ∧ IsGalois ℚ K ∧
      (∀ x : K, ((σ x : K) : ℂ) = (starRingEnd ℂ) (x : ℂ)) ∧ φ σ = s := by
  sorry

end OMA.S_mo_297937
