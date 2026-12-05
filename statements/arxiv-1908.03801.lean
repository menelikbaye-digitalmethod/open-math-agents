import Mathlib

/-!
# Word measures and automorphism orbits in free groups

Conjecture 1.2 of Liam Hanany, Chen Meiri, and Doron Puder,
*Some Orbits of Free Words that are Determined by Measures on Finite Groups*
(arXiv:1908.03801). The authors also trace the question to Amit and Vishne
and to Shalev's Conjecture 4.2.

Source: https://arxiv.org/html/1908.03801#S1

A tuple assigns an element of the finite group to each free generator.
The probability of a value is the number of tuples giving that value
divided by the total number of tuples, which is the same for both words.
-/

namespace OMA.S_arxiv_1908_03801

/-- Two free words inducing the same distribution on every finite group
belong to the same orbit under automorphisms of the free group. -/
theorem main :
    ∀ (r : ℕ), 1 ≤ r → ∀ w₁ w₂ : FreeGroup (Fin r),
      (∀ (G : Type) [Group G] [Finite G] (g : G),
        Nat.card {x : Fin r → G // FreeGroup.lift x w₁ = g} =
          Nat.card {x : Fin r → G // FreeGroup.lift x w₂ = g}) →
      ∃ φ : FreeGroup (Fin r) ≃* FreeGroup (Fin r), φ w₁ = w₂ := by
  sorry

end OMA.S_arxiv_1908_03801
