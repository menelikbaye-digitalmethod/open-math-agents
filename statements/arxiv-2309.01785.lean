import Mathlib

/-!
# A commuting expression for a product of quadratic automorphisms

Clément de Seguins Pazzis, *Products of involutions in symplectic groups over
general fields (I)*, Lemma 7.3 (Commutation Lemma for quadratic elements).
https://arxiv.org/abs/2309.01785

The monic annihilating quadratics have linear coefficients p and q and
nonzero constant coefficients c and d. For the product u of the two
automorphisms, each factor commutes with u + cd • u⁻¹.
-/

namespace OMA.S_arxiv_2309_01785

theorem main : ∀ (K V : Type) [Field K] [AddCommGroup V] [Module K V]
    (a b : (Module.End K V)ˣ) (p q c d : K), c * d ≠ 0 →
    (a : Module.End K V) ^ 2 + p • (a : Module.End K V) + c • 1 = 0 →
    (b : Module.End K V) ^ 2 + q • (b : Module.End K V) + d • 1 = 0 →
    let u := a * b
    let z := (u : Module.End K V) + (c * d) • (↑u⁻¹ : Module.End K V)
    Commute (a : Module.End K V) z ∧ Commute (b : Module.End K V) z := by
  sorry

end OMA.S_arxiv_2309_01785
