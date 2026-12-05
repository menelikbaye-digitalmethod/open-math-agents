import Mathlib

/-!
# Valuation of a polynomial quotient at a pole

David Kurniadi Angdinata and Mentzelos Melistas, *Tamagawa numbers and torsion
of elliptic curves over function fields*, Lemma 2.5.
https://arxiv.org/abs/2609.31910

At a pole, the leading term determines the valuation of a polynomial with integral
coefficients and unit leading coefficient. The paper uses additive valuations, so a pole
has valuation greater than one in the multiplicative convention below. In particular,
a nonconstant polynomial over a trivially valued subfield evaluates outside that subfield.
-/

namespace OMA.S_arxiv_2609_31910

open Polynomial

theorem main : ∀ {F Γ : Type*} [Field F] [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation F Γ) (f : F), 1 < v f →
    (∀ G H : F[X], (∀ i, v (G.coeff i) ≤ 1) → (∀ i, v (H.coeff i) ≤ 1) →
        v G.leadingCoeff = 1 → v H.leadingCoeff = 1 →
        v (G.eval f / H.eval f) = v f ^ ((G.natDegree : ℤ) - H.natDegree)) ∧
    (∀ (k : Subfield F) [v.IsTrivialOn k] (G : k[X]), 0 < G.natDegree →
        G.aeval f ∉ k) := by
  sorry

end OMA.S_arxiv_2609_31910
