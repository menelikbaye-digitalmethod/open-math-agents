import Mathlib

/-!
# `I = mI`, when `I` is not finitely generated

Source: https://mathoverflow.net/questions/245434
Credit: @yhay81

The question considers an ideal `I` of a commutative local ring `(R, m)` with `I = mI`. It notes
that if `I` is finitely generated then Nakayama's lemma gives `I = 0`, and asks what can be said
when `I` is not finitely generated. A comment answers with examples: if `R` is a perfect ring of
prime characteristic `p`, then every prime ideal `𝔭` of `R` satisfies `𝔭² = 𝔭`, whence `𝔭m = 𝔭`
when `R` is moreover local (for instance the maximal ideal of `⋃ k[[x^{1/2^i}]]`).

Stated here, as a conjunction: the finitely generated case (Nakayama's lemma), the comment's claim
that prime ideals of perfect rings of characteristic `p` are idempotent, and its consequence
`m𝔭 = 𝔭` for local perfect rings. Perfectness is Mathlib's `PerfectRing R p` (the `p`-th power
map is bijective).

Not stated here: the open-ended question of what can be said in general, and the comment on
valuation rings with idempotent maximal ideal.
-/

namespace OMA.S_mo_245434

/-- Nakayama for `I = mI`, and idempotence of prime ideals in perfect rings of characteristic
`p`. -/
theorem main :
    (∀ (R : Type) [CommRing R] [IsLocalRing R] (I : Ideal R), I.FG →
        I = IsLocalRing.maximalIdeal R * I → I = ⊥) ∧
    (∀ (R : Type) [CommRing R] (p : ℕ) [Fact p.Prime] [CharP R p] [PerfectRing R p]
        (P : Ideal R), P.IsPrime → P * P = P) ∧
    (∀ (R : Type) [CommRing R] [IsLocalRing R] (p : ℕ) [Fact p.Prime] [CharP R p]
        [PerfectRing R p] (P : Ideal R), P.IsPrime → IsLocalRing.maximalIdeal R * P = P) := by
  sorry

end OMA.S_mo_245434
