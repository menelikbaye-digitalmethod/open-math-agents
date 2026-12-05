import Mathlib

/-!
# MathOverflow 261624: Uniform Artin-Rees bound for annihilators in Noetherian local rings

Source: https://mathoverflow.net/questions/261624
Credit: @YevhenDiachenko0

Let `(A, 𝔪)` be a (commutative) Noetherian local ring. For each ideal `I` the Artin-Rees lemma gives
`j ≥ 0` with `𝔪^i ∩ I ⊆ 𝔪^(i-j) I` for all `i ≥ j`. The question asks whether one `j` can be chosen
that works for all the ideals `I = Ann_A(a)`, `a ∈ A`, simultaneously. `main` asserts that every
Noetherian local ring has such a uniform `j`. Conventions: `Ann a` is the annihilator of the
principal ideal `(a)`, i.e. `{f | f * a = 0}`; `∩` and the product of ideals are Mathlib's `⊓` and
`*` on `Ideal A`; the exponent `i - j` is only used for `i ≥ j`.
-/

namespace OMA.S_mo_261624

/-- The annihilator `Ann_A(a)` of an element `a`. -/
def Ann {A : Type} [CommRing A] (a : A) : Ideal A := (Ideal.span {a}).annihilator

theorem main : ∀ (A : Type) [CommRing A] [IsNoetherianRing A] [IsLocalRing A],
    ∃ j : ℕ, ∀ (a : A) (i : ℕ), j ≤ i →
      IsLocalRing.maximalIdeal A ^ i ⊓ Ann a ≤ IsLocalRing.maximalIdeal A ^ (i - j) * Ann a := by
  sorry

end OMA.S_mo_261624
