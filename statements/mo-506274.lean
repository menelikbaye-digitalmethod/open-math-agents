import Mathlib

/-!
# Behavior of univariate polynomial rings over fields modulo powers of irreducible polynomials

Source: https://mathoverflow.net/questions/506274
Credit: @bry789123-star

For a field `k`, irreducible polynomials `P₁, P₂ ∈ k[x]` and an integer `n > 1`, the post states
that the implication 1. ⇒ 2. holds in general: if `k[x]/(P₁^n)` and `k[x]/(P₂^n)` are isomorphic
as rings, then `k[x]/(P₁)` and `k[x]/(P₂)` are isomorphic as rings. That implication is stated here.
The post's actual question (whether the converse 2. ⇒ 1. can fail) is not what is stated.
-/

namespace OMA.S_mo_506274

open Polynomial

theorem main : ∀ (k : Type) [Field k] (P₁ P₂ : k[X]) (n : ℕ),
    Irreducible P₁ → Irreducible P₂ → 1 < n →
    Nonempty ((k[X] ⧸ Ideal.span {P₁ ^ n}) ≃+* (k[X] ⧸ Ideal.span {P₂ ^ n})) →
    Nonempty ((k[X] ⧸ Ideal.span {P₁}) ≃+* (k[X] ⧸ Ideal.span {P₂})) := by
  sorry

end OMA.S_mo_506274
