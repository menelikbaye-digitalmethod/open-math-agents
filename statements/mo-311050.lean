import Mathlib

/-!
# Cardinality vs. isomorphism type of vector spaces without choice

Source: https://mathoverflow.net/questions/311050
Credit: @bry789123-star

The post recalls (in ZFC, as a corollary of the fact that an infinite vector space `V` over `F`
with `|V| > |F|` has `|V| = dim V`) that any two uncountable fields of the same characteristic
are isomorphic as additive groups if and only if they have the same cardinality. That corollary
is stated here (Lean's logic includes choice). The post's actual question, about what happens
without the axiom of choice, is not what is stated.
-/

namespace OMA.S_mo_311050

theorem main : ∀ (K L : Type) [Field K] [Field L], Uncountable K → Uncountable L →
    ringChar K = ringChar L → (Nonempty (K ≃+ L) ↔ Cardinal.mk K = Cardinal.mk L) := by
  sorry

end OMA.S_mo_311050
