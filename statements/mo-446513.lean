import Mathlib

/-!
# Countable highly order-transitive subgroups of Aut(ℚ, ≤)

Source: https://mathoverflow.net/questions/446513

The question: Consider A := Aut(ℚ, ≤), the group of order-automorphisms of (ℚ, ≤). Call a subgroup
U highly order-transitive if for any two finite ordered sequences s₁ and s₂ of the same size, there
is an order-automorphism of U which sends s₁ to s₂. Do there exist countable, highly
order-transitive subgroups U of A with the following additional property: there exists an element
u in U which fixes every element of ℚ outside some open interval (a, b) with a ≠ b and a, b ∈ ℚ,
and no element in (a, b) itself?

The answer given here is yes, and `main` states exactly that. The group A is Mathlib's group
`ℚ ≃o ℚ` of order isomorphisms of ℚ. A finite ordered sequence is read as a strictly increasing
finite sequence of rationals, the standard reading (only such sequences can be mapped to one
another by order-automorphisms). The interval (a, b) with a ≠ b is taken with a < b, so it is
nonempty. There are no asks left out.

The question had no accepted answer when read (2026-11-29 UTC). The answer and the proof here are
this submission's own, not taken from the source.

Credit: @Aryan-Poonacha
-/

namespace OMA.S_mo_446513

theorem main :
    ∃ U : Subgroup (ℚ ≃o ℚ),
      Countable U ∧
      (∀ (n : ℕ) (s t : Fin n → ℚ), StrictMono s → StrictMono t →
        ∃ g ∈ U, ∀ i : Fin n, g (s i) = t i) ∧
      ∃ u ∈ U, ∃ a b : ℚ, a < b ∧
        (∀ x : ℚ, x ∉ Set.Ioo a b → u x = x) ∧ ∀ x ∈ Set.Ioo a b, u x ≠ x := by
  sorry

end OMA.S_mo_446513
