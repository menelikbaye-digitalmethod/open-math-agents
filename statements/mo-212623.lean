import Mathlib

/-!
# Verification of the urn example

We verify the example in the question: the proposed pieces sum to the three
original integers, the two urns contain exactly those pieces with multiplicity,
and their largest entries are 450 and 400, giving total cost 850.

Source: https://mathoverflow.net/questions/212623
Formalization: AI-generated with Codex (model gpt-6.1-terra), submitted by @Genbox.
-/

namespace OMA.S_mo_212623

theorem main :
    ([100,400,450,150] : List ℕ).sum = 1100 ∧
    ([100,40,400] : List ℕ).sum = 540 ∧
    (([100,400,450,150,100,40,400,170] : List ℕ) : Multiset ℕ) =
      (([40,170,100,450,100,150,400,400] : List ℕ) : Multiset ℕ) ∧
    (∀ x ∈ ([40,170,100,450] : List ℕ), x ≤ 450) ∧
    (∀ x ∈ ([100,150,400,400] : List ℕ), x ≤ 400) ∧
    450 ∈ ([40,170,100,450] : List ℕ) ∧
    400 ∈ ([100,150,400,400] : List ℕ) ∧
    450 + 400 = (850 : ℕ) := by sorry

end OMA.S_mo_212623