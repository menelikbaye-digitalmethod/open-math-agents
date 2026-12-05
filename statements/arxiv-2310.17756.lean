import Mathlib

/-!
# Coefficients after adding distinct variables in two alphabets

Houcine Ben Dali, *A note on the map expansion of Jack polynomials*,
Lemma 4.5.
https://arxiv.org/abs/2310.17756

This is the coefficientwise form of the lemma. After identifying the two
alphabets, gamma supports the squared variables and delta the single
variables. An initial subset beta of gamma has size j. A subset B of delta
of size r - i assigns exactly the single variables from the second alphabet.
The two bijection counts record the orders of the distinct insertions in the
two alphabets. Only coefficients with these exponent profiles can occur.
-/

namespace OMA.S_arxiv_2310_17756

open scoped BigOperators Nat

noncomputable def orderedInsertions {A : Type*} (n : ℕ) (S : Finset A) : ℕ :=
  Nat.card (Fin n ≃ ↥S)

noncomputable def insertionCoeff {A : Type*} [DecidableEq A]
    (r s j i : ℕ) (gamma delta : Finset A) : ℕ :=
  ∑ beta ∈ gamma.powersetCard j, ∑ B ∈ delta.powersetCard (r - i),
    orderedInsertions (r + s - j) ((gamma \ beta) ∪ (delta \ B)) *
      orderedInsertions (r - j) ((gamma \ beta) ∪ B)

theorem main : ∀ (A : Type) [DecidableEq A] (r s j i : ℕ),
    j ≤ i → i ≤ r → ∀ (gamma delta : Finset A),
    Disjoint gamma delta → gamma.card = i → delta.card = 2 * (r - i) + s →
      insertionCoeff r s j i gamma delta =
        i.choose j * (2 * (r - i) + s).choose (r - i) * (r - j)! * (r + s - j)! := by
  sorry

end OMA.S_arxiv_2310_17756
