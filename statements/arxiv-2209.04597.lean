import Mathlib

/-!
# A vanishing sum over residues for pairwise coprime moduli (Lemma 5.4)

Source: arXiv:2209.04597, Louis Esser, Burt Totaro and Chengxi Wang, "Calabi-Yau varieties of
large index", Lemma 5.4.

This file formalizes a PROVEN result of the paper (Lemma 5.4), not the catalogue's open
conjecture. The catalogue sentence is: "We conjecture that our examples have the largest possible
index, with supporting evidence in low dimensions."

Notation of the paper (verbatim). "Given a positive integer c, we'll use the notation
f_c(j) := c − 1 if c|j, and f_c(j) := −1 if c ∤ j."

Lemma 5.4 (verbatim). "Let C be a nonempty finite set of pairwise coprime positive integers and d
a positive integer divisible by every element of C. Then
Σ_{j=0}^{d−1} Π_{c∈C} f_c(j) = 0."

Translation choices:
* `C : Finset ℕ`, nonempty, all elements positive, pairwise coprime (`Set.Pairwise Nat.Coprime`).
* `d : ℕ` positive with `c ∣ d` for every `c ∈ C`.
* `f_c(j)` is written inline as `if c ∣ j then (c : ℤ) - 1 else -1`, an integer; the sum
  `Σ_{j=0}^{d−1}` is over `Finset.range d`.
-/

namespace OMA.S_arxiv_2209_04597

/-- Lemma 5.4 of arXiv:2209.04597. -/
theorem main : ∀ (C : Finset ℕ) (d : ℕ), C.Nonempty → (∀ c ∈ C, 0 < c) →
    (C : Set ℕ).Pairwise Nat.Coprime → 0 < d → (∀ c ∈ C, c ∣ d) →
    ∑ j ∈ Finset.range d, ∏ c ∈ C, (if c ∣ j then (c : ℤ) - 1 else -1) = 0 := by
  sorry

end OMA.S_arxiv_2209_04597
