import Mathlib

/-!
# Expected number of shared 1s between two binary strings from a given set

Source: https://mathoverflow.net/questions/108599
Credit: @Aryan-Poonacha

The source: a set `S` holds `2^N - K` distinct binary strings of length `N`, and two strings are
picked at random from `S`. What is the expected number of indices where both strings have a `1`?
The asker proposes an answer and asks for it to be verified: with `N¹ᵢ` the number of strings
in `S` with a `1` at index `i`, the expected number is `∑ᵢ C(N¹ᵢ, 2) / C(|S|, 2)` (the term being
`0` when `N¹ᵢ < 2`, which is also the value of `C(N¹ᵢ, 2)` then). The answer confirms this
(it writes `N¹ᵢ` as `2^(N-1) - kᵢ` through the missing strings).

Conventions taken here (the reading of the asker and the answer):
* a binary string of length `N` is a map `Fin N → Bool`, with `true` for `1`;
* the two strings are distinct and the unordered pair is uniform among the `C(|S|, 2)` pairs
  (this is the model behind the binomial coefficients), so `|S| ≥ 2`;
* the expectation is the average over those pairs.

The side question relating this to the expected Hamming distance is not stated.
-/

namespace OMA.S_mo_108599

/-- The number of indices where every string of `P` has a `1`; for a pair of strings, the number
of shared `1`s. -/
def shared {N : ℕ} (P : Finset (Fin N → Bool)) : ℕ :=
  (Finset.univ.filter fun i => ∀ s ∈ P, s i = true).card

/-- The expected number of shared `1`s of two distinct strings picked uniformly from `S`. -/
def expectedShared {N : ℕ} (S : Finset (Fin N → Bool)) : ℚ :=
  (∑ P ∈ S.powersetCard 2, (shared P : ℚ)) / (S.card.choose 2 : ℚ)

/-- The asker's formula is correct. -/
theorem main :
    ∀ (N K : ℕ) (S : Finset (Fin N → Bool)), S.card = 2 ^ N - K → 2 ≤ S.card →
      expectedShared S =
        ∑ i : Fin N, ((S.filter fun s => s i = true).card.choose 2 : ℚ) / (S.card.choose 2 : ℚ) := by
  sorry

end OMA.S_mo_108599
