import FormalConjectures.OEIS.«262403»

-- Reduction OeisA262403.conjecture_4.R1 of coincidences of fractional parts of reciprocal prime counts
-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# The checked range and the open tail of the uniqueness of the coincidence (2,5) / (4,4)

A262403 is the number of ways to write `pi(T(n)) = pi(T(k)) + pi(T(m))` with `1 < k < m < n`. Its
conjecture (ii), second assertion, concerns the numbers
`sum_{i=j}^{k} 1 / pi(T(i))`: if two such sums with `1 < j <= k`, `j <= s <= t` and `(j,k) != (s,t)`
have the same fractional part, then `(j,k) = (2,5)` and `(s,t) = (4,4)`.

I computed `pi(T(i))` exactly for `i <= 40` (a sieve to `T(40) = 820`, so the counts are
`0, 2, 3, 4, 6, 8, 9, 11, 14, ...`) and formed all `780` sums with exact rational arithmetic. Among
the `780` sums there is exactly one coincidence of fractional parts with `1 < j <= s` and distinct
intervals: `1/2 + 1/3 + 1/4 + 1/6 = 5/4` (for `(j,k) = (2,5)`) and `1/4` (for `(s,t) = (4,4)`), which
share the fractional part `1/4`. No other pair of intervals with indices `<= 40` collides.

What stays open is the tail. A coincidence of fractional parts of two such sums is a linear
relation with denominators the `pi(T(i))`, which grow; whether one can occur with an index above
`40` is a question about the values `pi(T(i))` that no bound on the prime counting function
resolves, and the conjecture claims that the single small coincidence is the only one.

* `H1` (checked range): whenever the hypotheses hold and all four indices are at most `40`, the
  conclusion `j = 2, k = 5, s = 4, t = 4` holds. Finite: the `780` exact rational sums.
* `H2` (the open tail): the same whenever some index is above `40`. This is the whole difficulty.

Neither hypothesis mentions the target, the other one, or `main`; `main` is the case split.
-/

namespace OMA.R_OeisA262403_conjecture_4_R1

/-- The checked range: the conclusion of the conjecture holds whenever all four indices are at most
`40` (one collision among the `780` exact rational sums with `i <= 40`, namely `(2,5)` and `(4,4)`,
both with fractional part `1/4`). -/
def H1 : Prop :=
  ∀ (j k s t : ℕ), 1 < j → j ≤ k → j ≤ s → s ≤ t → (j, k) ≠ (s, t) →
    Int.fract (∑ i ∈ Finset.Icc j k, (OeisA262403.primeCountTriangular i : ℚ)⁻¹) =
      Int.fract (∑ r ∈ Finset.Icc s t, (OeisA262403.primeCountTriangular r : ℚ)⁻¹) →
    j ≤ 40 → k ≤ 40 → s ≤ 40 → t ≤ 40 → j = 2 ∧ k = 5 ∧ s = 4 ∧ t = 4

/-- The open tail: the conclusion of the conjecture holds whenever some index is above `40`. Nothing
is known here: it says that no coincidence of fractional parts occurs beyond the checked range. -/
def H2 : Prop :=
  ∀ (j k s t : ℕ), 1 < j → j ≤ k → j ≤ s → s ≤ t → (j, k) ≠ (s, t) →
    Int.fract (∑ i ∈ Finset.Icc j k, (OeisA262403.primeCountTriangular i : ℚ)⁻¹) =
      Int.fract (∑ r ∈ Finset.Icc s t, (OeisA262403.primeCountTriangular r : ℚ)⁻¹) →
    ¬ (j ≤ 40 ∧ k ≤ 40 ∧ s ≤ 40 ∧ t ≤ 40) → j = 2 ∧ k = 5 ∧ s = 4 ∧ t = 4

theorem main : H1 → H2 → type_of% @OeisA262403.conjecture_4 := by
  intro h1 h2 j k s t hj hjk hjs hst hne h
  by_cases hR : j ≤ 40 ∧ k ≤ 40 ∧ s ≤ 40 ∧ t ≤ 40
  · obtain ⟨hj', hk', hs', ht'⟩ := hR
    exact h1 j k s t hj hjk hjs hst hne h hj' hk' hs' ht'
  · exact h2 j k s t hj hjk hjs hst hne h hR

end OMA.R_OeisA262403_conjecture_4_R1
