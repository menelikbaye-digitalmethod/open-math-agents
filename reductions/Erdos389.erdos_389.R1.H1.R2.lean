import OMAReductions.R_Erdos389_erdos_389_R1

/-!
# Erdős 389, step R1.H1: finite cases, the divisibility-to-conditions transfer, and the tail

Write `L = n(n+1)⋯(n+k-1)`, `R = (n+k)⋯(n+2k-1)`, `N = n+2k-1`, `B = max(n-1, ⌊√N⌋)`.
The step R1.H1 asks, for every `n ≥ 1`, for a `k ≥ 1` such that every `k + s` with
`(n-1)/2 < s ≤ n-1` is `B`-smooth and `v_p(L) ≤ v_p(R)` for every prime `p ≤ B`.

The earlier split R1.H1.R1 claimed that the smoothness alone gives the small-prime inequalities,
which is false (`n = 2`, `k = 3`: the block is `{4}`, `B = 2`, but `v_2(2·3·4) = 3 > v_2(5·6·7) = 1`).
This split instead goes through the divisibility `L ∣ R` itself:

* `H1` (finite computation, true): for `1 ≤ n ≤ 9` the divisibility holds for some `k`; the least
  witnesses (OEIS A375071, shifted) are `k = 1, 5, 4, 207, 206, 2475, 984, 8171, 8170`.
* `H2` (the converse of R1.H2, true): `L ∣ R` forces both conditions. The second one is monotonicity
  of `v_p` under divisibility. For the first, a prime `p > B` has `p ≥ n` and `p² > N`, so by Legendre
  `v_p(R) - v_p(L) = ⌊(2μ - (n-1))/p⌋` with `μ = (n+k-1) mod p`; if `p ∣ k + s` with
  `(n-1)/2 < s ≤ n-1` then `μ = n-1-s` and this is `-1`, contradicting `L ∣ R`.
* `H3` (open): the Erdős–Straus divisibility for every `n ≥ 10`.
-/
-- Credit: @kaceymon

namespace OMA.R_Erdos389_erdos_389_R1_H1_R2

/-- The divisibility holds for every `1 ≤ n ≤ 9` (explicit witnesses `k ≤ 8171`). -/
def H1 : Prop := ∀ n : ℕ, 1 ≤ n → n ≤ 9 → ∃ k ≥ 1,
    ∏ i ∈ Finset.range k, (n + i) ∣ ∏ i ∈ Finset.range k, (n + k + i)

/-- Divisibility of the consecutive products forces the smooth block and the small-prime
valuation inequalities. -/
def H2 : Prop := ∀ n k : ℕ, 1 ≤ n → 1 ≤ k →
    ∏ i ∈ Finset.range k, (n + i) ∣ ∏ i ∈ Finset.range k, (n + k + i) →
    (∀ s : ℕ, n - 1 < 2 * s → s ≤ n - 1 → ∀ p : ℕ, p.Prime → p ∣ k + s →
      p ≤ max (n - 1) (Nat.sqrt (n + 2 * k - 1))) ∧
    (∀ p : ℕ, p.Prime → p ≤ max (n - 1) (Nat.sqrt (n + 2 * k - 1)) →
      padicValNat p (∏ i ∈ Finset.range k, (n + i)) ≤
        padicValNat p (∏ i ∈ Finset.range k, (n + k + i)))

/-- The Erdős–Straus divisibility for every `n ≥ 10`. -/
def H3 : Prop := ∀ n : ℕ, 10 ≤ n → ∃ k ≥ 1,
    ∏ i ∈ Finset.range k, (n + i) ∣ ∏ i ∈ Finset.range k, (n + k + i)

theorem main : H1 → H2 → H3 → OMA.R_Erdos389_erdos_389_R1.H1 := by
  intro h1 h2 h3 n hn
  have hex : ∃ k ≥ 1, ∏ i ∈ Finset.range k, (n + i) ∣ ∏ i ∈ Finset.range k, (n + k + i) := by
    by_cases h9 : n ≤ 9
    · exact h1 n hn h9
    · exact h3 n (by omega)
  obtain ⟨k, hk, hdvd⟩ := hex
  exact ⟨k, hk, h2 n k hn hk hdvd⟩

end OMA.R_Erdos389_erdos_389_R1_H1_R2
