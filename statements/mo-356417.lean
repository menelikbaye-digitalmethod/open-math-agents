import Mathlib

/-!
# Unique products of integers in fixed-size intervals

Source: https://mathoverflow.net/questions/356417
Credit: @JeremyDevs

Question (MathOverflow 356417). Fix a positive integer `d` and put
`f_n(S) = ∏_{i ∈ S} (n + i)` for subsets `S ⊆ {1, …, d}`. Let `n_0(d)` be the least value such
that `f_n` is injective for every `n ≥ n_0(d)`. What are good lower and upper bounds on `n_0(d)`?

The answer improves the lower bound with prime constellations: from the prime quadruplet
`101, 103, 107, 109` one gets `11021 * 11009 = 10807 * 11227`, so with `d = 421` and `n = 10806`
the subsets `{203, 215}` and `{1, 421}` have the same product, and `n_0(421) > 10806`.
`main` states this bound: any threshold `n_0` beyond which every `f_n` (for `d = 421`) is
injective must exceed `10806`.

Conventions:
* Subsets of `{1, …, d}` are `Finset ℕ` contained in `Finset.Icc 1 d`; `f n S` is the product of
  `n + i` over `i ∈ S` (the empty product is `1`).
* `IsThreshold d n0` says that for every `n ≥ n0`, `f n` is injective on subsets of `{1, …, d}`.
-/

namespace OMA.S_mo_356417

/-- `f n S = ∏_{i ∈ S} (n + i)`. -/
def f (n : ℕ) (S : Finset ℕ) : ℕ := ∏ i ∈ S, (n + i)

/-- For every `n ≥ n0`, `f n` is injective on the subsets of `{1, …, d}`. -/
def IsThreshold (d n0 : ℕ) : Prop :=
  ∀ n, n0 ≤ n → ∀ S T : Finset ℕ, S ⊆ Finset.Icc 1 d → T ⊆ Finset.Icc 1 d →
    f n S = f n T → S = T

/-- Every injectivity threshold for `d = 421` exceeds `10806`, so `n_0(421) > 10806`. -/
theorem main : ∀ n0 : ℕ, IsThreshold 421 n0 → 10806 < n0 := by
  sorry

end OMA.S_mo_356417
