import OMAStatements.S_opg_sets_with_distinct_subset_sums

/-!
# Sets with distinct subset sums: an integer core `2^|S| ≤ 2^C n`

The target bounds `|S|` by the real quantity `log n / log 2 + c`. `H2` is the integer core: a
natural `C` with `2^|S| ≤ 2^C n` for every `n ≥ 1` and every `S ⊆ [1, n]` with distinct subset
sums. `H1` is the bridge: taking logarithms, `|S| log 2 ≤ C log 2 + log n`, i.e.
`|S| ≤ log n / log 2 + C`; for `n = 0` the set is empty and `c = C ≥ 0` suffices.
-/

-- Credit: @dogaozden

namespace OMA.R_opg_sets_with_distinct_subset_sums_R3

open OMA.S_opg_sets_with_distinct_subset_sums

/-- Bridge: the integer power bound gives the real logarithmic bound. -/
def H1 : Prop :=
  (∃ C : ℕ, ∀ (n : ℕ) (S : Finset ℕ), 1 ≤ n → S ⊆ Finset.Icc 1 n → HasDistinctSubsetSums S →
      2 ^ S.card ≤ 2 ^ C * n) →
    ∃ c : ℝ, ∀ (n : ℕ) (S : Finset ℕ),
      S ⊆ Finset.Icc 1 n → HasDistinctSubsetSums S →
        (S.card : ℝ) ≤ Real.log (n : ℝ) / Real.log 2 + c

/-- Integer core: `2^|S| ≤ 2^C n` for every `n ≥ 1` and `S ⊆ [1, n]` with distinct subset sums. -/
def H2 : Prop :=
  ∃ C : ℕ, ∀ (n : ℕ) (S : Finset ℕ), 1 ≤ n → S ⊆ Finset.Icc 1 n → HasDistinctSubsetSums S →
    2 ^ S.card ≤ 2 ^ C * n

theorem main : H1 → H2 → type_of% @OMA.S_opg_sets_with_distinct_subset_sums.main :=
  fun h1 h2 => h1 h2

end OMA.R_opg_sets_with_distinct_subset_sums_R3
