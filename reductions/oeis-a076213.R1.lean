import OMAStatements.S_oeis_a076213

/-!
# A076213: an integer core for `s(n)/n → 1/2`

The target is a conjunction: `s(n)/n → 1/2`, `2s(n) > n`, `|v(n)/log n|` bounded and `Σ v(k) ~ c n log n`. `H2` keeps the
last three verbatim and replaces the first by its integer core: for every natural `k` there is `N` with
`(k+1)·|2 s(n) - n| < 2n` for all `n ≥ N`. `H1` is the bridge: `|s(n)/n - 1/2| = |2s(n) - n|/(2n) < 1/(k+1)`.
-/

-- Credit: @dogaozden

namespace OMA.R_oeis_a076213_R1

open Filter Asymptotics

/-- Bridge: the integer core for `s(n)` gives `s(n)/n → 1/2`; the other three conjuncts pass through. -/
def H1 : Prop :=
  ((∀ k : ℕ, ∃ N : ℕ, ∀ n ≥ N,
      ((k : ℤ) + 1) * |2 * ((OMA.S_oeis_a076213.s n : ℕ) : ℤ) - 1 * ((n : ℕ) : ℤ)| < 2 * ((n : ℕ) : ℤ)) ∧
    (∀ n : ℕ, 1 ≤ n → 2 * OMA.S_oeis_a076213.s n > n) ∧
    (∃ M : ℝ, ∀ n : ℕ, 2 ≤ n → |(OMA.S_oeis_a076213.v n : ℝ) / Real.log n| ≤ M) ∧
    (∃ c : ℝ, 1 < c ∧ c < 3 / 2 ∧
      Asymptotics.IsEquivalent Filter.atTop (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, (OMA.S_oeis_a076213.v k : ℝ))
        (fun n : ℕ => c * n * Real.log n))) →
    Filter.Tendsto (fun n : ℕ => (OMA.S_oeis_a076213.s n : ℝ) / n) Filter.atTop (nhds (1 / 2)) ∧
    (∀ n : ℕ, 1 ≤ n → 2 * OMA.S_oeis_a076213.s n > n) ∧
    (∃ M : ℝ, ∀ n : ℕ, 2 ≤ n → |(OMA.S_oeis_a076213.v n : ℝ) / Real.log n| ≤ M) ∧
    (∃ c : ℝ, 1 < c ∧ c < 3 / 2 ∧
      Asymptotics.IsEquivalent Filter.atTop (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, (OMA.S_oeis_a076213.v k : ℝ))
        (fun n : ℕ => c * n * Real.log n))

/-- Integer core for `2s(n) - n` together with the remaining three conjuncts. -/
def H2 : Prop :=
  (∀ k : ℕ, ∃ N : ℕ, ∀ n ≥ N,
      ((k : ℤ) + 1) * |2 * ((OMA.S_oeis_a076213.s n : ℕ) : ℤ) - 1 * ((n : ℕ) : ℤ)| < 2 * ((n : ℕ) : ℤ)) ∧
    (∀ n : ℕ, 1 ≤ n → 2 * OMA.S_oeis_a076213.s n > n) ∧
    (∃ M : ℝ, ∀ n : ℕ, 2 ≤ n → |(OMA.S_oeis_a076213.v n : ℝ) / Real.log n| ≤ M) ∧
    (∃ c : ℝ, 1 < c ∧ c < 3 / 2 ∧
      Asymptotics.IsEquivalent Filter.atTop (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, (OMA.S_oeis_a076213.v k : ℝ))
        (fun n : ℕ => c * n * Real.log n))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a076213.main := fun h1 h2 => h1 h2

end OMA.R_oeis_a076213_R1
