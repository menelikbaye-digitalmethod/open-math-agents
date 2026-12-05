import OMAStatements.S_mo_479710

/-!
# Ehrenfeucht–Mycielski density of ones: an integer core for the limit `1/2`

The target asks that `s(n)/n → 1/2`. `H2` is the integer core: for every natural `k` there is `N`
with `(k+1)·|2·s(n) - 1·n| < 2·n` for all `n ≥ N`. `H1` is the bridge:
`|s(n)/n - 1/2| = |2·s(n) - 1·n| / (2·n) < 1/(k+1)`, and every `ε > 0` exceeds some `1/(k+1)`.
-/

-- Credit: @dogaozden

namespace OMA.R_mo_479710_R1

open Filter Asymptotics

/-- Bridge: the integer bounds give `s(n)/n → 1/2`. -/
def H1 : Prop :=
  (∀ k : ℕ, ∃ N : ℕ, ∀ n ≥ N,
      ((k : ℤ) + 1) * |2 * (((∑ i ∈ Finset.range (n + 1), OMA.S_mo_479710.f i) : ℕ) : ℤ) - 1 * (((n) : ℕ) : ℤ)| < 2 * (((n) : ℕ) : ℤ)) →
    Filter.Tendsto (fun n : ℕ => ((∑ i ∈ Finset.range (n + 1), OMA.S_mo_479710.f i : ℕ) : ℝ) / n) Filter.atTop (nhds (1 / 2))

/-- Integer core: for each `k`, eventually `(k+1)|2·s(n) - 1·n| < 2·n`. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ N : ℕ, ∀ n ≥ N,
      ((k : ℤ) + 1) * |2 * (((∑ i ∈ Finset.range (n + 1), OMA.S_mo_479710.f i) : ℕ) : ℤ) - 1 * (((n) : ℕ) : ℤ)| < 2 * (((n) : ℕ) : ℤ)

theorem main : H1 → H2 → type_of% @OMA.S_mo_479710.main := fun h1 h2 => h1 h2

end OMA.R_mo_479710_R1
