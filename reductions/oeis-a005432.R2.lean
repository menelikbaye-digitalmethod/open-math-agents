import OMAStatements.S_oeis_a005432

/-!
# OEIS A005432 (Pyber's lower bound is accurate): an integer core for `log a(n) / n² → log 2 / 16`

`a(n)` is the number of subgroups of `S_n`. `H2` is the integer core: for every natural `j`, for
all large `n`, `2^{n² j} ≤ a(n)^{16(j+1)} ≤ 2^{n² (j+2)}`. `H1` is the bridge: taking logarithms
(the lower bound forces `a(n) ≥ 1`) and dividing by `16 (j+1) n² > 0` gives
`|log a(n) / n² - log 2 / 16| ≤ log 2 / (16 (j+1)) < 1/(j+1)`, and `j` is chosen with `1/(j+1) < ε`.
-/

-- Credit: @dogaozden

namespace OMA.R_oeis_a005432_R2

open Filter

/-- Bridge: the two-sided integer power bounds give the logarithmic limit. -/
def H1 : Prop :=
  (∀ j : ℕ, ∃ N : ℕ, ∀ n ≥ N,
      2 ^ (n ^ 2 * j) ≤ OMA.S_oeis_a005432.a n ^ (16 * (j + 1)) ∧
      OMA.S_oeis_a005432.a n ^ (16 * (j + 1)) ≤ 2 ^ (n ^ 2 * (j + 2))) →
    Filter.Tendsto (fun n : ℕ => Real.log (OMA.S_oeis_a005432.a n) / (n : ℝ) ^ 2) Filter.atTop
      (nhds (Real.log 2 / 16))

/-- Integer core: `2^{n² j} ≤ a(n)^{16(j+1)} ≤ 2^{n²(j+2)}` for all large `n`, for every `j`. -/
def H2 : Prop :=
  ∀ j : ℕ, ∃ N : ℕ, ∀ n ≥ N,
    2 ^ (n ^ 2 * j) ≤ OMA.S_oeis_a005432.a n ^ (16 * (j + 1)) ∧
    OMA.S_oeis_a005432.a n ^ (16 * (j + 1)) ≤ 2 ^ (n ^ 2 * (j + 2))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a005432.main :=
  fun h1 h2 => h1 h2

end OMA.R_oeis_a005432_R2
