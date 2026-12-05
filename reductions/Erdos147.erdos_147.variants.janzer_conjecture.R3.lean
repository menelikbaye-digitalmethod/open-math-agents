import FormalConjectures.ErdosProblems.«147»

/-!
# Erdős Problem 147 (Janzer's conjecture): an integer core over exponents `1/k`

The target quantifies over real `ε > 0` with the real power `n^(2 - 2/r + ε)`. `H2` is the integer
core: for every `r ≥ 3` and `k ≥ 1` there is an `r`-regular `H` and integers `C, N` with
`ex(n, H)^(rk) n^(2k) ≤ C^(rk) n^(2rk + r)` for `n ≥ N` (natural powers only, no subtraction).
`H1` is the bridge: `(n^(2 - 2/r + 1/k))^(rk) n^(2k) = n^(2rk + r)` for real powers, so `rk`-th roots
give `ex(n, H) ≤ C n^(2 - 2/r + 1/k)`, and for `ε > 0` we pick `k` with `1/k ≤ ε`.
-/

-- Credit: @dogaozden

namespace OMA.R_Erdos147_erdos_147_variants_janzer_conjecture_R3

open Filter Asymptotics SimpleGraph

open scoped Classical in
/-- Bridge: the integer `rk`-th power bounds for every `k` give the real `ε` statement. -/
def H1 : Prop :=
  (∀ r : ℕ, 3 ≤ r → ∀ k : ℕ, 0 < k →
      ∃ (q : ℕ) (H : SimpleGraph (Fin q)), 0 < q ∧ H.IsRegularOfDegree r ∧
        ∃ C N : ℕ, ∀ n : ℕ, N ≤ n →
          extremalNumber n H ^ (r * k) * n ^ (2 * k) ≤ C ^ (r * k) * n ^ (2 * r * k + r)) →
    ∀ r : ℕ, 3 ≤ r → ∀ ε : ℝ, 0 < ε →
      ∃ (q : ℕ) (H : SimpleGraph (Fin q)), 0 < q ∧ H.IsRegularOfDegree r ∧
        (fun n : ℕ => (extremalNumber n H : ℝ)) =O[atTop]
          fun n : ℕ => (n : ℝ) ^ (2 - 2 / (r : ℝ) + ε)

open scoped Classical in
/-- Integer core: for every `r ≥ 3` and `k ≥ 1`, some `r`-regular `H` has
`ex(n, H)^(rk) n^(2k) ≤ C^(rk) n^(2rk + r)` for large `n`. -/
def H2 : Prop :=
  ∀ r : ℕ, 3 ≤ r → ∀ k : ℕ, 0 < k →
    ∃ (q : ℕ) (H : SimpleGraph (Fin q)), 0 < q ∧ H.IsRegularOfDegree r ∧
      ∃ C N : ℕ, ∀ n : ℕ, N ≤ n →
        extremalNumber n H ^ (r * k) * n ^ (2 * k) ≤ C ^ (r * k) * n ^ (2 * r * k + r)

theorem main : H1 → H2 → type_of% @Erdos147.erdos_147.variants.janzer_conjecture :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos147_erdos_147_variants_janzer_conjecture_R3
