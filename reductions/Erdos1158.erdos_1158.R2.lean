import FormalConjectures.ErdosProblems.«1158»

/-!
# Erdős Problem 1158: an integer core over exponents `t - r^(1-t) - 1/j`

The target quantifies over real `ε > 0` with the real powers `n^(t - r^(1-t) - ε)`. Write
`R = r^(t-1)`. `H2` is the integer core: for every `t, r ≥ 2` and `j ≥ 1`, eventually
`n^(tjR) ≤ ex_t(n, K_t(r))^(jR) n^(j+R)` (natural powers only). `H1` is the bridge:
`r^(1-t) = 1/R` and `(n^(t - 1/R - 1/j))^(jR) n^(j+R) = n^(tjR)`, so `jR`-th roots give
`n^(t - 1/R - 1/j) ≤ ex_t(n, K_t(r))`, and for `ε > 0` we pick `j` with `1/j ≤ ε`.
-/

-- Credit: @dogaozden

namespace OMA.R_Erdos1158_erdos_1158_R2

open Filter Asymptotics

/-- Bridge: the integer bounds for every `j` give the real `ε` statement. -/
def H1 : Prop :=
  (∀ t r : ℕ, 2 ≤ t → 2 ≤ r → ∀ j : ℕ, 0 < j → ∀ᶠ n : ℕ in atTop,
      n ^ (t * j * r ^ (t - 1)) ≤
        Hypergraph.partiteExtremalNumber n t r ^ (j * r ^ (t - 1)) * n ^ (j + r ^ (t - 1))) →
    ∀ t r : ℕ, 2 ≤ t → 2 ≤ r →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      (n : ℝ) ^ ((t : ℝ) - (r : ℝ) ^ (1 - (t : ℝ)) - ε) ≤
        (Hypergraph.partiteExtremalNumber n t r : ℝ)

/-- Integer core: with `R = r^(t-1)`, eventually `n^(tjR) ≤ ex_t(n, K_t(r))^(jR) n^(j+R)`. -/
def H2 : Prop :=
  ∀ t r : ℕ, 2 ≤ t → 2 ≤ r → ∀ j : ℕ, 0 < j → ∀ᶠ n : ℕ in atTop,
    n ^ (t * j * r ^ (t - 1)) ≤
      Hypergraph.partiteExtremalNumber n t r ^ (j * r ^ (t - 1)) * n ^ (j + r ^ (t - 1))

theorem main : H1 → H2 → type_of% @Erdos1158.erdos_1158 := fun h1 h2 => h1 h2

end OMA.R_Erdos1158_erdos_1158_R2
