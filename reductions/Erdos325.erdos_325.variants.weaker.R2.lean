import FormalConjectures.ErdosProblems.«325»

/-!
# Erdős Problem 325 (weaker form): an integer core over exponents `3/k - 1/j`

The target quantifies over real `ε > 0` with the real powers `x^(3/k - ε)`. `H2` is the integer
core: for every `k ≥ 3` and `j ≥ 1`, integers `C, N` with `x^(3j) ≤ C^(jk) f_k(x)^(jk) x^k` for
`x ≥ N` (natural powers only). `H1` is the bridge: `(x^(3/k - 1/j))^(jk) x^k = x^(3j)`, so
`jk`-th roots give `x^(3/k - 1/j) ≤ C f_k(x)`, and for `ε > 0` we pick `j` with `1/j ≤ ε`.
-/

-- Credit: @dogaozden

namespace OMA.R_Erdos325_erdos_325_variants_weaker_R2

open Asymptotics Filter

/-- Bridge: the integer bounds for every `j` give the real `ε` big-O statement. -/
def H1 : Prop :=
  (∀ k : ℕ, 3 ≤ k → ∀ j : ℕ, 0 < j → ∃ C N : ℕ, ∀ x : ℕ, N ≤ x →
      x ^ (3 * j) ≤ C ^ (j * k) * Erdos325.cardIsSumThreePowerBelow k x ^ (j * k) * x ^ k) →
    ∀ ε > 0, ∀ k : ℕ, 3 ≤ k → (fun x : ℕ => (x : ℝ) ^ ((3 / k : ℝ) - ε)) =O[atTop]
      (fun x => (Erdos325.cardIsSumThreePowerBelow k x : ℝ))

/-- Integer core: `x^(3j) ≤ C^(jk) f_k(x)^(jk) x^k` for large `x`, for every `k ≥ 3`, `j ≥ 1`. -/
def H2 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∀ j : ℕ, 0 < j → ∃ C N : ℕ, ∀ x : ℕ, N ≤ x →
    x ^ (3 * j) ≤ C ^ (j * k) * Erdos325.cardIsSumThreePowerBelow k x ^ (j * k) * x ^ k

theorem main : H1 → H2 → type_of% @Erdos325.erdos_325.variants.weaker := fun h1 h2 => h1 h2

end OMA.R_Erdos325_erdos_325_variants_weaker_R2
