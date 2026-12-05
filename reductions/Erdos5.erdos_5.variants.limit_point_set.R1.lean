import FormalConjectures.ErdosProblems.«5»

namespace OMA.R_Erdos5_erdos_5_variants_limit_point_set_R1

/--
Reduces Erdős Problem 5 (`variants.limit_point_set`: `Erdos5.limitPointSet = Set.Ici 0`) to
proving that every nonnegative rational `a / b` is approximated arbitrarily closely by normalized
prime gaps `(p_{n+1} - p_n) / log n` for arbitrarily large indices `n ≥ 2` (cleared of division),
combining subsequence extraction, density of nonnegative rationals, nonnegativity, and closedness
of `limitPointSet`.
-/
def H1 : Prop :=
  (∀ a b k N : ℕ, 1 ≤ b → 1 ≤ k → ∃ n : ℕ, N ≤ n ∧ 2 ≤ n ∧
    |((Nat.nth Nat.Prime (n + 1) - Nat.nth Nat.Prime n : ℕ) : ℝ) * (b : ℝ) -
      (a : ℝ) * Real.log (n : ℝ)| * (k : ℝ) < (b : ℝ) * Real.log (n : ℝ)) →
  Erdos5.limitPointSet = Set.Ici 0

def H2 : Prop :=
  ∀ a b k N : ℕ, 1 ≤ b → 1 ≤ k → ∃ n : ℕ, N ≤ n ∧ 2 ≤ n ∧
    |((Nat.nth Nat.Prime (n + 1) - Nat.nth Nat.Prime n : ℕ) : ℝ) * (b : ℝ) -
      (a : ℝ) * Real.log (n : ℝ)| * (k : ℝ) < (b : ℝ) * Real.log (n : ℝ)

theorem main : H1 → H2 → type_of% @Erdos5.erdos_5.variants.limit_point_set :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos5_erdos_5_variants_limit_point_set_R1
