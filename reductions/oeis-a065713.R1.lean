import OMAStatements.S_oeis_a065713

/-!
# OEIS A065713: an integer core for the logarithmic lower bound

The first part says `log₄ n + 1/2 < a(n)`, where `a(n)` is the digit sum of `4^n`. `H2` states it in
integers, `2n < 4^(a(n))`, keeping the asymptotic second part unchanged. `H1` is the bridge: taking
logarithms, `log 2 + log n < a(n) · log 4 = 2 a(n) log 2`, which is `log₄ n < a(n) - 1/2`.
-/

-- Credit: @dogaozden

namespace OMA.R_oeis_a065713_R1

open OMA.S_oeis_a065713

/-- Integer core: `2n < 4^(a(n))` for `n > 0`, and the unchanged asymptotic part. -/
def H2 : Prop :=
  (∀ n : ℕ, 0 < n → 2 * n < 4 ^ a n) ∧
    Asymptotics.IsEquivalent Filter.atTop (fun n : ℕ => (a n : ℝ))
      (fun n : ℕ => 9 * Real.logb 10 2 * (n : ℝ))

/-- Bridge: the integer core gives the statement as posed. -/
def H1 : Prop :=
  ((∀ n : ℕ, 0 < n → 2 * n < 4 ^ a n) ∧
    Asymptotics.IsEquivalent Filter.atTop (fun n : ℕ => (a n : ℝ))
      (fun n : ℕ => 9 * Real.logb 10 2 * (n : ℝ))) →
  (∀ n : ℕ, 0 < n → Real.logb 4 (n : ℝ) + 1 / 2 < (a n : ℝ)) ∧
    Asymptotics.IsEquivalent Filter.atTop (fun n : ℕ => (a n : ℝ))
      (fun n : ℕ => 9 * Real.logb 10 2 * (n : ℝ))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a065713.main := fun h1 h2 => h1 h2

end OMA.R_oeis_a065713_R1
