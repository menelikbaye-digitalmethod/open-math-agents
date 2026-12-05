import FormalConjectures.ErdosProblems.«839»

/-!
# Erdős Problem 839 (i): an integer core for `limsup a(n)/n = ∞`

`H2` is the integer core: for every admissible `a` (positive, strictly increasing,
sum-of-consecutive-free) and all naturals `M, N` there is `n ≥ N` with `M n ≤ a(n)`. `H1` is the
bridge in `ℝ≥0∞`: frequently `M ≤ a(n)/n` (dividing by `n ≥ 1`), so `M ≤ limsup`, for every `M`;
any `r : ℝ≥0` is below `⌈r⌉`, so the `limsup` is `⊤`.
-/

-- Credit: @dogaozden

namespace OMA.R_Erdos839_erdos_839_parts_i_R2

open Filter Real Finset
open scoped ENNReal

/-- Bridge: frequent integer bounds `M n ≤ a(n)` for every `M` give `limsup a(n)/n = ⊤`. -/
def H1 : Prop :=
  (∀ (a : ℕ → ℕ), (∀ n, 1 ≤ a n) → StrictMono a → Erdos839.SumOfConsecutiveFree a →
      ∀ M N : ℕ, ∃ n ≥ N, M * n ≤ a n) →
    ∀ (a : ℕ → ℕ), (∀ n, 1 ≤ a n) → StrictMono a → Erdos839.SumOfConsecutiveFree a →
      atTop.limsup (fun n : ℕ => (a n : ℝ≥0∞) / n) = ⊤

/-- Integer core: for every `M`, `M n ≤ a(n)` for arbitrarily large `n`. -/
def H2 : Prop :=
  ∀ (a : ℕ → ℕ), (∀ n, 1 ≤ a n) → StrictMono a → Erdos839.SumOfConsecutiveFree a →
    ∀ M N : ℕ, ∃ n ≥ N, M * n ≤ a n

theorem main : H1 → H2 → type_of% @Erdos839.erdos_839.parts.i :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos839_erdos_839_parts_i_R2
