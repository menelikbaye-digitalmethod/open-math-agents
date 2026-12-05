import FormalConjectures.ErdosProblems.«942»

/-!
# Erdős 942: from a fixed-error family to an `o(1)` error term

The target asks for `c > 0` and one function `o = o(1)` with `h(n) < (log n)^(c + o(n))` for all
large `n` and `h(n) > (log n)^(c - o(n))` for infinitely many `n`. `H2` is the fixed-error family:
some `c > 0` such that for every `k`, eventually `h(n) < (log n)^(c + 1/(k+1))`, and
`h(n) > (log n)^(c - 1/(k+1))` for infinitely many `n`. `H1` is the diagonal bridge: pick an
upper-bound threshold `t k` and a lower-bound witness `w k > k + 3` for each `k`, build monotone
thresholds `U` with `U (k+1) > w k`, let `K(n)` be the largest `k ≤ n` with `U k ≤ n`, and set
`o(n) = 1/(K(n)+1)`. Then `K → ∞`, the upper bound holds past `U 0`, and at each witness `w k`
we have `K(w k) ≤ k`, so `o(w k) ≥ 1/(k+1)` and the lower bound transfers (since `log (w k) ≥ 1`).
-/

-- Credit: @dogaozden

open Erdos942

namespace OMA.R_Erdos942_erdos_942_R2

open scoped Asymptotics

/-- Bridge: the fixed-error family gives a single `o(1)` error term (diagonal argument). -/
def H1 : Prop :=
  (∃ c > (0 : ℝ), ∀ k : ℕ,
      (∀ᶠ n in Filter.atTop,
        (erdos_942.h n : ℝ) < (Real.log n) ^ (c + 1 / ((k : ℝ) + 1))) ∧
      {n : ℕ | (erdos_942.h n : ℝ) > (Real.log n) ^ (c - 1 / ((k : ℝ) + 1))}.Infinite) →
    ∃ c > (0 : ℝ), ∃ (o : ℕ → ℝ), o =o[Filter.atTop] (1 : ℕ → ℝ) ∧
      (∀ᶠ n in Filter.atTop, (erdos_942.h n : ℝ) < (Real.log n) ^ (c + o n)) ∧
      {n : ℕ | (erdos_942.h n : ℝ) > (Real.log n) ^ (c - o n)}.Infinite

/-- Fixed-error family: for every `k`, the bounds hold with error `1/(k+1)`. -/
def H2 : Prop :=
  ∃ c > (0 : ℝ), ∀ k : ℕ,
    (∀ᶠ n in Filter.atTop,
      (erdos_942.h n : ℝ) < (Real.log n) ^ (c + 1 / ((k : ℝ) + 1))) ∧
    {n : ℕ | (erdos_942.h n : ℝ) > (Real.log n) ^ (c - 1 / ((k : ℝ) + 1))}.Infinite

theorem main : H1 → H2 → type_of% @Erdos942.erdos_942 := fun h1 h2 => h1 h2

end OMA.R_Erdos942_erdos_942_R2
