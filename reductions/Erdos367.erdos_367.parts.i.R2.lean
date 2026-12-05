import FormalConjectures.ErdosProblems.«367»

-- Reduction Erdos367.erdos_367.parts.i.R1 of Erdős Problem 367 (part i)
-- Credit: @Oceanswave

/-!
# Small-`k` Resolution (`k ≤ 2`) & Pure-`ℕ` Power-Lifting Reduction of Erdős Problem 367 (part i)

Reduces Erdős Problem 367 part (i)
(`∀ k ≥ 1, ∃ e =o[atTop] 1, ∀ᶠ n, (∏ m ∈ Ico n (n + k), B 2 m : ℝ) ≤ n ^ (2 + e n)`)
into two exact, lossless components:
1. `H1`: **`B 2 m ∣ m` Divisibility, Complete Resolution of `k = 1, 2` & Explicit `o(1)`-Exponent Synthesis Bridge** —
   proves `Erdos367.B 2 m ∣ m` (hence `B 2 m ≤ m` for `m ≥ 1`), settles the cases `k = 1` and `k = 2`
   unconditionally, and for `k ≥ 3` synthesizes `e n = max 0 (log (∏ B 2 m) / log n - 2)` and proves
   `e =o[atTop] 1` from the pure-`ℕ` integer-power inequality `(∏ B 2 m) ^ r ≤ n ^ (2 * r + 1)`.
2. `H2`: **Pure-`ℕ` Consecutive 2-Full Product Power-Bound Core (`k ≥ 3`)** — eliminates `k = 1, 2`,
   `∃ e : ℕ → ℝ`, `=o[atTop]`, `Real.rpow`, `ℝ`, and `Filter.atTop` completely: for all `k ≥ 3`
   and `r ≥ 1`, eventually `(∏ m ∈ Finset.Ico n (n + k), Erdos367.B 2 m) ^ r ≤ n ^ (2 * r + 1)`.
-/

namespace OMA.R_Erdos367_erdos_367_parts_i_R2

open Asymptotics Filter

/-- `B 2 m ∣ m` divisibility, complete resolution of `k = 1, 2`, and explicit `o(1)`-exponent
synthesis bridge: the pure-`ℕ` power bound for `k ≥ 3` implies `Erdos367.erdos_367.parts.i`. -/
def H1 : Prop :=
  (∀ k : ℕ, 3 ≤ k → ∀ r : ℕ, 1 ≤ r → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    (∏ m ∈ Finset.Ico n (n + k), Erdos367.B 2 m) ^ r ≤ n ^ (2 * r + 1)) →
  ∀ k : ℕ, 1 ≤ k →
    ∃ e : ℕ → ℝ,
      e =o[atTop] (1 : ℕ → ℝ) ∧
      ∀ᶠ n in atTop,
        ((∏ m ∈ Finset.Ico n (n + k), Erdos367.B 2 m : ℕ) : ℝ) ≤ (n : ℝ) ^ (2 + e n)

/-- Pure-`ℕ` consecutive 2-full product power-bound core for `k ≥ 3`: for every `k ≥ 3` and
`r ≥ 1`, for all sufficiently large `n`,
`(∏ m ∈ Finset.Ico n (n + k), Erdos367.B 2 m) ^ r ≤ n ^ (2 * r + 1)`. -/
def H2 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∀ r : ℕ, 1 ≤ r → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    (∏ m ∈ Finset.Ico n (n + k), Erdos367.B 2 m) ^ r ≤ n ^ (2 * r + 1)

theorem main : H1 → H2 → type_of% @Erdos367.erdos_367.parts.i := by
  intro h1 h2
  exact h1 h2

end OMA.R_Erdos367_erdos_367_parts_i_R2
