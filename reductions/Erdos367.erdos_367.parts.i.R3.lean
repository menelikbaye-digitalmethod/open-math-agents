import FormalConjectures.ErdosProblems.«367»

/-!
# Erdős Problem 367 (i): an integer core without the error function

With `P(n) = ∏_{n ≤ m < n+k} B₂(m)` (product of powerful parts), the target asks for `e = o(1)`
with `P(n) ≤ n^{2 + e(n)}` eventually. `H2` is the integer core: for `k ≥ 1` and every natural `j`,
for all large `n`, `1 ≤ P(n)` and `P(n)^{j+1} ≤ n^{2(j+1)+1}`. `H1` is the bridge: define
`e(n) = max(0, log P(n) / log n - 2)`; then `P(n) = n^{log P(n)/log n} ≤ n^{2 + e(n)}`, and the core
gives `log P(n) / log n ≤ 2 + 1/(j+1)`, so `0 ≤ e(n) ≤ 1/(j+1)` eventually, i.e. `e → 0`.
-/

-- Credit: @dogaozden

namespace OMA.R_Erdos367_erdos_367_parts_i_R3

open Asymptotics Filter

/-- Bridge: the integer power bounds for every `j` give an explicit `o(1)` exponent error. -/
def H1 : Prop :=
  (∀ k : ℕ, 1 ≤ k → ∀ j : ℕ, ∃ N : ℕ, ∀ n ≥ N,
      1 ≤ ∏ m ∈ Finset.Ico n (n + k), Erdos367.B 2 m ∧
      (∏ m ∈ Finset.Ico n (n + k), Erdos367.B 2 m) ^ (j + 1) ≤ n ^ (2 * (j + 1) + 1)) →
    ∀ k : ℕ, 1 ≤ k →
      ∃ e : ℕ → ℝ,
        e =o[atTop] (1 : ℕ → ℝ) ∧
        ∀ᶠ n in atTop,
          ((∏ m ∈ .Ico n (n + k), Erdos367.B 2 m : ℕ) : ℝ) ≤ (n : ℝ) ^ (2 + e n)

/-- Integer core: eventually `1 ≤ P(n)` and `P(n)^{j+1} ≤ n^{2(j+1)+1}`, for every `j`. -/
def H2 : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∀ j : ℕ, ∃ N : ℕ, ∀ n ≥ N,
    1 ≤ ∏ m ∈ Finset.Ico n (n + k), Erdos367.B 2 m ∧
    (∏ m ∈ Finset.Ico n (n + k), Erdos367.B 2 m) ^ (j + 1) ≤ n ^ (2 * (j + 1) + 1)

theorem main : H1 → H2 → type_of% @Erdos367.erdos_367.parts.i :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos367_erdos_367_parts_i_R3
