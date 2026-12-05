import FormalConjectures.ErdosProblems.«208»

/-!
# Erdős 208 (ii): from a fixed-error family to an `o(1)` error

The target asks for `c = o(1)` with `s_{n+1} - s_n ≤ (1 + c(n)) (π²/6) log s_n / log log s_n`
for all large `n`. `H2` is the fixed-error family: for every `j` the same bound holds eventually
with `c = 1/(j+1)`. `H1` is the diagonal bridge: pick thresholds `T j`, make them monotone
(`U j = max_{i ≤ j} T i + j`), let `K(n)` be the largest `j ≤ n` with `U j ≤ n`, and set the
error to `1/(K(n)+1)`. Then `K → ∞`, so the error is `o(1)`, and `n ≥ T (K n)` past `U 0`.
-/

-- Credit: @dogaozden

namespace OMA.R_Erdos208_erdos_208_parts_ii_R2

open Filter Asymptotics

/-- Bridge: the fixed-error family gives a single `o(1)` error (diagonal argument). -/
def H1 : Prop :=
  (∀ j : ℕ, ∃ M : ℕ, ∀ n : ℕ, M ≤ n →
      (Erdos208.erdos208.s (n + 1) : ℝ) - Erdos208.erdos208.s n ≤ (1 + 1 / ((j : ℝ) + 1)) * (Real.pi ^ 2 / 6) *
        Real.log (Erdos208.erdos208.s n) / Real.log (Real.log (Erdos208.erdos208.s n))) →
    ∃ (c : ℕ → ℝ), (c =o[atTop] (1 : ℕ → ℝ)) ∧ ∀ᶠ n in atTop,
      (Erdos208.erdos208.s (n + 1) : ℝ) - Erdos208.erdos208.s n ≤ (1 + c n) * (Real.pi ^ 2 / 6) *
        Real.log (Erdos208.erdos208.s n) / Real.log (Real.log (Erdos208.erdos208.s n))

/-- Fixed-error family: for every `j`, eventually the bound holds with error `1/(j+1)`. -/
def H2 : Prop :=
  ∀ j : ℕ, ∃ M : ℕ, ∀ n : ℕ, M ≤ n →
    (Erdos208.erdos208.s (n + 1) : ℝ) - Erdos208.erdos208.s n ≤ (1 + 1 / ((j : ℝ) + 1)) * (Real.pi ^ 2 / 6) *
        Real.log (Erdos208.erdos208.s n) / Real.log (Real.log (Erdos208.erdos208.s n))

theorem main : H1 → H2 → type_of% @Erdos208.erdos_208.parts.ii := fun h1 h2 => h1 h2

end OMA.R_Erdos208_erdos_208_parts_ii_R2
