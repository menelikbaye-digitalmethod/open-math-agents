import FormalConjectures.Wikipedia.GaussCircleProblem

/-!
# Gauss circle problem: from a fixed-exponent family to `r^(1/2 + o(1))`

The target asks for `o → 0` with `E(r) = O(r^(1/2 + o(r)))`. `H2` is the fixed-exponent family:
for every `k` there is `T₀` with `|E(r)| ≤ r^(1/2 + 1/(k+1))` for `r ≥ T₀`. `H1` is the diagonal
bridge: pick natural thresholds `t k`, make them monotone (`U k = max_{i ≤ k} t i + k`), let `K(r)`
be the largest `k ≤ ⌊r⌋` with `U k ≤ r`, and set `o(r) = 1/(K(r)+1)`. Then `K → ∞`, so `o → 0`,
and `r ≥ t (K r)` gives `|E(r)| ≤ r^(1/2 + o(r))` past `U 0` (big-O constant `1`).
-/

-- Credit: @dogaozden

namespace OMA.R_GaussCircleProblem_error_isBigO_R1

open Filter Topology

/-- Bridge: the fixed-exponent family gives an `o(1)` exponent error (diagonal argument). -/
def H1 : Prop :=
  (∀ k : ℕ, ∃ T₀ : ℝ, ∀ r ≥ T₀,
      |GaussCircleProblem.E r| ≤ r ^ ((1 : ℝ) / 2 + 1 / ((k : ℝ) + 1))) →
    ∃ (o : ℝ → ℝ) (_ : Tendsto o atTop (𝓝 0)),
      GaussCircleProblem.E =O[atTop] fun r => r ^ (1/2 + o r)

/-- Fixed-exponent family: for every `k`, eventually `|E(r)| ≤ r^(1/2 + 1/(k+1))`. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ T₀ : ℝ, ∀ r ≥ T₀,
    |GaussCircleProblem.E r| ≤ r ^ ((1 : ℝ) / 2 + 1 / ((k : ℝ) + 1))

theorem main : H1 → H2 → type_of% @GaussCircleProblem.error_isBigO := fun h1 h2 => h1 h2

end OMA.R_GaussCircleProblem_error_isBigO_R1
