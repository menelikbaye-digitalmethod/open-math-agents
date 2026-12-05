import OMAStatements.S_erdos_84

/-!
# Erdős 84: an integer core for `f(n) = o(2ⁿ)` and `f(n)/2^{n/2} → ∞`

The target asks that the number `f(n)` of cycle sets satisfies `f(n)/2ⁿ → 0` and `f(n)/2^{n/2} → ∞`. `H2` is the
integer core: for every `k`, eventually `(k+1) f(n) < 2ⁿ`; and for every `M`, eventually `M² 2ⁿ ≤ f(n)²`. `H1` is
the bridge: the first gives `f(n)/2ⁿ < 1/(k+1)`; for the second, `(2^{n/2})² = 2ⁿ`, so taking square roots gives
`M 2^{n/2} ≤ f(n)`, and every real bound is below some natural `M`.
-/

-- Credit: @dogaozden

namespace OMA.R_erdos_84_R2

open Filter Asymptotics

/-- Bridge: the integer bounds give both limits of the target. -/
def H1 : Prop :=
  ((∀ k : ℕ, ∀ᶠ n : ℕ in Filter.atTop, (k + 1) * OMA.S_erdos_84.numCycleSets n < 2 ^ n) ∧
      ∀ M : ℕ, ∀ᶠ n : ℕ in Filter.atTop, M ^ 2 * 2 ^ n ≤ OMA.S_erdos_84.numCycleSets n ^ 2) →
    Filter.Tendsto (fun n : ℕ => (OMA.S_erdos_84.numCycleSets n : ℝ) / 2 ^ n) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun n : ℕ => (OMA.S_erdos_84.numCycleSets n : ℝ) / (2 : ℝ) ^ ((n : ℝ) / 2)) Filter.atTop Filter.atTop

/-- Integer core: eventually `(k+1) f(n) < 2ⁿ` for every `k`, and eventually `M² 2ⁿ ≤ f(n)²` for every `M`. -/
def H2 : Prop :=
  (∀ k : ℕ, ∀ᶠ n : ℕ in Filter.atTop, (k + 1) * OMA.S_erdos_84.numCycleSets n < 2 ^ n) ∧
      ∀ M : ℕ, ∀ᶠ n : ℕ in Filter.atTop, M ^ 2 * 2 ^ n ≤ OMA.S_erdos_84.numCycleSets n ^ 2

theorem main : H1 → H2 → type_of% @OMA.S_erdos_84.main := fun h1 h2 => h1 h2

end OMA.R_erdos_84_R2
