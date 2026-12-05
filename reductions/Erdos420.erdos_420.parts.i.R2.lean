import FormalConjectures.ErdosProblems.«420»

/-!
# Erdős Problem 420(i): an integer core for `F((log n)^C, n) → ∞` for all large `C`

`F f n = τ((n + ⌊f n⌋)!) / τ(n!)`. The target asks that for all sufficiently large real `C`,
`F((log n)^C, n) → ∞`. `H2` is the integer core with the binary logarithm: some natural `C₀`
has `M · τ(n!) ≤ τ((n + (Nat.log 2 n)^C₀)!)` for all large `n`, for every `M`.
`H1` is the bridge: for real `C ≥ 2 C₀` and `n ≥ 8`, `(Nat.log 2 n)^C₀ ≤ (log n)^(2C₀) ≤ (log n)^C`,
so `⌊(log n)^C⌋ ≥ (Nat.log 2 n)^C₀`, and `τ(m!)` is monotone in `m` because `m! ∣ m'!`.
-/

-- Credit: @dogaozden

open Filter
open scoped ArithmeticFunction.sigma

namespace OMA.R_Erdos420_erdos_420_parts_i_R2

/-- Bridge: the `Nat.log 2` integer growth core gives the real statement for all large `C`. -/
def H1 : Prop :=
  (∃ C₀ : ℕ, ∀ M : ℕ, ∃ N : ℕ, ∀ n ≥ N,
      M * σ 0 n.factorial ≤ σ 0 (n + (Nat.log 2 n) ^ C₀).factorial) →
    ∀ᶠ C : ℝ in atTop, Tendsto (Erdos420.F fun m ↦ Real.log m ^ C) atTop atTop

/-- Integer core: `τ((n + (log₂ n)^C₀)!) ≥ M τ(n!)` eventually, for every `M`. -/
def H2 : Prop :=
  ∃ C₀ : ℕ, ∀ M : ℕ, ∃ N : ℕ, ∀ n ≥ N,
    M * σ 0 n.factorial ≤ σ 0 (n + (Nat.log 2 n) ^ C₀).factorial

theorem main : H1 → H2 → type_of% @Erdos420.erdos_420.parts.i := fun h1 h2 => h1 h2

end OMA.R_Erdos420_erdos_420_parts_i_R2
