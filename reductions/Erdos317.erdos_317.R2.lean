import FormalConjectures.ErdosProblems.«317»

/-!
# Erdős 317: a rational core with a natural constant

The target asks for a real `c > 0` such that for every `n ≥ 1` some signs `δ_k ∈ {-1,0,1}` give
`0 < |∑ δ_k/k| < c/2^n` over the reals. `H2` is the rational core: a natural constant `C` such that for every
`n ≥ 1` some such signs give `0 < |∑ δ_k/k|` and `2^n |∑ δ_k/k| < C`, computed in `ℚ`. `H1` is the bridge: cast to
`ℝ`, take `c = C + 1`, and divide by `2^n`.
-/

-- Credit: @dogaozden

namespace OMA.R_Erdos317_erdos_317_R2

open Filter Asymptotics

/-- Bridge: the rational core with natural constant `C` gives the real statement with `c = C + 1`. -/
def H1 : Prop :=
  (∃ C : ℕ, ∀ n ≥ 1, ∃ δ : Fin n → ℚ,
      Set.range δ ⊆ {-1, 0, 1} ∧
      0 < |∑ k, (δ k) / ((k : ℚ) + 1)| ∧ 2 ^ n * |∑ k, (δ k) / ((k : ℚ) + 1)| < C) →
    ∃ c > 0, ∀ n ≥ 1, ∃ δ : Fin n → ℚ,
      Set.range δ ⊆ {-1, 0, 1} ∧
      letI lhs : ℝ := |∑ k, (δ k) / (k + 1)|
      0 < lhs ∧ lhs < c / 2^n

/-- Rational core: natural `C`, and for each `n ≥ 1` signs with `0 < |∑ δ_k/k|` and `2^n |∑ δ_k/k| < C` in `ℚ`. -/
def H2 : Prop :=
  ∃ C : ℕ, ∀ n ≥ 1, ∃ δ : Fin n → ℚ,
      Set.range δ ⊆ {-1, 0, 1} ∧
      0 < |∑ k, (δ k) / ((k : ℚ) + 1)| ∧ 2 ^ n * |∑ k, (δ k) / ((k : ℚ) + 1)| < C

theorem main : H1 → H2 → type_of% @Erdos317.erdos_317 := fun h1 h2 => h1 h2

end OMA.R_Erdos317_erdos_317_R2
