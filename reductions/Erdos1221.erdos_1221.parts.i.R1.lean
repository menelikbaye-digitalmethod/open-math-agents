import FormalConjectures.ErdosProblems.«1221»

-- Credit: @Oceanswave

open Filter

namespace OMA.R_Erdos1221_erdos_1221_parts_i_R1

/-- Lossless `[0, 1)`-normalized span reduction of Erdős Problem #1221(i):
reduces arbitrary sequences with injective fractional parts to injective sequences directly in
`[0, 1)` (using `Int.fract_fract`) and eliminates `ENNReal`, `bigLambda`, `⨅`, `⨆`, `limsup`,
`maxSpan`, and `Filter.Eventually` via explicit frequently-attained `r`-span witnesses
`((r + M + 1 : ℕ) : ℝ) ≤ (n : ℝ) * Erdos1221.rSpan a n r i`. -/
def H1 : Prop :=
  (∀ M : ℕ, ∃ R : ℕ, ∀ r ≥ R,
      ∀ a : ℕ → ℝ, (∀ k, 0 ≤ a k ∧ a k < 1) → Function.Injective a →
        ∀ N : ℕ, ∃ n ≥ N, ∃ i : Fin n,
          ((r + M + 1 : ℕ) : ℝ) ≤ (n : ℝ) * Erdos1221.rSpan a n r i) →
  ∀ K : ℝ, ∀ᶠ r : ℕ in atTop, ENNReal.ofReal ((r : ℝ) + K) < Erdos1221.bigLambda r

/-- Direct real `r`-span lower bound for every injective sequence in `[0, 1)`. -/
def H2 : Prop :=
  ∀ M : ℕ, ∃ R : ℕ, ∀ r ≥ R,
    ∀ a : ℕ → ℝ, (∀ k, 0 ≤ a k ∧ a k < 1) → Function.Injective a →
      ∀ N : ℕ, ∃ n ≥ N, ∃ i : Fin n,
        ((r + M + 1 : ℕ) : ℝ) ≤ (n : ℝ) * Erdos1221.rSpan a n r i

theorem main : H1 → H2 → type_of% @Erdos1221.erdos_1221.parts.i :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos1221_erdos_1221_parts_i_R1
