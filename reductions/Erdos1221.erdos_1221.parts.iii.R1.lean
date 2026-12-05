import FormalConjectures.ErdosProblems.«1221»

-- Credit: @Oceanswave

open Filter

namespace OMA.R_Erdos1221_erdos_1221_parts_iii_R1

/-- Lossless `[0, 1)`-normalized span-ratio reduction of Erdős Problem #1221(iii):
reduces arbitrary sequences with injective fractional parts to injective sequences directly in
`[0, 1)` (using `Int.fract_fract`) and eliminates `ENNReal`, `Erdos1221.mu`, `maxSpan`,
`minSpan`, `⨅`, `⨆`, `limsup`, division in `ℝ≥0∞`, and `Filter.Eventually` into cross-multiplied
real span pairs `((r + M + 1 : ℕ) : ℝ) * rSpan a n r j ≤ (r : ℝ) * rSpan a n r i`. -/
def H1 : Prop :=
  (∀ M : ℕ, ∃ R : ℕ, 1 ≤ R ∧ ∀ r ≥ R,
      ∀ a : ℕ → ℝ, (∀ k, 0 ≤ a k ∧ a k < 1) → Function.Injective a →
        ∀ N : ℕ, ∃ n ≥ N, 1 ≤ n ∧ ∃ i j : Fin n,
          0 < Erdos1221.rSpan a n r i ∧
          ((r + M + 1 : ℕ) : ℝ) * Erdos1221.rSpan a n r j ≤ (r : ℝ) * Erdos1221.rSpan a n r i) →
  ∀ K : ℝ, ∀ᶠ r : ℕ in atTop, ENNReal.ofReal (1 + K / (r : ℝ)) < Erdos1221.mu r

/-- Cross-multiplied real `r`-span ratio witness for every injective sequence in `[0, 1)`. -/
def H2 : Prop :=
  ∀ M : ℕ, ∃ R : ℕ, 1 ≤ R ∧ ∀ r ≥ R,
    ∀ a : ℕ → ℝ, (∀ k, 0 ≤ a k ∧ a k < 1) → Function.Injective a →
      ∀ N : ℕ, ∃ n ≥ N, 1 ≤ n ∧ ∃ i j : Fin n,
        0 < Erdos1221.rSpan a n r i ∧
        ((r + M + 1 : ℕ) : ℝ) * Erdos1221.rSpan a n r j ≤ (r : ℝ) * Erdos1221.rSpan a n r i

theorem main : H1 → H2 → type_of% @Erdos1221.erdos_1221.parts.iii :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos1221_erdos_1221_parts_iii_R1
