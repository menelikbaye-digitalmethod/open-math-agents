import FormalConjectures.GreensOpenProblems.«69»

/-!
# Green 69: an integer core with `δ = 1/(a+1)` and `c = 1/(m+1)`

The target asks, for every `k` and `δ > 0`, for `c > 0` such that every `A` with at most `k` points on a line and at
least `δ|A|²` pairs with a third collinear point has a subset `S` on a cubic with `|S| ≥ c|A|`. `H2` is the integer
core: for all naturals `k, a` there is a natural `m` such that `|A|² ≤ (a+1)·#pairs` gives `S` with
`|A| ≤ (m+1)|S|`. `H1` is the bridge: every `δ > 0` exceeds some `1/(a+1)`, so `δ|A|² ≤ #pairs` gives
`|A|² ≤ (a+1)·#pairs`; then `c = 1/(m+1)`.
-/

-- Credit: @dogaozden

namespace OMA.R_Green69_green_69_R2

open Filter Asymptotics

/-- Bridge: the integer core at `δ = 1/(a+1)` gives the statement for every `δ > 0` with `c = 1/(m+1)`. -/
def H1 : Prop :=
  (∀ k a : ℕ, ∃ m : ℕ, ∀ A : Finset (ℝ × ℝ), Green69.AtMostOnLine k A →
      A.card ^ 2 ≤ (a + 1) * Green69.numPairsWithThird A →
        ∃ S ⊆ A, A.card ≤ (m + 1) * S.card ∧ Green69.OnCubic S) →
    ∀ k : ℕ, ∀ δ : ℝ, 0 < δ → ∃ c : ℝ, 0 < c ∧ ∀ A : Finset (ℝ × ℝ), Green69.AtMostOnLine k A →
      δ * (A.card : ℝ) ^ 2 ≤ Green69.numPairsWithThird A → ∃ S ⊆ A, c * A.card ≤ S.card ∧ Green69.OnCubic S

/-- Integer core: for naturals `k, a`, a natural `m` with `|A|² ≤ (a+1)#pairs ⇒ ∃ S ⊆ A` on a cubic, `|A| ≤ (m+1)|S|`. -/
def H2 : Prop :=
  ∀ k a : ℕ, ∃ m : ℕ, ∀ A : Finset (ℝ × ℝ), Green69.AtMostOnLine k A →
      A.card ^ 2 ≤ (a + 1) * Green69.numPairsWithThird A →
        ∃ S ⊆ A, A.card ≤ (m + 1) * S.card ∧ Green69.OnCubic S

theorem main : H1 → H2 → type_of% @Green69.green_69 := fun h1 h2 => h1 h2

end OMA.R_Green69_green_69_R2
