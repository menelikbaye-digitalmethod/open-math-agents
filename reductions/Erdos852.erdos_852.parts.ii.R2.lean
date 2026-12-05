import FormalConjectures.ErdosProblems.«852»

/-!
# Erdős 852 (ii): an integer core with binary logarithms

The target says that for every `ε > 0` and all large real `x`, every run of `H` distinct prime
gaps starting below `x` has `H ≤ ε log x`. `H2` is the integer core: for every `j ≥ 1` there is
`X` such that for every integer `x ≥ X`, every distinct-gap run starting below `x` has
`j * H ≤ log₂ x` (`log₂ = Nat.log 2`). `H1` is the bridge: round a real `x` up to `⌈x⌉₊`,
use `2^(log₂ m) ≤ m ≤ 2x` and `log 2 > 1/2` to get `log₂ ⌈x⌉₊ ≤ 4 log x` for `x ≥ 3`,
and take `j > 4/ε`.
-/

-- Credit: @dogaozden

namespace OMA.R_Erdos852_erdos_852_parts_ii_R2

/-- Bridge: the integer binary-logarithm core gives the real `ε log x` bound. -/
def H1 : Prop :=
  (∀ j : ℕ, 1 ≤ j → ∃ X : ℕ, ∀ x : ℕ, X ≤ x → ∀ n : ℕ, n < x → ∀ H : ℕ,
      Erdos852.DistinctGapRun n H → j * H ≤ Nat.log 2 x) →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ x : ℝ in Filter.atTop,
      ∀ n : ℕ, (n : ℝ) < x → ∀ H : ℕ, Erdos852.DistinctGapRun n H → (H : ℝ) ≤ ε * Real.log x

/-- Integer core: for every `j ≥ 1`, eventually every distinct-gap run starting below `x` has
`j * H ≤ log₂ x`. -/
def H2 : Prop :=
  ∀ j : ℕ, 1 ≤ j → ∃ X : ℕ, ∀ x : ℕ, X ≤ x → ∀ n : ℕ, n < x → ∀ H : ℕ,
    Erdos852.DistinctGapRun n H → j * H ≤ Nat.log 2 x

theorem main : H1 → H2 → type_of% @Erdos852.erdos_852.parts.ii := fun h1 h2 => h1 h2

end OMA.R_Erdos852_erdos_852_parts_ii_R2
