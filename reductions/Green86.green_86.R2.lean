import FormalConjectures.GreensOpenProblems.«86»

/-!
# Green's problem 86: an integer-exponent core

`green_86` asks, for every real `c > 0`, for a dilation `θ` such that no interval of length
`1/|A|` holds more than `|A|^c` of the points `θ a mod 1`. The integer core `H2` replaces the real
exponent by `1/j` for natural `j ≥ 1`, stated without real powers as `(count)^j ≤ |A|`.
`H1` is the bridge: for `c > 0` take `j` with `1/j ≤ c`; then `count ≤ |A|^(1/j) ≤ |A|^c`
because `|A| ≥ 1`.
-/

-- Credit: @dogaozden

namespace OMA.R_Green86_green_86_R2

open Finset

/-- Integer core: for every `j ≥ 1`, all large sets `A` have a dilation `θ` such that every
interval of length `1/|A|` holds at most `|A|^(1/j)` points, stated as `(count)^j ≤ |A|`. -/
def H2 : Prop :=
  ∀ j : ℕ, 0 < j → ∃ n₀ : ℕ, ∀ A : Finset ℤ, n₀ ≤ #A →
    ∃ θ : ℝ, ∀ t : ℝ, Green86.numInInterval A θ t ^ j ≤ #A

/-- Bridge: the integer-exponent core implies the statement for every real exponent `c > 0`. -/
def H1 : Prop :=
  (∀ j : ℕ, 0 < j → ∃ n₀ : ℕ, ∀ A : Finset ℤ, n₀ ≤ #A →
    ∃ θ : ℝ, ∀ t : ℝ, Green86.numInInterval A θ t ^ j ≤ #A) →
  ∀ c : ℝ, 0 < c → ∃ n₀ : ℕ, ∀ A : Finset ℤ, n₀ ≤ #A →
    ∃ θ : ℝ, ∀ t : ℝ, (Green86.numInInterval A θ t : ℝ) ≤ (#A : ℝ) ^ c

theorem main : H1 → H2 → type_of% @Green86.green_86 := fun h1 h2 => h1 h2

end OMA.R_Green86_green_86_R2
