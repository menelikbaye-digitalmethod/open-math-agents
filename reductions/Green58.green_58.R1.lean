import FormalConjectures.GreensOpenProblems.«58»

/-!
# Green's problem 58: an integer core for the density hypotheses `N^0.49 ≤ |A|`

The hypotheses `N^0.49 ≤ |A|` and `N^0.49 ≤ |B|` use a real power. `H2` is the integer core with
the hypotheses `N^49 ≤ |A|^100` and `N^49 ≤ |B|^100` (natural powers only). `H1` is the bridge:
raising `N^0.49 ≤ |A|` to the 100th power gives `N^49 ≤ |A|^100`, since `(N^0.49)^100 = N^49`.
-/

-- Credit: @dogaozden

namespace OMA.R_Green58_green_58_R1

open scoped Pointwise

/-- Bridge: the statement with integer hypotheses gives the statement with real-power hypotheses. -/
def H1 : Prop :=
  (∀ᶠ (N : ℕ) in Filter.atTop, ∀ᵉ (A ⊆ Finset.Icc 1 N) (B ⊆ Finset.Icc 1 N),
      N ^ 49 ≤ A.card ^ 100 → N ^ 49 ≤ B.card ^ 100 → ∃ m ∈ (A + B), m.Composite) →
    ∀ᶠ (N : ℕ) in Filter.atTop, ∀ᵉ (A ⊆ Finset.Icc 1 N) (B ⊆ Finset.Icc 1 N),
      (N : ℝ) ^ (0.49 : ℝ) ≤ (A.card : ℝ) →
      (N : ℝ) ^ (0.49 : ℝ) ≤ (B.card : ℝ) →
      ∃ m ∈ (A + B), m.Composite

/-- Integer core: eventually, `A, B ⊆ [1, N]` with `N^49 ≤ |A|^100, |B|^100` give a composite in `A + B`. -/
def H2 : Prop :=
  ∀ᶠ (N : ℕ) in Filter.atTop, ∀ᵉ (A ⊆ Finset.Icc 1 N) (B ⊆ Finset.Icc 1 N),
    N ^ 49 ≤ A.card ^ 100 → N ^ 49 ≤ B.card ^ 100 → ∃ m ∈ (A + B), m.Composite

theorem main : H1 → H2 → type_of% @Green58.green_58 := fun h1 h2 => h1 h2

end OMA.R_Green58_green_58_R1
