import FormalConjectures.ErdosProblems.«854»

/-!
# Erdős Problem 854 (ii): an integer core with `c = 1/m`

The target asks for a real `c > 0` with eventually `c · maxGap(n_k) ≤ #gapSet(n_k)`. `H2` is the integer
core with `c = 1/m`: a natural `m ≥ 1` with eventually `maxGap(n_k) ≤ m · #gapSet(n_k)`. `H1` is the bridge:
dividing by `m`.
-/

-- Credit: @dogaozden

namespace OMA.R_Erdos854_erdos_854_parts_ii_R2

open Filter Asymptotics

/-- Bridge: the integer bound `maxGap ≤ m · #gapSet` gives `(1/m) · maxGap ≤ #gapSet`. -/
def H1 : Prop :=
  (∃ m : ℕ, 0 < m ∧ ∀ᶠ k : ℕ in atTop,
      Erdos854.maxGap (Erdos854.kthPrimorial k) ≤ m * (Erdos854.gapSet (Erdos854.kthPrimorial k)).card) →
    ∃ c > (0 : ℝ), ∀ᶠ k : ℕ in atTop,
      c * (Erdos854.maxGap (Erdos854.kthPrimorial k) : ℝ) ≤ ((Erdos854.gapSet (Erdos854.kthPrimorial k)).card : ℝ)

/-- Integer core: some `m ≥ 1` with, eventually, `maxGap(n_k) ≤ m · #gapSet(n_k)`. -/
def H2 : Prop :=
  ∃ m : ℕ, 0 < m ∧ ∀ᶠ k : ℕ in atTop,
      Erdos854.maxGap (Erdos854.kthPrimorial k) ≤ m * (Erdos854.gapSet (Erdos854.kthPrimorial k)).card

theorem main : H1 → H2 → type_of% @Erdos854.erdos_854.parts.ii := fun h1 h2 => h1 h2

end OMA.R_Erdos854_erdos_854_parts_ii_R2
