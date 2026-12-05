import FormalConjectures.ErdosProblems.«59»

/-!
# Erdős Problem 59 (big-O form): an integer core with a natural constant

The target asks, for every non-acyclic `H`, for a real `C > 0` with eventually
`numFree H n ≤ 2 ^ (C · ex(n, H))` (real power). `H2` is the integer core, keeping every hypothesis:
a natural `C ≥ 1` with eventually `numFree H n ≤ 2 ^ (C · ex(n, H))` (natural power). `H1` is the bridge:
cast the constant to `ℝ` and identify the real power of `2` at a natural exponent with the natural power.
-/

-- Credit: @dogaozden

namespace OMA.R_Erdos59_erdos_59_variants_big_o_R2

open Filter Asymptotics

/-- Bridge: a natural-constant bound `numFree H n ≤ 2 ^ (C ex(n,H))` gives the real-constant statement. -/
def H1 : Prop :=
  (∀ (k : ℕ) (H : SimpleGraph (Fin k)), ¬ H.IsAcyclic →
      ∃ C : ℕ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
        Erdos59.numFree H n ≤ 2 ^ (C * SimpleGraph.extremalNumber n H)) →
    ∀ (k : ℕ) (H : SimpleGraph (Fin k)), ¬ H.IsAcyclic →
      ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
        (Erdos59.numFree H n : ℝ) ≤ (2 : ℝ) ^ (C * (SimpleGraph.extremalNumber n H : ℝ))

/-- Integer core: for every non-acyclic `H`, a natural `C ≥ 1` with eventually `numFree H n ≤ 2 ^ (C ex(n,H))`. -/
def H2 : Prop :=
  ∀ (k : ℕ) (H : SimpleGraph (Fin k)), ¬ H.IsAcyclic →
      ∃ C : ℕ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
        Erdos59.numFree H n ≤ 2 ^ (C * SimpleGraph.extremalNumber n H)

theorem main : H1 → H2 → type_of% @Erdos59.erdos_59.variants.big_o := fun h1 h2 => h1 h2

end OMA.R_Erdos59_erdos_59_variants_big_o_R2
