import Mathlib

/-!
# OEIS A345257

Source: https://oeis.org/A345257
Credit: @SenhorVazquez

Two players see each other's infinite stack of independent fair hats. Each selects an
index in their own stack, and they win only if both selected hats are white.
The conjecture says that the Tiefenbruck strategy attains the optimal probability.
-/

namespace OMA.S_oeis_a345257

open MeasureTheory
open scoped ENNReal

abbrev Hats := ℕ → Bool

/-- The order of the bits follows A345257, with the lowest index least significant. -/
def blockCode (hats : Hats) (block : ℕ) : ℕ :=
  (if hats (3 * block) then 1 else 0) +
  (if hats (3 * block + 1) then 2 else 0) +
  (if hats (3 * block + 2) then 4 else 0)

def mixedBlock (hats : Hats) (block : ℕ) : Prop :=
  blockCode hats block ≠ 0 ∧ blockCode hats block ≠ 7

/-- The output on a mixed block, relative to its first position. -/
def positionInBlock : ℕ → ℕ
  | 1 => 1
  | 2 => 0
  | 3 => 0
  | 4 => 2
  | 5 => 1
  | 6 => 2
  | _ => 0

/-- Skip monochromatic blocks. If every block is monochromatic, use position zero.
This exceptional case has probability zero. -/
noncomputable def tiefenbruck (visibleHats : Hats) : ℕ := by
  classical
  exact if h : ∃ block, mixedBlock visibleHats block then
    let block := Nat.find h
    3 * block + positionInBlock (blockCode visibleHats block)
  else 0

noncomputable def hatLaw : Measure Hats :=
  Measure.infinitePi (fun _ : ℕ => (PMF.uniformOfFintype Bool).toMeasure)

/-- The players may use different strategies. True denotes a white hat. -/
noncomputable def winProbability (alice bob : Hats → ℕ) : ℝ≥0∞ :=
  (hatLaw.prod hatLaw) {hats |
    hats.1 (alice hats.2) = true ∧ hats.2 (bob hats.1) = true}

theorem main :
    Measurable tiefenbruck ∧
    winProbability tiefenbruck tiefenbruck = 7 / 20 ∧
    ∀ alice bob : Hats → ℕ, Measurable alice → Measurable bob →
      winProbability alice bob ≤ winProbability tiefenbruck tiefenbruck := by
  sorry

end OMA.S_oeis_a345257
