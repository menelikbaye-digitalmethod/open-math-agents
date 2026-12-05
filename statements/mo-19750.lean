import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic

/-! An exact finite-block criterion for a one-block factor of a discrete
process to be Markov. Each coarse cylinder probability is obtained by
summing the fine cylinder probabilities over its lifts. The criterion
uses all history lengths and does not assume that the fine process is Markov.

Source: https://mathoverflow.net/questions/19750
-/

namespace OMA.S_mo_19750

open MeasureTheory
open scoped ENNReal

def blockEvent {Ω S : Type} {n : ℕ} (Y : ℕ → Ω → S) (s : ℕ)
    (w : Fin n → S) : Set Ω := {x | ∀ i, Y (s + i.val) x = w i}

def blockProb {Ω S : Type} [MeasurableSpace Ω] {n : ℕ}
    (μ : Measure Ω) (Y : ℕ → Ω → S) (s : ℕ) (w : Fin n → S) : ℝ≥0∞ :=
  μ (blockEvent Y s w)

/-- The ordinary one-step Markov property written without dividing by a
possibly zero cylinder probability. -/
def isMarkov {Ω S : Type} [MeasurableSpace Ω] (μ : Measure Ω) (Y : ℕ → Ω → S) : Prop :=
  ∀ (s n : ℕ) (w : Fin (n + 1) → S) (z : S),
    blockProb μ Y s (Fin.snoc w z) * blockProb μ Y (s + n) ![w (Fin.last n)] =
      blockProb μ Y s w * blockProb μ Y (s + n) ![w (Fin.last n), z]

noncomputable def liftedProb {Ω S T : Type} [MeasurableSpace Ω] {n : ℕ}
    (μ : Measure Ω) (Y : ℕ → Ω → S) (π : S → T) (s : ℕ) (w : Fin n → T) : ℝ≥0∞ :=
  ∑' v : {v : Fin n → S // ∀ i, π (v i) = w i}, blockProb μ Y s v.val

theorem main :
    ∀ (Ω S T : Type) [MeasurableSpace Ω] [Countable S] [MeasurableSpace S]
      [MeasurableSingletonClass S] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (Y : ℕ → Ω → S) (π : S → T), (∀ n, Measurable (Y n)) →
    let Z := fun n x => π (Y n x)
    (∀ (s n : ℕ) (w : Fin n → T), blockProb μ Z s w = liftedProb μ Y π s w) ∧
    (isMarkov μ Z ↔
      ∀ (s n : ℕ) (w : Fin (n + 1) → T) (z : T),
        liftedProb μ Y π s (Fin.snoc w z) *
            liftedProb μ Y π (s + n) ![w (Fin.last n)] =
          liftedProb μ Y π s w * liftedProb μ Y π (s + n) ![w (Fin.last n), z]) := by sorry

end OMA.S_mo_19750
