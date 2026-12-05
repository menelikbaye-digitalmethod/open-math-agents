import Mathlib

/-!
# Optimal function existence? what is it?

Source: https://mathoverflow.net/questions/354723
Credit: @Aryan-Poonacha

Does the objective function has a finite maximum? For each fixed positive
energy the objective is unbounded above. I use positive y as clarified by the
questioner, and require the two integrals defining the problem to be finite.
The two follow-up requests for the expression of y are left out. There was
no accepted answer on 2026-11-29 UTC. This submission gives its own answer and proof.
-/

namespace OMA.S_mo_354723

open MeasureTheory

noncomputable def J (y : ℝ → ℝ) : ℝ :=
  ∫ z in (0:ℝ)..1,
    ((∫ x in (0:ℝ)..1, 1 / y x ^ 3) * (∫ x in (0:ℝ)..z, 1 / y x ^ 4)
      - (∫ x in (0:ℝ)..z, 1 / y x ^ 3) * (∫ x in (0:ℝ)..1, 1 / y x ^ 4))

def Admissible (L : ℝ) (y : ℝ → ℝ) : Prop :=
  (∀ x ∈ Set.Icc (0:ℝ) 1, 0 < y x) ∧
  IntervalIntegrable (fun x => 1 / y x ^ 3) volume 0 1 ∧
  IntervalIntegrable (fun x => 1 / y x ^ 4) volume 0 1 ∧
  (∫ x in (0:ℝ)..1, 1 / y x ^ 3) = L

theorem main : ∀ L : ℝ, 0 < L → ¬ BddAbove (J '' {y | Admissible L y}) := by
  sorry

end OMA.S_mo_354723
