import Mathlib

/-!
# Uniform limits of volume-preserving embeddings

Source: https://mathoverflow.net/questions/457124

The question asks whether preservation of Lebesgue measures of images survives
a uniform limit on the open Euclidean unit ball. We give the negative answer
as the existence of a counterexample. In the plane one can collapse an
annulus to a circle, straighten the pushed-forward area by Oxtoby–Ulam, and
correct smooth approximations by the small-volume-transport theorem of Oh.

Coordinates carry product Lebesgue measure. The squared coordinate sum
specifies the Euclidean ball. Uniform convergence and differentiability agree
for all norms on each fixed finite-dimensional coordinate space. Completed
Lebesgue measurability is expressed by `NullMeasurableSet`.
-/
namespace OMA.S_mo_457124

open MeasureTheory Set Filter

abbrev Space (n : ℕ) := Fin n → ℝ

def unitBall (n : ℕ) : Set (Space n) := {x | ∑ i, (x i)^2 < 1}

def PreservesImageVolume {n : ℕ} (f : Space n → Space n) : Prop :=
  ∀ A : Set (Space n), A ⊆ unitBall n → NullMeasurableSet A volume →
    NullMeasurableSet (f '' A) volume ∧ volume (f '' A) = volume A

theorem main : ∃ (n : ℕ), 0 < n ∧ ∃ (u : ℕ → Space n → Space n) (f : Space n → Space n),
    (∀ k, Set.InjOn (u k) (unitBall n) ∧ DifferentiableOn ℝ (u k) (unitBall n) ∧
      PreservesImageVolume (u k)) ∧
    TendstoUniformlyOn u f atTop (unitBall n) ∧ ¬ PreservesImageVolume f := by
  sorry

end OMA.S_mo_457124
