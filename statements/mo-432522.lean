import Mathlib

/-!
# Continuity of Wiener measure on open balls

Source: https://mathoverflow.net/questions/432522
Credit: @Aryan-Poonacha

The question: let mu be the Wiener measure on C_0[0, T], the space of continuous functions
starting at 0, under the sup norm; B_r(x) is the open ball of radius r around x. The ask stated
here, quoted: `Is it true that the function $r \mapsto \mu(B_r(x))$ is continuous in $r$ for all
$x \in C_0 [0, T]$?`
Answer stated here: yes.
Ask left out: `Might it even be differentiable?`

There was no posted answer on 2026-11-29 UTC.
The comments were read on 2026-11-29. No comment gives this answer or its argument.
The affirmative answer and the proof are this submission's own.

Reading choices:
* T is positive. `Path T` is C_0[0, T] with the sup metric; its measurable sets are the Borel sets.
* Mathlib has no Wiener measure. Here mu is any Borel probability measure on C_0[0, T] with the two
  properties that characterise Wiener measure: for s <= t the increment w(t) - w(s) is Gaussian
  with mean 0 and variance t - s, and for every time s the path up to time s is independent of the
  path of later increments t -> w(t) - w(s). Wiener measure has both properties (independent
  Gaussian increments), so `main` covers it.
* The radius r ranges over all real numbers; the ball is empty for r <= 0. The measure of a ball
  is an extended nonnegative real, at most 1.
-/

namespace OMA.S_mo_432522

open MeasureTheory

/-- Spaces of real continuous functions carry their Borel measurable sets. -/
instance instMeasurableSpace (A : Type*) [TopologicalSpace A] : MeasurableSpace C(A, ℝ) := borel _

instance instBorelSpace (A : Type*) [TopologicalSpace A] : BorelSpace C(A, ℝ) := ⟨rfl⟩

/-- `C_0[0, T]`: the continuous real functions on `[0, T]` that vanish at `0`. -/
abbrev Path (T : ℝ) : Type :=
  {w : C(Set.Icc (0 : ℝ) T, ℝ) // ∀ t : Set.Icc (0 : ℝ) T, (t : ℝ) = 0 → w t = 0}

/-- The path up to time `s`. -/
def past {T : ℝ} (s : Set.Icc (0 : ℝ) T) (w : C(Set.Icc (0 : ℝ) T, ℝ)) : C(Set.Iic s, ℝ) :=
  ⟨fun t => w t.1, by fun_prop⟩

/-- The path of increments after time `s`: `t ↦ w t - w s` for `t ≥ s`. -/
def future {T : ℝ} (s : Set.Icc (0 : ℝ) T) (w : C(Set.Icc (0 : ℝ) T, ℝ)) : C(Set.Ici s, ℝ) :=
  ⟨fun t => w t.1 - w s, by fun_prop⟩

theorem main : ∀ (T : ℝ), 0 < T → ∀ μ : Measure (Path T), IsProbabilityMeasure μ →
    (∀ s t : Set.Icc (0 : ℝ) T, s ≤ t →
      Measure.map (fun w : Path T => w.1 t - w.1 s) μ =
        ProbabilityTheory.gaussianReal 0 (Real.toNNReal ((t : ℝ) - (s : ℝ)))) →
    (∀ s : Set.Icc (0 : ℝ) T,
      ProbabilityTheory.IndepFun (fun w : Path T => past s w.1) (fun w : Path T => future s w.1)
        μ) →
    ∀ x : Path T, Continuous fun r : ℝ => μ (Metric.ball x r) := by
  sorry

end OMA.S_mo_432522
