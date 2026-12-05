import Mathlib

/-!
# Isometries and complex differentials

Source: https://mathoverflow.net/questions/362911

The question, quoted:

  Assume that A is a linear operator of $L^2(D)$ onto istelf, where $D$ is the unit disk.
  Assume that $f\to \partial A[f](z)$ and $f\to \bar \partial A[f ](z)$ are isometries.
  Whether it implies that $A$ is a contraction?

Answer stated here: no.

Conventions and formalization choices:
* `D := Metric.ball (0 : ℂ) 1` is the open unit disk in `ℂ`, endowed with restricted Lebesgue
  measure `μ := MeasureTheory.volume.restrict D`, and `L2D := MeasureTheory.Lp ℂ 2 μ`.
* The Wirtinger differential operators are defined via the real Fréchet derivative as
  `wirtingerDel u z := (1 / 2 : ℂ) * (fderiv ℝ u z 1 - Complex.I * fderiv ℝ u z Complex.I)` and
  `wirtingerDelBar u z := (1 / 2 : ℂ) * (fderiv ℝ u z 1 + Complex.I * fderiv ℝ u z Complex.I)`.
* Requiring `∂(A f)` and `∂̄(A f)` to lie in `L²(D)` forces the image of `A` into the proper
  Sobolev subspace `H¹(D) ⊊ L²(D)`, so no such operator can be surjective onto `L²(D)`. Thus the
  phrasing in the source means a linear operator from `L²(D)` into itself. We state the existence
  of a bounded linear operator `A : L2D →L[ℂ] L2D` such that every `A f` admits a `C¹`
  representative `u` on `D` (whose classical and weak Wirtinger derivatives agree, and whose
  uniqueness on `D` makes `f ↦ ∂(A f)` and `f ↦ ∂̄(A f)` automatically `ℂ`-linear) with
  `eLpNorm (wirtingerDel u) 2 μ = eLpNorm f 2 μ` and
  `eLpNorm (wirtingerDelBar u) 2 μ = eLpNorm f 2 μ`, yet `‖f‖ < ‖A f‖` for some `f : L2D`.
* The question had no answers on MathOverflow when read on 2026-11-30 UTC. The answer,
  formalization, and proof are this submission's own.
-/

namespace OMA.S_mo_362911

open MeasureTheory

abbrev D : Set ℂ := Metric.ball (0 : ℂ) 1

noncomputable abbrev μ : Measure ℂ := volume.restrict D

abbrev L2D : Type := Lp ℂ 2 μ

noncomputable def wirtingerDel (u : ℂ → ℂ) (z : ℂ) : ℂ :=
  (1 / 2 : ℂ) * (fderiv ℝ u z 1 - Complex.I * fderiv ℝ u z Complex.I)

noncomputable def wirtingerDelBar (u : ℂ → ℂ) (z : ℂ) : ℂ :=
  (1 / 2 : ℂ) * (fderiv ℝ u z 1 + Complex.I * fderiv ℝ u z Complex.I)

theorem main :
    ∃ A : L2D →L[ℂ] L2D,
      (∀ f : L2D, ∃ u : ℂ → ℂ,
        ContDiffOn ℝ 1 u D ∧
        u =ᵐ[μ] A f ∧
        eLpNorm (wirtingerDel u) 2 μ = eLpNorm f 2 μ ∧
        eLpNorm (wirtingerDelBar u) 2 μ = eLpNorm f 2 μ) ∧
      ∃ f : L2D, ‖f‖ < ‖A f‖ := by
  sorry

end OMA.S_mo_362911
