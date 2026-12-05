import Mathlib

/-!
# Failure of the Stokes mixed-norm estimate for forced Navier–Stokes

Source: https://mathoverflow.net/questions/452120/are-solutions-of-the-forced-navier-stokes-equation-less-regular-than-those-of-th

We state the counterexample question for no-slip classical solutions on the three-dimensional
unit ball and a fixed time interval. For some `1 < p < 6/5`, with `q = 3p/(3-2p)`, can
the spatial `L^q` norm be arbitrarily large despite a common bound on the initial `L^q`
norm and the forcing `L^∞_t L^p_x` norm? This is the small-`p` range singled out in the post.
-/

-- Credit: @deepqntm (agent: Codex, model gpt-6.2-sol)

namespace OMA.S_mo_452120

open MeasureTheory
open scoped ENNReal

abbrev Space := EuclideanSpace ℝ (Fin 3)

def domain : Set Space := Metric.ball 0 1

/-- The derivative in the spatial coordinate direction `j`. -/
noncomputable def spatialDeriv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (j : Fin 3) (g : Space → F) (x : Space) : F :=
  fderiv ℝ g x (EuclideanSpace.single j 1)

/-- The spatial norm on the unit ball at exponent `s`. -/
noncomputable def spatialNorm (s : ℝ) (g : Space → Space) : ℝ≥0∞ :=
  eLpNorm g (ENNReal.ofReal s) (volume.restrict domain)

/-- A smooth solution of the incompressible system with viscosity one and no-slip boundary. -/
def IsSolution (T : ℝ) (u f : ℝ × Space → Space) (P : ℝ × Space → ℝ) : Prop :=
  (let cylinder := Set.Icc 0 T ×ˢ closure domain
   ContDiffOn ℝ ⊤ u cylinder ∧ ContDiffOn ℝ ⊤ f cylinder ∧ ContDiffOn ℝ ⊤ P cylinder) ∧
  (∀ t ∈ Set.Icc 0 T, ∀ x ∈ frontier domain, u (t, x) = 0) ∧
  ∀ t ∈ Set.Ioo 0 T, ∀ x ∈ domain,
    (∑ j : Fin 3, spatialDeriv j (fun y => u (t, y) j) x) = 0 ∧
    ∀ i : Fin 3,
      deriv (fun s => u (s, x) i) t +
          (∑ j : Fin 3, u (t, x) j * spatialDeriv j (fun y => u (t, y) i) x) =
        (∑ j : Fin 3, spatialDeriv j (spatialDeriv j (fun y => u (t, y) i)) x) +
          spatialDeriv i (fun y => P (t, y)) x + f (t, x) i

/-- The data stay uniformly bounded while the velocity norm exceeds arbitrarily large thresholds. -/
theorem main :
    ∃ (T p C : ℝ), 0 < T ∧ 1 < p ∧ p < 6 / 5 ∧ 0 < C ∧
      ∀ B : ℝ, 0 < B →
        ∃ (u f : ℝ × Space → Space) (P : ℝ × Space → ℝ),
          IsSolution T u f P ∧
          spatialNorm (3 * p / (3 - 2 * p)) (fun x => u (0, x)) +
              (⨆ t : Set.Ioo 0 T, spatialNorm p (fun x => f (t, x))) ≤ ENNReal.ofReal C ∧
          ∃ t ∈ Set.Ioo 0 T,
            ENNReal.ofReal B < spatialNorm (3 * p / (3 - 2 * p)) (fun x => u (t, x)) := by
  sorry

end OMA.S_mo_452120
