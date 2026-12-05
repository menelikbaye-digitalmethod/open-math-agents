import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.Calculus.ContDiff.Defs

/-!
# SPDE Renormalization

Source: https://mathoverflow.net/questions/478744 (mathex).
Credit: @Zhengyan-Guo

The question asks how to interpret the mild equation at fixed positive
regularization scale. Work pathwise and write X for the spatially mollified
stochastic convolution at that scale. The identity uses only its realized
values. The source denotes both Wick powers by Y in one display. We use its
stated densities for the square and the cube. In the split equation, the
Hermite translation formula gives a coefficient of 3 on each mixed term.
See Hairer, Singular stochastic PDEs, §3.1, after (9).

The hypothesis is the Duhamel form of this corrected remainder equation on
the interval ending at r. The two conclusions give the recombined equation
at each point and its action on each smooth periodic test function. The
integrability hypotheses make the spatial pairings and Fubini step meaningful.
The source gives no regularity class for h. We specify its heat evolution
at r by duality on smooth tests, which also allows distributional initial data
whenever the evolved datum has an integrable representative.
-/

namespace OMA.S_mo_478744

open MeasureTheory
open scoped BigOperators ContDiff

abbrev Space (d : ℕ) := Fin d → UnitAddCircle

def project {d : ℕ} (y : Fin d → ℝ) : Space d :=
  fun i => (y i : UnitAddCircle)

/-- The heat semigroup for the Laplacian on the unit flat torus, obtained by
integrating the periodic lift against the Euclidean heat kernel. -/
noncomputable def heat {d : ℕ} (t : ℝ) (f : Space d → ℝ) (x : Space d) : ℝ :=
  if t ≤ 0 then f x else
    ∫ y : Fin d → ℝ,
      (∏ i, Real.exp (-(y i ^ 2) / (4 * t)) / Real.sqrt (4 * Real.pi * t)) *
        f (x - project y)

noncomputable def pairing {d : ℕ} (f g : Space d → ℝ) : ℝ :=
  ∫ x, f x * g x

def SmoothTest {d : ℕ} (g : Space d → ℝ) : Prop :=
  ContDiff ℝ ∞ (fun y : Fin d → ℝ => g (project y))

/-- H represents P_r h if its action on g is the action of h on P_r g.
For a function datum h₀ the functional h is pairing h₀. Only values on
smooth tests are used. -/
def RepresentsHeatData {d : ℕ} (r : ℝ) (h : (Space d → ℝ) → ℝ)
    (H : Space d → ℝ) : Prop :=
  Integrable H ∧ ∀ g : Space d → ℝ, SmoothTest g → pairing H g = h (heat r g)

def wickSquare (z c : ℝ) : ℝ := z ^ 2 - c

def wickCube (z c : ℝ) : ℝ := z ^ 3 - 3 * c * z

def splitCubic (v z c : ℝ) : ℝ :=
  v ^ 3 + 3 * v ^ 2 * z + 3 * v * wickSquare z c + wickCube z c

theorem main :
    ∀ (d : ℕ) (r : ℝ), 0 ≤ r →
    ∀ (h : (Space d → ℝ) → ℝ) (H : Space d → ℝ)
      (u X : ℝ → Space d → ℝ) (c : ℝ → ℝ),
      let φ := fun t x => u t x + X t x
      let F := fun t x => wickCube (φ t x) (c t)
      RepresentsHeatData r h H → Integrable (X r) →
      IntegrableOn (fun z : ℝ × Space d => F z.1 z.2)
        (Set.Ioc 0 r ×ˢ Set.univ) →
      (∀ x, u r x = H x -
        ∫ q in Set.Ioc 0 r,
          heat (r - q) (fun y => splitCubic (u q y) (X q y) (c q)) x) →
      (∀ x, φ r x = H x -
        (∫ q in Set.Ioc 0 r, heat (r - q) (F q) x) + X r x) ∧
      (∀ g : Space d → ℝ, SmoothTest g →
        pairing (φ r) g = h (heat r g) -
          (∫ q in Set.Ioc 0 r, pairing (F q) (heat (r - q) g)) +
          pairing (X r) g) := by
  sorry

end OMA.S_mo_478744
