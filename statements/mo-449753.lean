import Mathlib

/-!
# Compact embedding for the space H¹(0, +∞)

Source: https://mathoverflow.net/questions/449753

The question asks for a function space into which H¹ of the positive half-line is
compactly embedded. The theorem asserts that a weighted space of continuous
functions with the supremum norm gives such an embedding.

Formalization notes:
* In one dimension each H¹ class has a unique locally absolutely continuous
  representative, extending continuously to zero. We use these representatives.
  The integral identity with a square-integrable derivative is the standard
  one-dimensional characterization of local absolute continuity in this setting.
* Lebesgue measure is restricted to the open half-line. The value at zero is fixed
  by the representative and does not contribute to either square integral.
* The sum of the two L² norms is equivalent to the usual H¹ norm and describes
  the same bounded sets.
* A positive continuous weight identifies the weighted function space with
  bounded continuous functions by multiplication. The embedding is represented
  in these coordinates, and compactness means relative compactness of each norm
  ball's image.
-/

namespace OMA.S_mo_449753

open Set MeasureTheory
open scoped BoundedContinuousFunction

abbrev HalfLine := Set.Ici (0 : ℝ)

noncomputable def extendZero (u : HalfLine → ℝ) (x : ℝ) : ℝ :=
  if hx : 0 ≤ x then u ⟨x, hx⟩ else 0

noncomputable def halfVolume : Measure ℝ := volume.restrict (Set.Ioi 0)

def SobolevPair (u : HalfLine → ℝ) (g : ℝ → ℝ) : Prop :=
  MemLp (extendZero u) 2 halfVolume ∧ MemLp g 2 halfVolume ∧
    ∀ x y : HalfLine, x ≤ y → u y - u x = ∫ t in (x : ℝ)..(y : ℝ), g t

abbrev Sobolev := {u : HalfLine → ℝ // ∃ g, SobolevPair u g}

noncomputable def sobolevNorm (u : HalfLine → ℝ) (g : ℝ → ℝ) : ℝ :=
  (eLpNorm (extendZero u) 2 halfVolume).toReal + (eLpNorm g 2 halfVolume).toReal

theorem main :
    ∃ (w : HalfLine → ℝ) (J : Sobolev → HalfLine →ᵇ ℝ),
      Continuous w ∧ (∀ x, 0 < w x) ∧
        (∀ u x, J u x = w x * u.1 x) ∧ Function.Injective J ∧
        (∀ (u : Sobolev) g, SobolevPair u.1 g → ‖J u‖ ≤ sobolevNorm u.1 g) ∧
        ∀ R : ℝ,
          IsCompact (closure (J '' {u | ∃ g, SobolevPair u.1 g ∧ sobolevNorm u.1 g ≤ R})) := by
  sorry

end OMA.S_mo_449753
