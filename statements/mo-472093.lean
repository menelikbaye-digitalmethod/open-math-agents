import Mathlib
/-! # Random solutions to non-Lipschitz ODEs
https://mathoverflow.net/questions/472093

A random solution is a probability kernel on path space concentrated on integral
solutions; the theorem below also gives a uniform-seed simulation of that kernel.
-/
namespace OMA.S_mo_472093
open MeasureTheory ProbabilityTheory
abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)
abbrev PathSpace (d : ℕ) := C(ℝ, E d)
noncomputable instance pathMeasurableSpace (d : ℕ) : MeasurableSpace (PathSpace d) := borel _
instance pathBorelSpace (d : ℕ) : BorelSpace (PathSpace d) := ⟨rfl⟩
def Sol {d : ℕ} (v : E d → ℝ → E d) (x : E d) (p : PathSpace d) : Prop :=
  p 0 = x ∧ ∀ t : ℝ, IntervalIntegrable (fun s => v (p s) s) volume 0 t ∧
    p t = x + ∫ s in (0 : ℝ)..t, v (p s) s

theorem main : ∀ (d : ℕ) (_ : 0 < d) (v : E d → ℝ → E d)
    (K : Kernel (E d) (PathSpace d)) [IsMarkovKernel K],
    (∀ x, ∀ᵐ p ∂K x, Sol v x p) →
    ∃ F : E d → unitInterval → PathSpace d, Measurable (Function.uncurry F) ∧
      ∀ x, Measure.map (F x) volume = K x ∧ ∀ᵐ u ∂volume, Sol v x (F x u) := by sorry
end OMA.S_mo_472093
