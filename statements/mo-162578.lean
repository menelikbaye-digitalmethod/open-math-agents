import Mathlib

/-!
# An equalizer obstruction in the category of smooth manifolds

Source: https://mathoverflow.net/questions/162578

The equalizer of multiplication and zero on the real plane fails to exist
as a smooth manifold. The universal property for smooth real
plots alone would give a unique lift of each constant plot and smooth
lifts of both coordinate axes. Their tangent vectors contradict the
zero-product constraint. Transversality is a sufficient pullback
criterion rather than a necessary one, as the equalizer of the square
map and zero is a point despite its vanishing derivative. The general
criterion is representability of the cone presheaf of the diagram.
-/

open Filter CategoryTheory CategoryTheory.Limits
open scoped Manifold Topology ContDiff

namespace OMA.S_mo_162578

def inAxes (z : ℝ × ℝ) : Prop := z.1 * z.2 = 0

def PlotEqualizer (E : Type*) {Q : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace Q] [ChartedSpace E Q] (p : Q → ℝ × ℝ) : Prop :=
  MDifferentiable (𝓘(ℝ, E)) (𝓘(ℝ, ℝ × ℝ)) p ∧
    (∀ q, inAxes (p q)) ∧
    ∀ f : ℝ → ℝ × ℝ, ContDiff ℝ ∞ f → (∀ t, inAxes (f t)) →
      ∃! a : ℝ → Q, ContMDiff (𝓘(ℝ, ℝ)) (𝓘(ℝ, E)) ∞ a ∧ p ∘ a = f

theorem main :
    (∀ (E Q : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace Q] [ChartedSpace E Q]
      (p : Q → ℝ × ℝ), ¬ PlotEqualizer E p) ∧
    ((∀ (T : Type) (f : T → ℝ), (∀ x, (f x) ^ 2 = 0) ↔ f = fun _ => 0) ∧
      HasDerivAt (fun x : ℝ => x ^ 2) 0 0) ∧
    (∀ (C J : Type) [Category C] [Category J] (D : J ⥤ C),
      HasLimit D ↔ D.cones.IsRepresentable) := by
  sorry

end OMA.S_mo_162578
