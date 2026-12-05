import Mathlib

/-!
# Contraction and the de Rham homotopy operator

MathOverflow question 105044, part 1, for a vector field pulled back from the base.
https://mathoverflow.net/questions/105044

On the cylinder of a smooth manifold, the homotopy operator integrates insertion
of the time direction, restricted to horizontal tangent vectors. It anticommutes
with contraction by a time-independent horizontal vector field.
-/

open MeasureTheory
open scoped Manifold

namespace OMA.S_mo_105044

abbrev Form (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (n : ℕ) :=
  E [⋀^Fin n]→L[ℝ] ℝ

noncomputable def contract {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} (v : E) : Form E (n + 1) →L[ℝ] Form E n :=
  (ContinuousLinearMap.apply ℝ (Form E n) v).comp
    ContinuousAlternatingMap.curryLeftLI.toContinuousLinearMap

noncomputable def timePart {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} : Form (E × ℝ) (n + 1) →L[ℝ] Form E n :=
  (ContinuousAlternatingMap.compContinuousLinearMapCLM (ContinuousLinearMap.inl ℝ E ℝ)).comp
    (contract (0, 1))

noncomputable def homotopy {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} (ω : ℝ → Form (E × ℝ) (n + 1)) : Form E n :=
  ∫ t in (0 : ℝ)..1, timePart (ω t)

theorem main :
    ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [FiniteDimensional ℝ E] {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
      [IsManifold (𝓘(ℝ, E)) ⊤ M]
      {n : ℕ} (ω : M → ℝ → Form (E × ℝ) (n + 2))
      (X : ∀ x : M, TangentSpace (𝓘(ℝ, E)) x)
      (hω : ∀ x, Continuous (ω x)) (x : M),
      contract (show E from X x) (homotopy (ω x)) =
        -homotopy (fun t => contract ((show E from X x), 0) (ω x t)) := by
  sorry

end OMA.S_mo_105044
