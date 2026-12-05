import Mathlib

/-!
# Covering a sphere using reflections of an intersection of three lunes
Source: https://mathoverflow.net/questions/78157
Credit: @Aryan-Poonacha
The question is, is it possible to cover the entire sphere using this method?
Left out: The separate questions about reaching the diametrically opposed triangle and covering the whole sphere at a single finite stage.
The question had no accepted answer on 2026-11-29 UTC. This submission gives its own answer and proof.
The questioner confirms the surface is the two-sphere in three-space and the three hemispheres bound a nondegenerate triangle.
-/
namespace OMA.S_mo_78157

abbrev E := EuclideanSpace ℝ (Fin 3)

noncomputable def region (n : Fin 3 → E) (s : ℕ → Fin 3) : ℕ → Set E
  | 0 => {x | ‖x‖ = 1 ∧ ∀ i, 0 ≤ @inner ℝ E _ (n i) x}
  | k + 1 =>
      let H := (Submodule.span ℝ ({n (s k)} : Set E)).orthogonal
      region n s k ∪ ((fun x : E => H.reflection x) '' region n s k)

theorem main : ∀ n : Fin 3 → E, LinearIndependent ℝ n →
    ∃ s : ℕ → Fin 3, (⋃ k : ℕ, region n s k) = Metric.sphere (0 : E) 1 := by
  sorry

end OMA.S_mo_78157
