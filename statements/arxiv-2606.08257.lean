import Mathlib

/-!
# A potential for the Lipschitz inverse of a gradient

Karl K. Brustad, *Infinity-harmonic functions in the plane: Regularity by injectivity*,
Lemma 2.1 and equation (2.1).
https://arxiv.org/abs/2606.08257

On the open image of a continuous gradient, its Lipschitz inverse is the gradient
of the explicit potential obtained by subtracting the original potential from the
pairing with the inverse. The new gradient has the same Lipschitz bound.
-/

namespace OMA.S_arxiv_2606_08257

open scoped Gradient

abbrev Plane := EuclideanSpace ℝ (Fin 2)

theorem main : ∀ (Ω B : Set Plane) (u : Plane → ℝ) (G f : Plane → Plane) (K : NNReal)
    (hΩ : IsOpen Ω) (hB : IsOpen B) (hG : ContinuousOn G Ω)
    (hu : ∀ x ∈ Ω, HasGradientAt u (G x) x)
    (hGB : Set.MapsTo G Ω B) (hfΩ : Set.MapsTo f B Ω)
    (hinv : Set.InvOn f G Ω B) (hf : LipschitzOnWith K f B),
    let w : Plane → ℝ := fun p => inner ℝ p (f p) - u (f p)
    (∀ p ∈ B, HasGradientAt w (f p) p) ∧ LipschitzOnWith K (∇ w) B := by
  sorry

end OMA.S_arxiv_2606_08257
