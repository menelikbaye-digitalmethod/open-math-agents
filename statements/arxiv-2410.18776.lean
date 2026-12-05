import Mathlib

/-!
# Cones of a product of closed convex sets

Hiba Hmede, Luc Paquet, and Gerd Wachsmuth, *No-gap second-order optimality
conditions for additive manufacturing*, Proposition 4.1.
https://arxiv.org/abs/2410.18776

At a point of a Cartesian product of closed convex sets in Banach spaces,
the radial and tangent cones are products of the corresponding cones.
Under the canonical decomposition of the continuous dual of a product,
the normal cone is likewise the product of the normal cones.
-/

namespace OMA.S_arxiv_2410_18776

open Set

def radial {E : Type*} [AddCommGroup E] [Module ℝ E] (K : Set E) (x : E) : Set E :=
  {v | ∃ y ∈ K, ∃ r : ℝ, 0 ≤ r ∧ v = r • (y - x)}

def normal {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (K : Set E) (x : E) : Set (E →L[ℝ] ℝ) :=
  {μ | ∀ y ∈ K, μ (y - x) ≤ 0}

theorem main : ∀ {Y Z : Type*} [NormedAddCommGroup Y] [NormedAddCommGroup Z]
    [NormedSpace ℝ Y] [NormedSpace ℝ Z] [CompleteSpace Y] [CompleteSpace Z]
    (K : Set Y) (L : Set Z), IsClosed K → IsClosed L → Convex ℝ K → Convex ℝ L →
    ∀ y ∈ K, ∀ z ∈ L,
    radial (K ×ˢ L) (y, z) = radial K y ×ˢ radial L z ∧
    closure (radial (K ×ˢ L) (y, z)) = closure (radial K y) ×ˢ closure (radial L z) ∧
    ∀ μ : (Y × Z) →L[ℝ] ℝ,
      μ ∈ normal (K ×ˢ L) (y, z) ↔
        μ.comp (ContinuousLinearMap.inl ℝ Y Z) ∈ normal K y ∧
        μ.comp (ContinuousLinearMap.inr ℝ Y Z) ∈ normal L z := by
  sorry

end OMA.S_arxiv_2410_18776
