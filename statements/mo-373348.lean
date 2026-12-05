import Mathlib

/-!
# Orientation-reversing homotopy equivalence

Source: https://mathoverflow.net/questions/373348 (user164740, 2020-10-05; CC BY-SA).
Credit: @Toolbloxindex

> If there is an orientation-reversing homotopy equivalence on a closed simply-connected orientable manifold is there an orientation-reversing homeomorphism?

Conventions: The dimension `n` ranges over `ℕ`, including zero. The manifold is a
compact Hausdorff second-countable space with a `ChartedSpace` structure modeled
on `EuclideanSpace ℝ (Fin n)`, so it has no boundary. Simple connectivity is
Mathlib's `SimplyConnectedSpace`. For a connected closed manifold, orientability
means that its top singular homology with integer coefficients is isomorphic
to `ℤ`. Mathlib's `singularHomologyFunctor` takes coefficients in
`AddCommGrpCat`, with `ULift` used to place the integers in the required universe.
A self-map reverses orientation when its induced endomorphism in top homology
is negation, independently of the choice of generator. The two self-maps are
bundled as `ContinuousMap.HomotopyEquiv` and `Homeomorph`.

Not stated here: The exotic 7-sphere comparison between homeomorphisms and
diffeomorphisms, the lens-space example outside the simply-connected case,
the proposed Pontrjagin-class examples, or whether a particular homotopy
equivalence is homotopic to a homeomorphism.
-/

namespace OMA.S_mo_373348

open AlgebraicTopology CategoryTheory

universe u

/-- Degree-`n` singular homology with integer coefficients. -/
noncomputable def integralHomology (n : ℕ) : TopCat.{u} ⥤ AddCommGrpCat.{u} :=
  (singularHomologyFunctor AddCommGrpCat.{u} n).obj (AddCommGrpCat.of (ULift.{u} ℤ))

/-- The continuous self-map induces negation on degree-`n` integral homology. -/
noncomputable def ActsByNegation (n : ℕ) {M : Type u} [TopologicalSpace M]
    (f : C(M, M)) : Prop :=
  (integralHomology n).map (TopCat.ofHom f) =
    -𝟙 ((integralHomology n).obj (TopCat.of M))

theorem main : ∀ (n : ℕ) (M : Type u) [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] [CompactSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [SimplyConnectedSpace M],
    (Nonempty ((integralHomology n).obj (TopCat.of M) ≅ AddCommGrpCat.of (ULift.{u} ℤ)) →
    ((∃ f : ContinuousMap.HomotopyEquiv M M, ActsByNegation n f.toFun) →
      (∃ h : M ≃ₜ M, ActsByNegation n ⟨h, h.continuous⟩))) := by sorry

end OMA.S_mo_373348
