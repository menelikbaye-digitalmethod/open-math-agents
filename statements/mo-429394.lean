import Mathlib

/-!
# Rational equivalence of smooth closed manifolds

Source: https://mathoverflow.net/questions/429394 (algori, 2022-08-29; CC BY-SA).
Credit: @Toolbloxindex

All spaces are simply connected. A rational equivalence is a continuous map inducing
an isomorphism on rational homology in every degree. Suppose two smooth compact manifolds
without boundary are connected by a finite zigzag of rational equivalences, with each map
allowed to point in either direction. “Can one choose a sequence of rational equivalences from $X$ to $Y$ that only passes through smooth compact manifolds of dimension $\dim X=\dim Y$?”

Conventions: Spaces are Mathlib objects of `TopCat` in a common arbitrary universe, with
simple connectedness expressed by `SimplyConnectedSpace`. Maps are continuous. Rational
homology is Mathlib's ordinary singular homology in all natural-number degrees with
coefficients in the rank-one rational module `ULift ℚ`. A zigzag of length `k : ℕ`
has vertices indexed by `Fin (k + 1)` and arrows between successive vertices, with
either direction chosen independently for each arrow. Length zero is allowed for
coincident endpoints. A smooth compact manifold of dimension `d : ℕ` is a compact,
Hausdorff, second-countable space admitting a smooth (`∞`) atlas modeled on the full
Euclidean space `EuclideanSpace ℝ (Fin d)`, hence without boundary. The conclusion
includes equality of the endpoint dimensions and uses that common dimension at
every vertex.

Not stated here: The localization characterization and roof in the note, and the
special cases and proposed obstructions in the comments.
-/

open CategoryTheory
open scoped Manifold ContDiff

universe u

namespace OMA.S_mo_429394

/-- A continuous map inducing isomorphisms on singular homology with rational coefficients. -/
def RationalHomologyEquivalence {X Y : TopCat.{u}} (f : X ⟶ Y) : Prop :=
  ∀ n : ℕ,
    IsIso (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} ℚ) n).obj
      (ModuleCat.of ℚ (ULift.{u} ℚ))).map f)

/-- A finite zigzag of rational homology equivalences with simply connected vertices satisfying P. -/
def RationalZigzag (P : TopCat.{u} → Prop) (X Y : TopCat.{u}) : Prop :=
  ∃ (length : ℕ) (spaces : Fin (length + 1) → TopCat.{u}),
    (spaces 0 = X) ∧ (spaces (Fin.last length) = Y) ∧
    (∀ i, SimplyConnectedSpace (spaces i) ∧ P (spaces i)) ∧
    (∀ i : Fin length,
      (∃ f : spaces i.castSucc ⟶ spaces i.succ, RationalHomologyEquivalence f) ∨
      (∃ f : spaces i.succ ⟶ spaces i.castSucc, RationalHomologyEquivalence f))

/-- The underlying space of a smooth compact manifold without boundary of dimension d. -/
def IsClosedSmoothManifold (d : ℕ) (X : TopCat.{u}) : Prop :=
  T2Space X ∧ SecondCountableTopology X ∧ CompactSpace X ∧
    (∃ atlas : ChartedSpace (EuclideanSpace ℝ (Fin d)) X,
      letI := atlas
      IsManifold (𝓡 d) ∞ X)

theorem main :
    ∀ (X Y : TopCat.{u}) (dX dY : ℕ),
      (SimplyConnectedSpace X ∧ SimplyConnectedSpace Y ∧
        IsClosedSmoothManifold dX X ∧ IsClosedSmoothManifold dY Y ∧
        RationalZigzag (fun _ => True) X Y →
        (dX = dY ∧ RationalZigzag (IsClosedSmoothManifold dX) X Y)) := by
  sorry

end OMA.S_mo_429394
