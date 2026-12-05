import Mathlib

/-!
# Surjectivity on rational third homology for Serre fibrations

Source: https://mathoverflow.net/questions/95848 (Semen Podkorytov, 2012-05-03; CC BY-SA).
Credit: @Toolbloxindex

Let $p\colon E\to B$ be a fibration with fibres simply connected and homotopy equivalent to a compact CW-complex.
Must $p_*\colon H_3(E;\mathbb{Q})\to H_3(B;\mathbb{Q})$ be surjective?

Conventions: The source comment specifies Serre fibrations. The spaces are arbitrary Mathlib
`TopCat` objects in a common universe. A Serre fibration lifts homotopies on every cube
$[0,1]^n$ for $n\in\mathbb{N}$, including the point cube at $n=0$, with a prescribed lift
at time zero. Every fibre is the inverse image of its base point with the subspace topology.
Simple connectedness uses `SimplyConnectedSpace`. Each fibre has a homotopy equivalence
in the sense of `ContinuousMap.HomotopyEquiv` to a compact Hausdorff space whose entire
underlying set carries a `Topology.CWComplex` structure. Homology is unreduced singular
homology in degree three with coefficient module $\mathbb{Q}$ over $\mathbb{Q}$,
using `ULift` to place the coefficient module in the required universe.
Surjectivity is on the underlying function of the homology map induced by $p$.

Not stated here: The simply connected base case with a finite-dimensional fibre, the punctured
torus example for finite-dimensional fibres, the bundle gerbe application, the locally trivial
bundle questions, and the answer and comments about vanishing fibre homology and coinvariants.
-/

namespace OMA.S_mo_95848

open AlgebraicTopology CategoryTheory

universe u

/-- A Serre fibration has the homotopy lifting property for all finite-dimensional cubes. -/
def IsSerreFibration {E B : TopCat.{u}} (p : E ⟶ B) : Prop :=
  ∀ (n : ℕ) (g : C(Fin n → unitInterval, E))
    (H : C((Fin n → unitInterval) × unitInterval, B)),
    ((∀ x, p (g x) = H (x, 0)) →
      (∃ L : C((Fin n → unitInterval) × unitInterval, E),
        (∀ x, L (x, 0) = g x) ∧ (∀ z, p (L z) = H z)))

/-- The space is homotopy equivalent to a compact CW-complex. -/
def HasCompactCWType (F : Type u) [TopologicalSpace F] : Prop :=
  ∃ K : TopCat.{u},
    CompactSpace K ∧ T2Space K ∧ Nonempty (Topology.CWComplex (Set.univ : Set K)) ∧
      Nonempty (ContinuousMap.HomotopyEquiv F K)

theorem main :
    ∀ (E B : TopCat.{u}) (p : E ⟶ B),
      (IsSerreFibration p →
        ((∀ b : B, SimplyConnectedSpace ↥{x : E | p x = b} ∧
          HasCompactCWType ↥{x : E | p x = b}) →
          Function.Surjective
            (((singularHomologyFunctor (ModuleCat.{u} ℚ) 3).obj
              (ModuleCat.of ℚ (ULift.{u} ℚ))).map p))) := by
  sorry

end OMA.S_mo_95848
