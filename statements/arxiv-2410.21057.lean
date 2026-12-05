import Mathlib

/-!
# The real fixed space in the chiral decomposition

Aleksander Doan and Thomas Walpuski, *Chambered invariants of real
Cauchy–Riemann operators*, Proposition C.2(1).
https://arxiv.org/abs/2410.21057

In the chiral splitting of the complex tensor product, the two restrictions of
the antilinear map γ compose to minus the identity. The fixed space of the
displayed real structure is the graph in either direction, and both coordinate
projections are real-linear isomorphisms.
-/

namespace OMA.S_arxiv_2410_21057

private def asRealLinear {P N : Type*} [AddCommGroup P] [Module ℂ P] [Module ℝ P]
    [AddCommGroup N] [Module ℂ N] [Module ℝ N]
    [IsScalarTower ℝ ℂ P] [IsScalarTower ℝ ℂ N]
    (f : P →ₛₗ[starRingEnd ℂ] N) : P →ₗ[ℝ] N where
  toFun := f
  map_add' := f.map_add
  map_smul' r a := by
    change f (r • a) = r • f a
    have hr : starRingEnd ℂ (algebraMap ℝ ℂ r) = algebraMap ℝ ℂ r :=
      Complex.conj_ofReal r
    rw [← algebraMap_smul ℂ r a, map_smulₛₗ, hr, algebraMap_smul]

def fixedSpace {P N : Type*} [AddCommGroup P] [Module ℂ P] [Module ℝ P]
    [AddCommGroup N] [Module ℂ N] [Module ℝ N]
    [IsScalarTower ℝ ℂ P] [IsScalarTower ℝ ℂ N]
    (γPlus : P →ₛₗ[starRingEnd ℂ] N) (γMinus : N →ₛₗ[starRingEnd ℂ] P) :
    Submodule ℝ (P × N) :=
  (((-asRealLinear γMinus).comp (LinearMap.snd ℝ P N)).prod
    ((asRealLinear γPlus).comp (LinearMap.fst ℝ P N)) - LinearMap.id).ker

theorem main : ∀ {P N : Type*} [AddCommGroup P] [Module ℂ P] [Module ℝ P]
    [AddCommGroup N] [Module ℂ N] [Module ℝ N]
    [IsScalarTower ℝ ℂ P] [IsScalarTower ℝ ℂ N]
    (γPlus : P →ₛₗ[starRingEnd ℂ] N) (γMinus : N →ₛₗ[starRingEnd ℂ] P),
    (∀ x, γMinus (γPlus x) = -x) → (∀ y, γPlus (γMinus y) = -y) →
    let F := fixedSpace γPlus γMinus
    ((F : Set (P × N)) = {x | x.2 = γPlus x.1}) ∧
    ((F : Set (P × N)) = {x | x.1 = -(γMinus x.2)}) ∧
    ∃ (πPlus : F ≃ₗ[ℝ] P) (πMinus : F ≃ₗ[ℝ] N),
      (∀ x, πPlus x = x.val.1) ∧ (∀ x, πMinus x = x.val.2) := by
  sorry

end OMA.S_arxiv_2410_21057
