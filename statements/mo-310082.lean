import Mathlib

/-! # The Dirac--Ricci operator
Source: https://mathoverflow.net/questions/310082

Work fiberwise: `V` is the tangent space, `S` the underlying real spinor space,
`R` the raised Ricci tensor and `P` the covariant derivative of a spinor at the point.
-/
namespace OMA.S_mo_310082

noncomputable def dr {V S I : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [AddCommGroup S] [Module ℝ S] [Fintype I]
    (e : OrthonormalBasis I ℝ V) (c : V →ₗ[ℝ] Module.End ℝ S)
    (R : V →ₗ[ℝ] V) (P : V → S) : S :=
  ∑ i, ∑ j, inner ℝ (R (e i)) (e j) • (c (e i) (P (e j)) + c (e j) (P (e i)))

theorem main :
    ∀ {V S : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
      [AddCommGroup S] [Module ℝ S] [Nontrivial V] [Nontrivial S]
      [FiniteDimensional ℝ V] {I : Type*} [Fintype I]
      {J : Type*} [Fintype J],
      (e : OrthonormalBasis I ℝ V) → (f : OrthonormalBasis J ℝ V) →
      (c : V →ₗ[ℝ] Module.End ℝ S) → (R : V →ₗ[ℝ] V) →
      (symm : ∀ x y, inner ℝ (R x) y = inner ℝ x (R y)) →
      (cliff : ∀ v, c v * c v = (-‖v‖ ^ 2 : ℝ) • (1 : Module.End ℝ S)) →
      (∀ P : V →ₗ[ℝ] S, dr e c R P = dr f c R P) ∧
      (∀ (a : ℝ), R = a • LinearMap.id → ∀ P : V →ₗ[ℝ] S,
        dr e c R P = (2*a) • ∑ i, c (e i) (P (e i))) ∧
      (∀ ξ s, dr e c R (fun v => inner ℝ v ξ • s) = ((2 : ℝ) • c (R ξ)) s) ∧
      (∀ ξ, ((2 : ℝ) • c (R ξ)) * ((2 : ℝ) • c (R ξ)) =
        (-4 * ‖R ξ‖ ^ 2 : ℝ) • (1 : Module.End ℝ S)) ∧
      ((∀ ξ ≠ 0, IsUnit ((2 : ℝ) • c (R ξ))) ↔ Function.Bijective R) := by sorry
end OMA.S_mo_310082
