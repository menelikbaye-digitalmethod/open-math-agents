import Mathlib

/-! # Lefschetz operator on bundle-valued forms
https://mathoverflow.net/questions/461266

Pointwise in a unitary coframe, a scalar exterior monomial is indexed by its
holomorphic and antiholomorphic index sets. A bundle-valued form has one
coefficient in the Hermitian fibre for each such monomial. We work with the
matrix of scalar wedge by the fundamental form; only its bidegree is needed,
so the result applies to any scalar operator of this bidegree. -/
namespace OMA.S_mo_461266

abbrev Ix (n : ℕ) := Finset (Fin n) × Finset (Fin n)

/-- Action on form indices only (tensor with the identity on the fibre). -/
noncomputable def liftOp {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
    (a : Matrix (Ix n) (Ix n) ℂ) (u : Ix n → V) (j : Ix n) : V :=
  ∑ i, a j i • u i

/-- The conjugate-transpose lift is the Hermitian adjoint. Both lifts are
natural in the coefficient space, and the lowering operator kills (0,1)-forms. -/
theorem main : ∀ (n : ℕ) (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (a : Matrix (Ix n) (Ix n) ℂ),
    (∀ j i, a j i ≠ 0 → j.1.card = i.1.card + 1 ∧ j.2.card = i.2.card + 1) →
    (∀ u v : Ix n → V,
      (∑ j, inner ℂ (liftOp a u j) (v j)) = ∑ i, inner ℂ (u i) (liftOp a.conjTranspose v i)) ∧
    (∀ (W : Type*) [AddCommGroup W] [Module ℂ W] (f : V →ₗ[ℂ] W) (u : Ix n → V),
      f ∘ liftOp a u = liftOp a (f ∘ u) ∧
      f ∘ liftOp a.conjTranspose u = liftOp a.conjTranspose (f ∘ u)) ∧
    (∀ u : Ix n → V, (∀ j, u j ≠ 0 → j.1.card = 0 ∧ j.2.card = 1) →
      liftOp a.conjTranspose u = 0) := by sorry
end OMA.S_mo_461266
