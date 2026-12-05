import Mathlib
/-! # A ∂∂̄ type problem in Kähler geometry
https://mathoverflow.net/questions/385882

Operator formulation on the space of all complex forms. `P` denotes the pure-type subspaces, `A B` the two Dolbeault operators, `T` the complex-linear star, `C` the adjoint of ∂, `L` the appropriately scalar-rescaled Lefschetz contraction and `G` the Green operator for the ∂-Laplacian. The hypotheses record the compact Kähler identities used below. -/
namespace OMA.S_mo_385882

theorem main : ∀ {V : Type*} [AddCommGroup V] [Module ℂ V]
    (P : ℕ → ℕ → Submodule ℂ V) (A B C L G : V →ₗ[ℂ] V) (T : V ≃ₗ[ℂ] V)
    (n p q : ℕ) (_hp : p < n) (_hq : q < n)
    (_starType : ∀ a ∈ P (n-q-1) (n-p-1), T.symm a ∈ P (p+1) (q+1))
    (_greenType : ∀ x ∈ P (p+1) (q+1), G x ∈ P (p+1) (q+1))
    (_lowerType : ∀ x ∈ P (p+1) (q+1), L x ∈ P p q)
    (_bb : ∀ x, B (B x) = 0)
    (_closedExact : ∀ x, (A+B) ((A+B) x) = 0)
    (_splitClosed : ∀ x ∈ P (p+1) (q+1), (A+B) x = 0 → A x = 0 ∧ B x = 0)
    (_greenA : ∀ x, A (G x) = G (A x)) (_greenB : ∀ x, B (G x) = G (B x))
    (_kahler : ∀ x, C x = B (L x) - L (B x))
    (_greenExact : ∀ y, let x := (A+B) y; A (C (G x)) + C (A (G x)) = x)
    (a : V), a ∈ P (n-q-1) (n-p-1) → ((∃ b ∈ P p q, T (A (B b)) = a) ↔ ∃ y, (A+B) y = T.symm a) := by sorry
end OMA.S_mo_385882
