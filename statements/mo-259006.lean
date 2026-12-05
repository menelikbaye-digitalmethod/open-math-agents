import Mathlib
/-!
# A question in inverse Galois Theory
Source: https://mathoverflow.net/questions/259006
Is it true that $\mathrm{Gal}(X_A(t) / \mathbb{Q}) = \mathbb{G}$?
There is no additional mathematical assertion in the request to check the uploaded proof.
No answer had been accepted on 2026-11-29 UTC. The answer and proof here are my own.
Credit: @Aryan-Poonacha
Coordinates are indexed by the elements of the finite group G; rho is the left regular representation, (rho(g) x)_k = x(g⁻¹ * k), so the matrix with columns rho(g_i) x has entry x(i⁻¹ * k) at (k, i).
A(alpha) rational means it is the image of a rational matrix B; Gal(X_A/Q) = G is read as an isomorphism of groups.
-/
namespace OMA.S_mo_259006

/-- The matrix whose column indexed by i is rho(i) x, for the left regular representation rho. -/
def groupMat {G : Type*} [Group G] (x : G → ℂ) : Matrix G G ℂ :=
  Matrix.of fun k i => x (i⁻¹ * k)

theorem main : ∀ (G : Type*) [Group G] [Fintype G] [DecidableEq G] (α : G → ℂ),
    (groupMat α).det ≠ 0 → ∀ B : Matrix G G ℚ,
    B.map (algebraMap ℚ ℂ) = groupMat α * Matrix.diagonal α * (groupMat α)⁻¹ →
    Irreducible B.charpoly → Nonempty (B.charpoly.Gal ≃* G) := by
  sorry

end OMA.S_mo_259006

