import Mathlib

/-!
# Projection preserves the weak equation on a subspace

Source: https://mathoverflow.net/questions/307230

Formalization: AI-generated with Codex (model GPT-6), submitted by @Genbox.

For an orthogonally complemented subspace K of a real Hilbert space,
projecting u onto K preserves its inner products against every test
vector in K. Thus any weak equation represented by those inner products
remains valid on K. This is the Hilbert-space step relevant to p=2; the
identification with Sobolev spaces and the nonlinear p-Laplacian case
are not formalized here.
-/
open scoped InnerProductSpace
namespace OMA.S_mo_307230

theorem main : ∀ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (K : Submodule ℝ H) [K.HasOrthogonalProjection] (u : H) (F : H → ℝ),
    (∀ v ∈ K, ⟪u, v⟫_ℝ = F v) →
    ∀ v ∈ K, ⟪K.starProjection u, v⟫_ℝ = F v := by
  sorry
end OMA.S_mo_307230