import Mathlib

/-!
# On a matrix algorithm involving rank-one projections

Source: https://mathoverflow.net/questions/231738
Credit: @Halldon

This formalizes the post's explicit prediction for the p = 1 iteration: for a
spanning set of nonzero vectors that are not pairwise orthogonal, the iterates
starting at I/n converge to a rank-one orthogonal projection. The answer is no.

The initial condition, weights and normalization are those in the post.
The vectors are an injective finite family to represent a set. Orthogonal
projection is expressed by symmetry and idempotence. The conjectural behavior
for 0 < p < 1 and the requests for references and for a broader account of
fixed points are left out.
-/

namespace OMA.S_mo_231738

open Filter
open scoped Matrix Topology

/-- The initial trace-one matrix. -/
noncomputable def initial (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  ((n : ℝ)⁻¹) • 1

/-- The step with p = 1, as an average of the projections onto the transformed vectors. -/
noncomputable def step {n N : ℕ} (v : Fin N → Fin n → ℝ)
    (X : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => (N : ℝ)⁻¹ * ∑ a : Fin N,
    let w := X *ᵥ v a
    w i * w j / (w ⬝ᵥ w)

theorem main : ¬ (∀ (n N : ℕ), 0 < n → 0 < N →
    ∀ v : Fin N → Fin n → ℝ,
      Function.Injective v →
      (∀ a, v a ≠ 0) →
      Submodule.span ℝ (Set.range v) = ⊤ →
      (¬ Pairwise (fun a b => v a ⬝ᵥ v b = 0)) →
      ∃ L : Matrix (Fin n) (Fin n) ℝ,
        L.transpose = L ∧ L * L = L ∧ L.rank = 1 ∧
        Tendsto (fun k : ℕ => (step v)^[k] (initial n)) atTop (𝓝 L)) := by
  sorry

end OMA.S_mo_231738
