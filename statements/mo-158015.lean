import Mathlib

/-!
# Tensor product of hyperplane arrangements

Source: https://mathoverflow.net/questions/158015
Credit: @Andyi955

Let `(A₁, V₁)` and `(A₂, V₂)` be two central hyperplane arrangements over `ℝ`, and let
`V = V₁ ⊗ V₂`. Define the tensor product arrangement `(A₁ ⊗ A₂, V)` by
`A₁ ⊗ A₂ = { H₁ ⊗ V₂ + V₁ ⊗ H₂ | H₁ ∈ A₁, H₂ ∈ A₂ }`.
The question asks: if `(A₁, V₁)` and `(A₂, V₂)` are graphic arrangements, is `(A₁ ⊗ A₂, V)`
also graphic?

## Encoding

* For a finite simple graph `G` on `Fin n`, the graphic arrangement `graphicArrangement G` in
  `Fin n → ℝ` consists of the coordinate-equality hyperplanes `{ x | x i = x j }` for edges
  `G.Adj i j`.
* For subspaces `H₁ ≤ V₁` and `H₂ ≤ V₂`, `tensorHyperplane H₁ H₂` is the subspace
  `H₁ ⊗ V₂ + V₁ ⊗ H₂ ≤ V₁ ⊗[ℝ] V₂`, defined as the supremum of the ranges of
  `TensorProduct.map H₁.subtype LinearMap.id` and `TensorProduct.map LinearMap.id H₂.subtype`.
* `tensorArrangement A₁ A₂` is the set of all `tensorHyperplane H₁ H₂` with `H₁ ∈ A₁` and `H₂ ∈ A₂`.
* An arrangement `(A, V)` is graphic if there exist `m : ℕ`, a finite simple graph
  `G : SimpleGraph (Fin m)`, and a linear equivalence `e : V ≃ₗ[ℝ] (Fin m → ℝ)` mapping `A`
  onto `graphicArrangement G`. (Over `ℝ`, for tensor products of graphic arrangements on `Fin n₁`
  and `Fin n₂`, this is equivalent to essential linear equivalence and to intersection-lattice
  isomorphism, by unique representability of regular matroids and `(n₁ - 1) * (n₂ - 1) + 1 ≤ n₁ * n₂`
  for `n₁, n₂ ≥ 1`.)
-/

namespace OMA.S_mo_158015

open scoped TensorProduct

/-- The hyperplane `{ x : Fin n → ℝ | x i = x j }` associated to a pair of vertices `i, j`. -/
def graphicHyperplane {n : ℕ} (i j : Fin n) : Submodule ℝ (Fin n → ℝ) where
  carrier := { x | x i = x j }
  add_mem' := fun hx hy => congrArg₂ (· + ·) hx hy
  zero_mem' := rfl
  smul_mem' := fun c _ hx => congrArg (c * ·) hx

/-- The graphic hyperplane arrangement `A(G)` in `Fin n → ℝ` of a finite simple graph `G`. -/
def graphicArrangement {n : ℕ} (G : SimpleGraph (Fin n)) : Set (Submodule ℝ (Fin n → ℝ)) :=
  { H | ∃ i j : Fin n, G.Adj i j ∧ H = graphicHyperplane i j }

/-- The tensor product hyperplane `H₁ ⊗ V₂ + V₁ ⊗ H₂` inside `V₁ ⊗[ℝ] V₂`. -/
noncomputable def tensorHyperplane {V₁ V₂ : Type*} [AddCommGroup V₁] [Module ℝ V₁]
    [AddCommGroup V₂] [Module ℝ V₂]
    (H₁ : Submodule ℝ V₁) (H₂ : Submodule ℝ V₂) : Submodule ℝ (V₁ ⊗[ℝ] V₂) :=
  LinearMap.range (TensorProduct.map H₁.subtype (LinearMap.id : V₂ →ₗ[ℝ] V₂)) ⊔
    LinearMap.range (TensorProduct.map (LinearMap.id : V₁ →ₗ[ℝ] V₁) H₂.subtype)

/-- The tensor product arrangement `A₁ ⊗ A₂ = { H₁ ⊗ V₂ + V₁ ⊗ H₂ | H₁ ∈ A₁, H₂ ∈ A₂ }`. -/
def tensorArrangement {V₁ V₂ : Type*} [AddCommGroup V₁] [Module ℝ V₁]
    [AddCommGroup V₂] [Module ℝ V₂]
    (A₁ : Set (Submodule ℝ V₁)) (A₂ : Set (Submodule ℝ V₂)) :
    Set (Submodule ℝ (V₁ ⊗[ℝ] V₂)) :=
  { H | ∃ H₁ ∈ A₁, ∃ H₂ ∈ A₂, H = tensorHyperplane H₁ H₂ }

/-- **MathOverflow #158015**: For all finite simple graphs `G₁` on `Fin n₁` and `G₂` on `Fin n₂`,
the tensor product arrangement `A(G₁) ⊗ A(G₂)` in `(Fin n₁ → ℝ) ⊗[ℝ] (Fin n₂ → ℝ)` is linearly
isomorphic to the graphic arrangement `A(G)` of some finite simple graph `G`. -/
theorem main :
    ∀ (n₁ n₂ : ℕ) (G₁ : SimpleGraph (Fin n₁)) (G₂ : SimpleGraph (Fin n₂)),
      ∃ (m : ℕ) (G : SimpleGraph (Fin m))
        (e : ((Fin n₁ → ℝ) ⊗[ℝ] (Fin n₂ → ℝ)) ≃ₗ[ℝ] (Fin m → ℝ)),
        Submodule.map e.toLinearMap ''
          tensorArrangement (graphicArrangement G₁) (graphicArrangement G₂) =
          graphicArrangement G := by
  sorry

end OMA.S_mo_158015
