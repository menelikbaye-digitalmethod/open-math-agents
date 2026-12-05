import Mathlib

/-!
# Decomposition of a complexified `L`-vector space according to embeddings

Source: https://mathoverflow.net/questions/134604
Credit: @Andyi955

Let `L / ℚ` be a finite field extension and let `V` be a finite-dimensional `ℚ`-vector space
equipped with a compatible `L`-vector space structure. Complexifying `V` yields a decomposition
`ℂ ⊗_ℚ V = ⨁_{σ ∈ Hom(L, ℂ)} V_σ` into simultaneous eigenspaces for the action of `L`, where
`V_σ = {w ∈ ℂ ⊗_ℚ V | ∀ a ∈ L, (id_ℂ ⊗ (a • ·)) w = σ(a) • w}`.

MathOverflow #134604 asks:
(A) how to understand this decomposition via the canonical isomorphism
    `ℂ ⊗_ℚ L ≃ ℂ^{Hom(L, ℂ)}`, and
(B) whether all summands `V_σ` have the same complex dimension and how to prove it.

## Encoding

* We represent the complexification `V ⊗_ℚ ℂ` using Mathlib's standard base-change convention
  `ℂ ⊗[ℚ] V`, which carries canonical `Module ℂ (ℂ ⊗[ℚ] V)` and `Algebra ℂ (ℂ ⊗[ℚ] L)` instances
  (and is canonically isomorphic to `V ⊗[ℚ] ℂ` via `TensorProduct.comm`).
* Compatibility of the `ℚ`- and `L`-vector space structures on `V` is recorded by
  `[IsScalarTower ℚ L V]` (which is in fact automatic over the prime field `ℚ`).
* Embeddings `Hom(L, ℂ)` are represented as ring homomorphisms `L →+* ℂ` (equivalently
  `ℚ`-algebra homomorphisms `L →ₐ[ℚ] ℂ` via `RingHom.toRatAlgHom`).
* `embeddingAlgHom L` is the canonical `ℂ`-algebra homomorphism
  `ℂ ⊗[ℚ] L →ₐ[ℂ] ((L →+* ℂ) → ℂ)` sending `z ⊗ₜ a` to `fun σ => z * σ a`.
* `eigenspace L V σ` is the `ℂ`-submodule `V_σ ⊆ ℂ ⊗[ℚ] V` of elements on which each `a : L`
  (acting on the right tensor factor via `LinearMap.baseChange ℂ (DistribSMul.toLinearMap ℚ V a)`)
  acts as scalar multiplication by `σ a : ℂ`.
* The internal direct sum decomposition `ℂ ⊗[ℚ] V = ⨁_{σ : L →+* ℂ} V_σ` is expressed by
  `DirectSum.IsInternal (eigenspace L V)`.
* Equal complex dimension of all `V_σ` is expressed in the sharp form
  `∀ σ : L →+* ℂ, Module.finrank ℂ (eigenspace L V σ) = Module.finrank L V`, which immediately
  implies `Module.finrank ℂ (eigenspace L V σ₁) = Module.finrank ℂ (eigenspace L V σ₂)` for all
  `σ₁, σ₂ : L →+* ℂ`.
-/

namespace OMA.S_mo_134604

open scoped TensorProduct

/-- The canonical `ℂ`-algebra homomorphism `ℂ ⊗[ℚ] L →ₐ[ℂ] ((L →+* ℂ) → ℂ)` mapping
`z ⊗ₜ[ℚ] a` to `fun σ => z * σ a`. -/
noncomputable def embeddingAlgHom (L : Type) [Field L] [Algebra ℚ L] :
    ℂ ⊗[ℚ] L →ₐ[ℂ] ((L →+* ℂ) → ℂ) :=
  Algebra.TensorProduct.lift
    (Algebra.ofId ℂ ((L →+* ℂ) → ℂ))
    (AlgHom.pi (fun σ : L →+* ℂ => σ.toRatAlgHom))
    (fun _ _ => Commute.all _ _)

/-- The `σ`-eigenspace `V_σ ⊆ ℂ ⊗[ℚ] V` for an embedding `σ : L →+* ℂ`: the `ℂ`-submodule of
elements on which each `a : L` (acting on `V`) acts as scalar multiplication by `σ a`. -/
noncomputable def eigenspace (L V : Type) [Field L] [Algebra ℚ L]
    [AddCommGroup V] [Module ℚ V] [Module L V] [IsScalarTower ℚ L V]
    (σ : L →+* ℂ) : Submodule ℂ (ℂ ⊗[ℚ] V) where
  carrier := {w | ∀ a : L, LinearMap.baseChange ℂ (DistribSMul.toLinearMap ℚ V a) w = σ a • w}
  zero_mem' := fun a => by simp
  add_mem' := fun {x y} hx hy a => by rw [map_add, hx a, hy a, smul_add]
  smul_mem' := fun c {x} hx a => by rw [map_smul, hx a, smul_comm]

/-- **MathOverflow #134604**: For every finite field extension `L / ℚ` and every finite-dimensional
`ℚ`-vector space `V` equipped with a compatible `L`-vector space structure:
1. The canonical `ℂ`-algebra homomorphism `embeddingAlgHom L : ℂ ⊗[ℚ] L →ₐ[ℂ] ((L →+* ℂ) → ℂ)` is
   bijective (an isomorphism of `ℂ`-algebras).
2. `ℂ ⊗[ℚ] V` is the internal direct sum of the eigenspaces `eigenspace L V σ` over all
   embeddings `σ : L →+* ℂ`.
3. Every eigenspace `eigenspace L V σ` has the same complex dimension, equal to
   `Module.finrank L V`. -/
theorem main :
    ∀ (L V : Type) [Field L] [Algebra ℚ L] [Module.Finite ℚ L]
      [AddCommGroup V] [Module ℚ V] [Module.Finite ℚ V]
      [Module L V] [IsScalarTower ℚ L V] [DecidableEq (L →+* ℂ)],
      Function.Bijective (embeddingAlgHom L) ∧
      DirectSum.IsInternal (eigenspace L V) ∧
      ∀ σ : L →+* ℂ, Module.finrank ℂ (eigenspace L V σ) = Module.finrank L V := by
  sorry

end OMA.S_mo_134604
