import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Data.Complex.Basic
import Mathlib.RepresentationTheory.Irreducible

/-!
# Branching of anti-symmetric part of product of irreducible representations

Source: https://mathoverflow.net/questions/303066 (Raphael J.F. Berger, 18 June 2018).

Let $V_\sigma, V_\rho$ be irreducible representations of a finite group $G$ and
$V_{\sigma'}, V_{\rho_1'}, V_{\rho_2'}$ be irreducible representations of a subgroup $G' \le G$,
and let $[\cdot]^-$ denote the antisymmetric part of a tensor product, such that
$$(V_\sigma)|_{G'} = V_{\sigma'}, \qquad (V_\rho)|_{G'} = V_{\rho_1'} \oplus V_{\rho_2'}, \qquad V_\sigma \subseteq [V_\rho \otimes V_\rho]^-.$$
Does then the containment
$$V_{\sigma'} \subseteq V_{\rho_1'} \otimes V_{\rho_2'}$$
hold as well?

Formalized for finite-dimensional complex representations (using Mathlib's `Representation.IsIrreducible`,
which rules out the zero-dimensional space), with restriction equivalences via `Representation.Equiv`
and subrepresentation containment via injective `Representation.IntertwiningMap` embeddings.
Excluded: the open-ended follow-up question in `EDIT 1` regarding 3D point groups.
-/

namespace OMA.S_mo_303066

/-- The antisymmetric subrepresentation `[V ⊗ V]^-` of `ρ ⊗ ρ`, consisting of tensors `v ∈ V ⊗[ℂ] V`
satisfying `swap v = -v` (equivalently `swap v + v = 0`). -/
noncomputable def antisymmSubrep {G V : Type*} [Monoid G] [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V) : Subrepresentation (ρ.tprod ρ) where
  toSubmodule := LinearMap.ker ((TensorProduct.comm ℂ V V).toLinearMap + LinearMap.id)
  apply_mem_toSubmodule g v hv := by
    rw [LinearMap.mem_ker, LinearMap.add_apply, LinearMap.id_apply, LinearEquiv.coe_coe] at hv ⊢
    have hcomm :
        (TensorProduct.comm ℂ V V).toLinearMap ∘ₗ TensorProduct.map (ρ g) (ρ g) =
          TensorProduct.map (ρ g) (ρ g) ∘ₗ (TensorProduct.comm ℂ V V).toLinearMap :=
      TensorProduct.ext' fun x y => by simp [TensorProduct.comm_tmul]
    have h1 : TensorProduct.comm ℂ V V ((ρ.tprod ρ) g v) =
        (ρ.tprod ρ) g (TensorProduct.comm ℂ V V v) :=
      LinearMap.congr_fun hcomm v
    rw [h1, ← map_add, hv, map_zero]

/-- If `σ, ρ` are finite-dimensional irreducible complex representations of a finite group `G`,
and `σ', ρ1', ρ2'` are finite-dimensional irreducible complex representations of a subgroup `G' ≤ G`
with `σ|_{G'} ≃ σ'`, `ρ|_{G'} ≃ ρ1' ⊕ ρ2'`, and `σ ↪ [ρ ⊗ ρ]^-`, then `σ' ↪ ρ1' ⊗ ρ2'`. -/
theorem main :
    ∀ (G : Type) [Group G] [Finite G] (G' : Subgroup G)
      (Vσ Vρ Vσ' Vρ1' Vρ2' : Type)
      [AddCommGroup Vσ] [Module ℂ Vσ] [FiniteDimensional ℂ Vσ]
      [AddCommGroup Vρ] [Module ℂ Vρ] [FiniteDimensional ℂ Vρ]
      [AddCommGroup Vσ'] [Module ℂ Vσ'] [FiniteDimensional ℂ Vσ']
      [AddCommGroup Vρ1'] [Module ℂ Vρ1'] [FiniteDimensional ℂ Vρ1']
      [AddCommGroup Vρ2'] [Module ℂ Vρ2'] [FiniteDimensional ℂ Vρ2']
      (σ : Representation ℂ G Vσ) (ρ : Representation ℂ G Vρ)
      (σ' : Representation ℂ G' Vσ') (ρ1' : Representation ℂ G' Vρ1')
      (ρ2' : Representation ℂ G' Vρ2'),
      Representation.IsIrreducible σ →
      Representation.IsIrreducible ρ →
      Representation.IsIrreducible σ' →
      Representation.IsIrreducible ρ1' →
      Representation.IsIrreducible ρ2' →
      Nonempty (Representation.Equiv (σ.comp G'.subtype) σ') →
      Nonempty (Representation.Equiv (ρ.comp G'.subtype) (ρ1'.prod ρ2')) →
      (∃ f : σ.IntertwiningMap (antisymmSubrep ρ).toRepresentation, Function.Injective f) →
      (∃ f : σ'.IntertwiningMap (ρ1'.tprod ρ2'), Function.Injective f) := by
  sorry

end OMA.S_mo_303066
