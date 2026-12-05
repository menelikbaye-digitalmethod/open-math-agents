import Mathlib

/-!
# A problem on 2 Lie (co)homology group and central extension

Source: https://mathoverflow.net/questions/58611
Credit: @ren l

For a Lie algebra `L` over a field `k` (in particular, a perfect Lie algebra over
`ℂ`), the question asks:
1. Can one determine the second Lie cohomology `H^2(L, k)` directly from the second
   Lie homology `H_2(L, k)`? Answer: Yes — there is a canonical `k`-linear
   isomorphism `H^2(L, k) ≃ₗ[k] Module.Dual k (H_2(L, k))`.
2. In the definition of a universal central extension `(Ltilde, α)` of `L`, can
   arbitrary central extensions `(L', β)` in the universal property be replaced by
   one-dimensional central extensions (`Module.finrank k (LinearMap.ker β) = 1`)?
   Answer: Yes — the universal property with respect to all 1-dimensional central
   extensions implies the full universal property with respect to all central
   extensions `(L', β)` (of arbitrary dimension).

What is stated:
* Explicit Chevalley-Eilenberg degree-2 chain complex `Ext3 k L → Ext2 k L → L`
  defining `LieHomology2 k L` and its dual cochain complex defining
  `LieCohomology2 k L`.
* Part 1: `Nonempty (LieCohomology2 k L ≃ₗ[k] Module.Dual k (LieHomology2 k L))`
  for every Lie algebra `L` over any field `k`.
* Part 2: For any central extension `α : Ltilde →ₗ⁅k⁆ L`, if `α` satisfies the
  universal lifting property for all 1-dimensional central extensions `β₁ : L₁ →ₗ⁅k⁆ L`,
  then `α` satisfies the universal lifting property for every central extension
  `β : L' →ₗ⁅k⁆ L`.
-/

namespace OMA.S_mo_58611

/-- Diagonal submodule spanned by `x ⊗ₜ x` inside `L ⊗[k] L`. -/
noncomputable def ext2Rel (k L : Type) [Field k] [LieRing L] [LieAlgebra k L] :
    Submodule k (TensorProduct k L L) :=
  Submodule.span k {t | ∃ x : L, t = TensorProduct.tmul k x x}

/-- Second exterior power `Λ² L` of a Lie algebra `L` over a field `k`. -/
abbrev Ext2 (k L : Type) [Field k] [LieRing L] [LieAlgebra k L] : Type :=
  TensorProduct k L L ⧸ ext2Rel k L

/-- Submodule spanned by repeated-factor tensors inside `(L ⊗[k] L) ⊗[k] L`. -/
noncomputable def ext3Rel (k L : Type) [Field k] [LieRing L] [LieAlgebra k L] :
    Submodule k (TensorProduct k (TensorProduct k L L) L) :=
  Submodule.span k
    {t | (∃ x z : L, t = TensorProduct.tmul k (TensorProduct.tmul k x x) z) ∨
         (∃ x y : L, t = TensorProduct.tmul k (TensorProduct.tmul k x y) y) ∨
         (∃ x y : L, t = TensorProduct.tmul k (TensorProduct.tmul k x y) x)}

/-- Third exterior power `Λ³ L` of a Lie algebra `L` over a field `k`. -/
abbrev Ext3 (k L : Type) [Field k] [LieRing L] [LieAlgebra k L] : Type :=
  TensorProduct k (TensorProduct k L L) L ⧸ ext3Rel k L

/-- Chevalley-Eilenberg boundary map `d₂ : Λ² L →ₗ[k] L`, `x ∧ y ↦ ⁅x, y⁆`. -/
noncomputable def ceBoundary2 (k L : Type) [Field k] [LieRing L] [LieAlgebra k L] :
    Ext2 k L →ₗ[k] L :=
  Submodule.liftQ (ext2Rel k L)
    (TensorProduct.lift
      (LinearMap.mk₂ k (fun x y : L => ⁅x, y⁆)
        (fun x y z => add_lie x y z)
        (fun c x y => smul_lie c x y)
        (fun x y z => lie_add x y z)
        (fun c x y => lie_smul c x y)))
    (Submodule.span_le.mpr fun t ht => by
      rcases ht with ⟨x, rfl⟩
      simp [LinearMap.mem_ker])

/-- Raw Chevalley-Eilenberg boundary map on `(L ⊗[k] L) ⊗[k] L →ₗ[k] Λ² L`. -/
noncomputable def ceBoundary3Raw (k L : Type) [Field k] [LieRing L] [LieAlgebra k L] :
    TensorProduct k (TensorProduct k L L) L →ₗ[k] Ext2 k L :=
  TensorProduct.lift (TensorProduct.lift
    (LinearMap.mk₂ k
      (fun x y : L =>
        { toFun := fun z : L =>
            (ext2Rel k L).mkQ (TensorProduct.tmul k ⁅x, y⁆ z) +
            (ext2Rel k L).mkQ (TensorProduct.tmul k ⁅y, z⁆ x) +
            (ext2Rel k L).mkQ (TensorProduct.tmul k ⁅z, x⁆ y)
          map_add' := fun z₁ z₂ => by
            simp only [lie_add, add_lie, TensorProduct.tmul_add, TensorProduct.add_tmul, map_add]
            abel
          map_smul' := fun c z => by
            simp only [lie_smul, smul_lie, TensorProduct.tmul_smul, ← TensorProduct.smul_tmul',
              map_smul, smul_add, RingHom.id_apply] })
      (fun x₁ x₂ y => by
        ext z
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply,
          add_lie, lie_add, TensorProduct.add_tmul, TensorProduct.tmul_add, map_add]
        abel)
      (fun c x y => by
        ext z
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply,
          smul_lie, lie_smul, ← TensorProduct.smul_tmul', TensorProduct.tmul_smul,
          map_smul, smul_add])
      (fun x y₁ y₂ => by
        ext z
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply,
          lie_add, add_lie, TensorProduct.add_tmul, TensorProduct.tmul_add, map_add]
        abel)
      (fun c x y => by
        ext z
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply,
          lie_smul, smul_lie, ← TensorProduct.smul_tmul', TensorProduct.tmul_smul,
          map_smul, smul_add])))

/-- Chevalley-Eilenberg boundary map `d₃ : Λ³ L →ₗ[k] Λ² L`. -/
noncomputable def ceBoundary3 (k L : Type) [Field k] [LieRing L] [LieAlgebra k L] :
    Ext3 k L →ₗ[k] Ext2 k L :=
  Submodule.liftQ (ext3Rel k L) (ceBoundary3Raw k L)
    (Submodule.span_le.mpr fun t ht => by
      rcases ht with ⟨x, z, rfl⟩ | ⟨x, y, rfl⟩ | ⟨x, y, rfl⟩
      · change (ext2Rel k L).mkQ (TensorProduct.tmul k ⁅x, x⁆ z) +
          (ext2Rel k L).mkQ (TensorProduct.tmul k ⁅x, z⁆ x) +
          (ext2Rel k L).mkQ (TensorProduct.tmul k ⁅z, x⁆ x) = 0
        rw [lie_self, TensorProduct.zero_tmul, map_zero, zero_add,
          ← map_add, ← TensorProduct.add_tmul, ← lie_skew x z, neg_add_cancel,
          TensorProduct.zero_tmul, map_zero]
      · change (ext2Rel k L).mkQ (TensorProduct.tmul k ⁅x, y⁆ y) +
          (ext2Rel k L).mkQ (TensorProduct.tmul k ⁅y, y⁆ x) +
          (ext2Rel k L).mkQ (TensorProduct.tmul k ⁅y, x⁆ y) = 0
        rw [lie_self, TensorProduct.zero_tmul, map_zero, add_zero,
          ← map_add, ← TensorProduct.add_tmul, ← lie_skew x y, neg_add_cancel,
          TensorProduct.zero_tmul, map_zero]
      · change (ext2Rel k L).mkQ (TensorProduct.tmul k ⁅x, y⁆ x) +
          (ext2Rel k L).mkQ (TensorProduct.tmul k ⁅y, x⁆ x) +
          (ext2Rel k L).mkQ (TensorProduct.tmul k ⁅x, x⁆ y) = 0
        rw [lie_self, TensorProduct.zero_tmul, map_zero, add_zero,
          ← map_add, ← TensorProduct.add_tmul, ← lie_skew x y, neg_add_cancel,
          TensorProduct.zero_tmul, map_zero])

/-- Second Lie algebra homology `H₂(L, k) = ker d₂ / im d₃`, realized as the
image of `ker d₂` inside `Λ² L ⧸ im d₃`. -/
abbrev LieHomology2 (k L : Type) [Field k] [LieRing L] [LieAlgebra k L] : Type :=
  ↥((LinearMap.ker (ceBoundary2 k L)).map (LinearMap.range (ceBoundary3 k L)).mkQ)

/-- Second Lie algebra cohomology `H²(L, k) = ker d₃* / im d₂*`, realized as the
image of `ker d₃*` inside `(Λ² L)* ⧸ im d₂*`. -/
abbrev LieCohomology2 (k L : Type) [Field k] [LieRing L] [LieAlgebra k L] : Type :=
  ↥((LinearMap.ker (ceBoundary3 k L).dualMap).map
    (LinearMap.range (ceBoundary2 k L).dualMap).mkQ)

/-- A central extension of a Lie algebra `L` is a surjective Lie algebra homomorphism
whose kernel lies in the center. -/
def IsCentralExtension {k L L' : Type} [Field k] [LieRing L] [LieAlgebra k L]
    [LieRing L'] [LieAlgebra k L'] (β : L' →ₗ⁅k⁆ L) : Prop :=
  Function.Surjective β ∧ ∀ z : L', β z = 0 → ∀ u : L', ⁅z, u⁆ = 0

/-- Answer to both questions of MathOverflow 58611:
1. `H²(L, k)` is canonically `k`-linearly isomorphic to the dual of `H₂(L, k)`.
2. In the definition of a universal central extension, requiring the unique lifting
   property for all 1-dimensional central extensions implies the unique lifting
   property for all central extensions. -/
theorem main :
    (∀ (k L : Type) [Field k] [LieRing L] [LieAlgebra k L],
      Nonempty (LieCohomology2 k L ≃ₗ[k] Module.Dual k (LieHomology2 k L))) ∧
    (∀ (k L Ltilde : Type) [Field k] [LieRing L] [LieAlgebra k L]
        [LieRing Ltilde] [LieAlgebra k Ltilde] (α : Ltilde →ₗ⁅k⁆ L),
      IsCentralExtension α →
      (∀ (L₁ : Type) [LieRing L₁] [LieAlgebra k L₁] (β₁ : L₁ →ₗ⁅k⁆ L),
        IsCentralExtension β₁ →
        Module.finrank k (LinearMap.ker β₁.toLinearMap) = 1 →
        ∃! γ : Ltilde →ₗ⁅k⁆ L₁, β₁.comp γ = α) →
      ∀ (L' : Type) [LieRing L'] [LieAlgebra k L'] (β : L' →ₗ⁅k⁆ L),
        IsCentralExtension β →
        ∃! γ : Ltilde →ₗ⁅k⁆ L', β.comp γ = α) := by
  sorry

end OMA.S_mo_58611
