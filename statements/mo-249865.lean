/-
MathOverflow 249865: Flatness for pushouts/amalgamations of rings
Source: https://mathoverflow.net/questions/249865
Credit: @Andyi955

Let R and T be unital (not necessarily commutative) rings with a common subring U,
such that R and T are flat as right U-modules. Must the pushout of R and T along U
in the category of unital rings be flat as a right R-module?
-/
import Mathlib.Algebra.Category.Ring.Colimits
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
import Mathlib.GroupTheory.FreeAbelianGroup
import Mathlib.GroupTheory.QuotientGroup.Basic

namespace OMA.S_mo_249865

/-- The subgroup of `FreeAbelianGroup (B × N)` defining the balanced tensor product `B ⊗_A N`,
where `B` is viewed as a right `A`-module via `b ↦ b * φ a`. -/
def tensorRel {A B : Type*} [Ring A] [Ring B] (φ : A →+* B)
    (N : Type*) [AddCommGroup N] [Module A N] : AddSubgroup (FreeAbelianGroup (B × N)) :=
  AddSubgroup.closure
    ({x | ∃ b₁ b₂ n, x = FreeAbelianGroup.of (b₁ + b₂, n) -
        FreeAbelianGroup.of (b₁, n) - FreeAbelianGroup.of (b₂, n)} ∪
     {x | ∃ b n₁ n₂, x = FreeAbelianGroup.of (b, n₁ + n₂) -
        FreeAbelianGroup.of (b, n₁) - FreeAbelianGroup.of (b, n₂)} ∪
     {x | ∃ b a n, x = FreeAbelianGroup.of (b * φ a, n) -
        FreeAbelianGroup.of (b, a • n)})

/-- The balanced tensor product `B ⊗_A N` of `B` (as a right `A`-module via `φ`)
with a left `A`-module `N`. -/
abbrev BalancedTensor {A B : Type*} [Ring A] [Ring B] (φ : A →+* B)
    (N : Type*) [AddCommGroup N] [Module A N] : Type _ :=
  FreeAbelianGroup (B × N) ⧸ tensorRel φ N

/-- The induced additive map `B ⊗_A N₁ →+ B ⊗_A N₂` for a left `A`-linear map `f : N₁ →ₗ[A] N₂`. -/
def mapBalancedTensor {A B N₁ N₂ : Type*} [Ring A] [Ring B] (φ : A →+* B)
    [AddCommGroup N₁] [AddCommGroup N₂] [Module A N₁] [Module A N₂]
    (f : N₁ →ₗ[A] N₂) : BalancedTensor φ N₁ →+ BalancedTensor φ N₂ :=
  QuotientAddGroup.lift (tensorRel φ N₁)
    ((QuotientAddGroup.mk' (tensorRel φ N₂)).comp
      (FreeAbelianGroup.map (Prod.map id f))) <| by
    intro x hx
    have hle : tensorRel φ N₁ ≤ ((QuotientAddGroup.mk' (tensorRel φ N₂)).comp
        (FreeAbelianGroup.map (Prod.map id f))).ker := by
      rw [tensorRel, AddSubgroup.closure_le]
      rintro y ((⟨b₁, b₂, n, rfl⟩ | ⟨b, n₁, n₂, rfl⟩) | ⟨b, a, n, rfl⟩)
      · rw [SetLike.mem_coe, AddMonoidHom.mem_ker, AddMonoidHom.comp_apply,
          QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff]
        simp only [map_sub, FreeAbelianGroup.map_of_apply, Prod.map_apply, id_eq]
        exact AddSubgroup.subset_closure (Or.inl (Or.inl ⟨b₁, b₂, f n, rfl⟩))
      · rw [SetLike.mem_coe, AddMonoidHom.mem_ker, AddMonoidHom.comp_apply,
          QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff]
        simp only [map_sub, FreeAbelianGroup.map_of_apply, Prod.map_apply, id_eq, map_add]
        exact AddSubgroup.subset_closure (Or.inl (Or.inr ⟨b, f n₁, f n₂, rfl⟩))
      · rw [SetLike.mem_coe, AddMonoidHom.mem_ker, AddMonoidHom.comp_apply,
          QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff]
        simp only [map_sub, FreeAbelianGroup.map_of_apply, Prod.map_apply, id_eq, map_smul]
        exact AddSubgroup.subset_closure (Or.inr ⟨b, a, f n, rfl⟩)
    exact hle hx

/-- A ring homomorphism `φ : A →+* B` makes `B` flat as a right `A`-module if tensoring on the
left with `B` over `A` preserves injective homomorphisms of left `A`-modules. -/
def IsRightFlat {A B : Type} [Ring A] [Ring B] (φ : A →+* B) : Prop :=
  ∀ (N₁ N₂ : Type) [AddCommGroup N₁] [AddCommGroup N₂] [Module A N₁] [Module A N₂]
    (f : N₁ →ₗ[A] N₂), Function.Injective f → Function.Injective (mapBalancedTensor φ f)

/-- If `R` and `T` are unital rings with a common subring `U` such that `R` and `T` are flat as
right `U`-modules, then the pushout `P` of `R` and `T` along `U` in the category of unital rings
is flat as a right `R`-module. -/
theorem main :
    ∀ (U R T P : Type) [Ring U] [Ring R] [Ring T] [Ring P]
      (iR : U →+* R) (iT : U →+* T) (jR : R →+* P) (jT : T →+* P),
      Function.Injective iR →
      Function.Injective iT →
      IsRightFlat iR →
      IsRightFlat iT →
      CategoryTheory.IsPushout
        (RingCat.ofHom iR) (RingCat.ofHom iT) (RingCat.ofHom jR) (RingCat.ofHom jT) →
      IsRightFlat jR := by
  sorry

end OMA.S_mo_249865
