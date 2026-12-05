import Mathlib.Algebra.Module.Injective
import Mathlib.Algebra.Module.Projective
import Mathlib.RingTheory.Finiteness.Defs
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughProjectives

/-!
# MathOverflow 269089: Ext in a selfinjective algebra

Source: https://mathoverflow.net/questions/269089
Credit: @scipher888

Question: Let `A` be a finite-dimensional self-injective `K`-algebra, and let `M` be a
finitely generated indecomposable non-projective left `A`-module. Let `ν(M) = D Hom_A(M, A)`
be the Nakayama functor (where `D = Hom_K(-, K)`). If `Ext_A^i(ν(M), M) ≠ 0` for some `i > 0`,
must `Ext_A^j(M, M) ≠ 0` for some `j > 0`?
-/

namespace OMA.S_mo_269089

open CategoryTheory CategoryTheory.Abelian

/-- Right multiplication by `a ∈ A` on `M →ₗ[A] A`. -/
def rightMulHom (A : Type) [Ring A] (M : Type) [AddCommGroup M] [Module A M]
    (a : A) (f : M →ₗ[A] A) : M →ₗ[A] A where
  toFun m := f m * a
  map_add' x y := by simp [add_mul]
  map_smul' r x := by simp [mul_assoc]

/-- The `K`-vector space structure on `M →ₗ[A] A` induced by `K → Z(A)`. -/
def homKModule (K : Type) [Field K] (A : Type) [Ring A] [Algebra K A]
    (M : Type) [AddCommGroup M] [Module A M] : Module K (M →ₗ[A] A) where
  smul c f := rightMulHom A M (algebraMap K A c) f
  one_smul f := by ext m; change f m * algebraMap K A 1 = f m; simp
  mul_smul c₁ c₂ f := by
    ext m
    change f m * algebraMap K A (c₁ * c₂) = f m * algebraMap K A c₂ * algebraMap K A c₁
    rw [map_mul, mul_assoc, Algebra.commutes, ← mul_assoc]
  smul_zero c := by ext m; change (0 : A) * algebraMap K A c = 0; simp
  smul_add c f g := by ext m; change (f m + g m) * algebraMap K A c = f m * algebraMap K A c + g m * algebraMap K A c; rw [add_mul]
  add_smul c₁ c₂ f := by ext m; change f m * algebraMap K A (c₁ + c₂) = f m * algebraMap K A c₁ + f m * algebraMap K A c₂; rw [map_add, mul_add]
  zero_smul f := by ext m; change f m * algebraMap K A 0 = 0; simp

/-- Underlying type of the Nakayama functor `ν(M) = Hom_K(Hom_A(M, A), K)`. -/
abbrev Nakayama (K : Type) [Field K] (A : Type) [Ring A] [Algebra K A]
    (M : Type) [AddCommGroup M] [Module A M] : Type :=
  @LinearMap K K _ _ (RingHom.id K) (M →ₗ[A] A) K _ _ (homKModule K A M) _

/-- Left `A`-module structure on `ν(M) = D Hom_A(M, A)` via `(a • φ)(f) = φ(m ↦ f(m) * a)`. -/
instance nakayamaModule (K : Type) [Field K] (A : Type) [Ring A] [Algebra K A]
    (M : Type) [AddCommGroup M] [Module A M] : Module A (Nakayama K A M) :=
  letI : Module K (M →ₗ[A] A) := homKModule K A M
  { smul := fun a φ =>
      { toFun := fun f => φ (rightMulHom A M a f)
        map_add' := fun f g => by
          have h : rightMulHom A M a (f + g) = rightMulHom A M a f + rightMulHom A M a g := by
            ext m; simp [rightMulHom, add_mul]
          rw [h, map_add]
        map_smul' := fun c f => by
          have h : rightMulHom A M a (rightMulHom A M (algebraMap K A c) f) =
              rightMulHom A M (algebraMap K A c) (rightMulHom A M a f) := by
            ext m
            change f m * algebraMap K A c * a = f m * a * algebraMap K A c
            rw [mul_assoc, Algebra.commutes, ← mul_assoc]
          exact (congrArg φ h).trans (φ.map_smul' c (rightMulHom A M a f)) }
    one_smul := fun φ => by
      ext f
      have h : rightMulHom A M 1 f = f := by ext m; simp [rightMulHom]
      exact congrArg φ h
    mul_smul := fun a b φ => by
      ext f
      have h : rightMulHom A M (a * b) f = rightMulHom A M b (rightMulHom A M a f) := by
        ext m; simp [rightMulHom, mul_assoc]
      exact congrArg φ h
    smul_zero := fun a => by ext f; rfl
    smul_add := fun a φ ψ => by ext f; rfl
    add_smul := fun a b φ => by
      ext f
      have h : rightMulHom A M (a + b) f = rightMulHom A M a f + rightMulHom A M b f := by
        ext m; simp [rightMulHom, mul_add]
      exact (congrArg φ h).trans (map_add φ _ _)
    zero_smul := fun φ => by
      ext f
      have h : rightMulHom A M 0 f = 0 := by ext m; simp [rightMulHom]
      exact (congrArg φ h).trans (map_zero φ) }

/-- A module `M` is indecomposable if it is nontrivial and has no nontrivial direct sum
decomposition. -/
def IsIndecomposable (A : Type) [Ring A] (M : Type) [AddCommGroup M] [Module A M] : Prop :=
  Nontrivial M ∧ ∀ P Q : Submodule A M, IsCompl P Q → P = ⊥ ∨ Q = ⊥

set_option maxHeartbeats 400000 in
theorem main :
    ∀ (K : Type) [Field K] (A : Type) [Ring A] [Algebra K A] [Module.Finite K A]
      [Module.Injective A A]
      (M : Type) [AddCommGroup M] [Module A M] [Module.Finite A M],
      IsIndecomposable A M →
      ¬ Module.Projective A M →
      letI : HasExt.{0} (ModuleCat.{0} A) := hasExt_of_enoughProjectives.{0} (ModuleCat.{0} A)
      (∃ i : ℕ, 0 < i ∧
        Nontrivial (Ext.{0} (ModuleCat.of A (Nakayama K A M)) (ModuleCat.of A M) i)) →
      ∃ j : ℕ, 0 < j ∧
        Nontrivial (Ext.{0} (ModuleCat.of A M) (ModuleCat.of A M) j) := by
  sorry

end OMA.S_mo_269089
