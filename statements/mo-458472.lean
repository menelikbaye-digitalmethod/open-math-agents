import Mathlib

/-! # Connections in non-commutative geometry
https://mathoverflow.net/questions/458472 -/

universe u
namespace OMA.S_mo_458472

open scoped TensorProduct

variable (K A M : Type u) [CommRing K] [Ring A] [Algebra K A]
  [AddCommGroup M] [Module A M] [Module K M] [IsScalarTower K A M]

/-- Multiplication on the induced left module. Its kernel is the universal
one-form target `Ω¹A ⊗[A] M`, in the kernel model. -/
def mult : A ⊗[K] M →ₗ[A] M := TensorProduct.AlgebraTensorModule.lift
  (LinearMap.toSpanSingleton A _ (LinearMap.id : M →ₗ[K] M))

/-- An A-linear section of the multiplication map. -/
def Splits : Prop := ∃ s : M →ₗ[A] A ⊗[K] M, ∀ m, mult K A M (s m) = m

/-- Universal Leibniz rule, using `da = 1 ⊗ a - a ⊗ 1`. -/
def IsConnection (D : M →ₗ[K] A ⊗[K] M) : Prop :=
  (∀ m, mult K A M (D m) = 0) ∧
  ∀ (a : A) m, D (a • m) = a • D m +
    ((1 : A) ⊗ₜ[K] (a • m) - a ⊗ₜ[K] m)

/-- A map with image in the kernel is equivalently a map to the one-form target. -/
def HasConnection : Prop := ∃ D, IsConnection K A M D

/-- Projectivity relative to epimorphisms split over the base. -/
def RelativeProjective : Prop := ∀ (X Y : Type u)
  [AddCommGroup X] [Module A X] [Module K X] [IsScalarTower K A X]
  [AddCommGroup Y] [Module A Y] [Module K Y] [IsScalarTower K A Y]
  (p : X →ₗ[A] Y) (f : M →ₗ[A] Y),
  (∃ t : Y →ₗ[K] X, ∀ y, p (t y) = y) →
  ∃ g : M →ₗ[A] X, ∀ m, p (g m) = f m

theorem main :
    (∀ (K A M : Type u) [CommRing K] [Ring A] [Algebra K A]
      [AddCommGroup M] [Module A M] [Module K M] [IsScalarTower K A M],
      (HasConnection K A M ↔ Splits K A M) ∧
      (Splits K A M ↔ RelativeProjective K A M)) ∧
    (∀ (K A M : Type u) [Field K] [Ring A] [Algebra K A]
      [AddCommGroup M] [Module A M] [Module K M] [IsScalarTower K A M],
      (HasConnection K A M ↔ Module.Projective A M) ∧
      (∀ (P : ℕ → Type u) [∀ n, AddCommGroup (P n)] [∀ n, Module A (P n)]
        [∀ n, Module K (P n)] [∀ n, IsScalarTower K A (P n)],
        (∀ n, Module.Projective A (P n)) →
        ∃ D : ∀ n, P n →ₗ[K] A ⊗[K] P n, ∀ n, IsConnection K A (P n) (D n)) ∧
      (∀ (P₀ P₁ : Type u) [AddCommGroup P₀] [Module A P₀] [Module K P₀]
        [IsScalarTower K A P₀] [AddCommGroup P₁] [Module A P₁] [Module K P₁]
        [IsScalarTower K A P₁] (d : P₁ →ₗ[A] P₀) (q : P₀ →ₗ[A] M),
        Function.Exact d q → Function.Surjective q →
        ∀ (D₀ : P₀ →ₗ[K] A ⊗[K] P₀) (D₁ : P₁ →ₗ[K] A ⊗[K] P₁),
          IsConnection K A P₀ D₀ → IsConnection K A P₁ D₁ →
          (∃ B : P₁ →ₗ[A] A ⊗[K] P₀, ∀ x,
            B x = D₀ (d x) - TensorProduct.map LinearMap.id (d.restrictScalars K) (D₁ x)) ∧
          ( (∀ x, D₀ (d x) = TensorProduct.map LinearMap.id (d.restrictScalars K) (D₁ x)) →
            ∃ D : M →ₗ[K] A ⊗[K] M, IsConnection K A M D ∧
              ∀ x, D (q x) = TensorProduct.map LinearMap.id (q.restrictScalars K) (D₀ x)))) := by sorry

end OMA.S_mo_458472
