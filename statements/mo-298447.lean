import Mathlib

/-! # Operads and their applications to define homomorphisms
Source: https://mathoverflow.net/questions/298447

The Lie structure alone does not specify two dialgebra products. If none are
prescribed we may give the derivation space the zero products. In fact for
ANY chosen associative dialgebra structure there the zero linear map is a
homomorphism. Nonzero maps cannot always be demanded (rational field example).
-/
namespace OMA.S_mo_298447

structure Di (k V : Type*) [Field k] [AddCommGroup V] [Module k V] where
  L : V →ₗ[k] V →ₗ[k] V
  R : V →ₗ[k] V →ₗ[k] V
  a : ∀ x y z, L (L x y) z = L x (L y z)
  b : ∀ x y z, L x (L y z) = L x (R y z)
  c : ∀ x y z, L (R x y) z = R x (L y z)
  d : ∀ x y z, R (L x y) z = R (R x y) z
  e : ∀ x y z, R (R x y) z = R x (R y z)

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]

def Der (A : Di k V) : Submodule k (V →ₗ[k] V) where
  carrier := {f | (∀ x y, f (A.L x y) = A.L (f x) y + A.L x (f y)) ∧ (∀ x y, f (A.R x y) = A.R (f x) y + A.R x (f y))}
  zero_mem' := by simp
  add_mem' := by rintro f g ⟨fl,fr⟩ ⟨gl,gr⟩; constructor <;> intro x y <;> simp [fl,fr,gl,gr,add_comm,add_left_comm,add_assoc]
  smul_mem' := by rintro t f ⟨fl,fr⟩; constructor <;> intro x y <;> simp [fl,fr,smul_add]

def Preserves {W : Type*} [AddCommGroup W] [Module k W] (A : Di k V) (B : Di k W) (f : V →ₗ[k] W) :=
  (∀ x y, f (A.L x y) = B.L (f x) (f y)) ∧ (∀ x y, f (A.R x y) = B.R (f x) (f y))

def rationalDi : Di ℚ ℚ := ⟨LinearMap.mul ℚ ℚ, LinearMap.mul ℚ ℚ, mul_assoc, fun _ _ _ => rfl, mul_assoc, fun _ _ _ => rfl, mul_assoc⟩

theorem main : (∀ A : Di k V, Nonempty (Di k (Der A)) ∧
    ∀ B : Di k (Der A), Preserves A B 0) ∧
    (∀ f : ℚ →ₗ[ℚ] Der rationalDi, f = 0) := by sorry
end OMA.S_mo_298447
