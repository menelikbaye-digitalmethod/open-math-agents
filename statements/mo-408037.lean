import Mathlib.LinearAlgebra.PiTensorProduct.Basis
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.RepresentationTheory.Basic

/-!
# Image of multiplication map in tensor powers of finite-dimensional ring

Source: https://mathoverflow.net/questions/408037

Let `R` be any commutative unital algebra of dimension `n` over a field of characteristic
greater than `n`. A basis indexed by `Fin n` records the dimension and supplies coordinates.
The top exterior power is embedded in the tensor power by alternation. The signed sum of
basis tensors is the image of a generator, so the multiplication image in the question
is the range of multiplication by this tensor.

The classification uses the central idempotents of the symmetric group algebra. For each
such idempotent, compare the rank of the matrix of multiplication by the alternating
tensor followed by its action on the tensor power with the rank of its multiplication
matrix on the group algebra. Both matrices use the given basis or the group basis.
In particular, the test only uses the multiplication table of `R` and data from the
symmetric group algebra that are independent of `R`. Maschke's theorem makes this
group algebra semisimple, so its center is a finite product of fields and has
finitely many idempotents.
-/

namespace OMA.S_mo_408037

open scoped BigOperators MonoidAlgebra TensorProduct
open Module

noncomputable section

abbrev Symmetric (n : ℕ) := Equiv.Perm (Fin n)

abbrev TensorPower (k R : Type*) [Field k] [AddCommMonoid R] [Module k R] (n : ℕ) :=
  ⨂[k] _ : Fin n, R

variable {k R : Type*} [Field k] [CommRing R] [Algebra k R] {n : ℕ}

def tensorAction : Representation k (Symmetric n) (TensorPower k R n) where
  toFun σ := (PiTensorProduct.reindex k (fun _ : Fin n ↦ R) σ).toLinearMap
  map_one' := by
    change (PiTensorProduct.reindex k (fun _ : Fin n ↦ R) (Equiv.refl (Fin n))).toLinearMap = _
    rw [PiTensorProduct.reindex_refl]
    rfl
  map_mul' σ τ := by
    change (PiTensorProduct.reindex k (fun _ : Fin n ↦ R) (τ.trans σ)).toLinearMap =
      (PiTensorProduct.reindex k (fun _ : Fin n ↦ R) τ ≪≫ₗ
        PiTensorProduct.reindex k (fun _ : Fin n ↦ R) σ).toLinearMap
    rw [PiTensorProduct.reindex_trans]

def signScalar (σ : Symmetric n) : k :=
  ((Equiv.Perm.sign σ : ℤˣ) : ℤ)

def alternatingTensor (b : Basis (Fin n) k R) : TensorPower k R n :=
  ∑ σ : Symmetric n, signScalar (k := k) σ • PiTensorProduct.tprod k (fun i ↦ b (σ i))

def tensorMul : TensorPower k R n →ₗ[k] TensorPower k R n →ₗ[k] TensorPower k R n :=
  PiTensorProduct.map₂ (fun _ : Fin n ↦ LinearMap.mul k R)

def alternatingMul (b : Basis (Fin n) k R) : TensorPower k R n →ₗ[k] TensorPower k R n :=
  tensorMul (alternatingTensor b)

def HasRegularImage (b : Basis (Fin n) k R) : Prop :=
  ∃ f : k[Symmetric n] ≃ₗ[k] LinearMap.range (alternatingMul b),
    ∀ (σ : Symmetric n) (x : k[Symmetric n]),
      (f (MonoidAlgebra.of k (Symmetric n) σ * x) : TensorPower k R n) =
        tensorAction σ (f x : TensorPower k R n)

def tensorMatrix (b : Basis (Fin n) k R) (e : k[Symmetric n]) :
    Matrix (Fin n → Fin n) (Fin n → Fin n) k :=
  fun a c ↦ ∑ σ : Symmetric n, signScalar (k := k) σ *
    ∑ π : Symmetric n, e.coeff π *
      ∏ i : Fin n, b.repr (b (σ (π.symm i)) * b (c (π.symm i))) (a i)

def regularMatrix (e : k[Symmetric n]) : Matrix (Symmetric n) (Symmetric n) k :=
  let B := MonoidAlgebra.basis (Symmetric n) k
  LinearMap.toMatrix B B (LinearMap.mulLeft k e)

theorem main :
    ∀ (n : ℕ) (k R : Type*) [Field k] [CommRing R] [Algebra k R]
      (b : Basis (Fin n) k R), n < ringChar k →
      (HasRegularImage b ↔
        ∀ e : k[Symmetric n], e * e = e → (∀ a, e * a = a * e) →
          (tensorMatrix b e).rank = (regularMatrix e).rank) := by sorry

end

end OMA.S_mo_408037
