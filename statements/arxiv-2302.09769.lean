import Mathlib

/-!
# Abelian extensions and braidings of set-theoretical type

Question 1.8 of Shi, arXiv:2302.09769. The set-theoretical condition is
Definition 2.6, and the question quantifies over all finite-dimensional
Yetter–Drinfeld modules as in Remark 2.7. An abelian Hopf extension has a
commutative kernel Hopf algebra and a cocommutative quotient Hopf algebra.
-/

open scoped TensorProduct
open Coalgebra TensorProduct

namespace OMA.S_arxiv_2302_09769

noncomputable section

def IsAbelianExtension (k A : Type) [Field k] [Ring A] [HopfAlgebra k A] : Prop :=
  ∃ (K Q : Type) (_ : CommRing K) (_ : Ring Q)
    (_ : HopfAlgebra k K) (_ : HopfAlgebra k Q) (_ : Coalgebra.IsCocomm k Q)
    (i : K →ₐc[k] A) (q : A →ₐc[k] Q),
    Function.Injective i ∧ Function.Surjective q ∧
    Set.range i =
      {a | TensorProduct.map (LinearMap.id : A →ₗ[k] A) q.toLinearMap
        (comul (R := k) a) = a ⊗ₜ[k] (1 : Q)} ∧
    q.toLinearMap.ker =
      Submodule.span k {x | ∃ (a : A) (z : K), counit (R := k) z = 0 ∧ x = a * i z}

variable {k A V : Type} [Field k] [Ring A] [HopfAlgebra k A]
  [AddCommGroup V] [Module k V]

def compatibilityLeft (act : A →ₐ[k] Module.End k V)
    (coact : V →ₗ[k] A ⊗[k] V) (v : V) : A ⊗[k] A →ₗ[k] A ⊗[k] V :=
  TensorProduct.lift (LinearMap.mk₂ k (fun a b =>
    TensorProduct.map ((LinearMap.mul k A).flip b) LinearMap.id (coact (act a v)))
    (by intros; simp)
    (by intros; simp)
    (by intros; simp [TensorProduct.map_add_left])
    (by intros; simp [TensorProduct.map_smul_left]))

def compatibilityRight (act : A →ₐ[k] Module.End k V)
    (coact : V →ₗ[k] A ⊗[k] V) (v : V) : A ⊗[k] A →ₗ[k] A ⊗[k] V :=
  TensorProduct.lift (LinearMap.mk₂ k (fun a b =>
    TensorProduct.map (LinearMap.mul k A a) (act b) (coact v))
    (by intros; simp [TensorProduct.map_add_left])
    (by intros; simp [TensorProduct.map_smul_left])
    (by intros; simp [TensorProduct.map_add_right])
    (by intros; simp [TensorProduct.map_smul_right]))

structure YetterDrinfeld where
  action : A →ₐ[k] Module.End k V
  coaction : V →ₗ[k] A ⊗[k] V
  counital : ∀ v, TensorProduct.lid k V
    (TensorProduct.map (counit (R := k)) LinearMap.id (coaction v)) = v
  coassociative : ∀ v, TensorProduct.assoc k A A V
    (TensorProduct.map (comul (R := k)) LinearMap.id (coaction v)) =
    TensorProduct.map LinearMap.id coaction (coaction v)
  compatibility : ∀ a v, compatibilityLeft action coaction v (comul (R := k) a) =
    compatibilityRight action coaction v (comul (R := k) a)

def actThenTensor (action : A →ₐ[k] Module.End k V) (v : V) :
    A ⊗[k] V →ₗ[k] V ⊗[k] V :=
  TensorProduct.lift (LinearMap.mk₂ k (fun a u => action a v ⊗ₜ[k] u)
    (by intros; simp [add_tmul]) (by intros; simp [smul_tmul'])
    (by intros; simp [tmul_add]) (by intros; simp [tmul_smul]))

def braid (M : YetterDrinfeld (k := k) (A := A) (V := V)) (u v : V) : V ⊗[k] V :=
  actThenTensor M.action v (M.coaction u)

def IsSetTheoretical (M : YetterDrinfeld (k := k) (A := A) (V := V)) : Prop :=
  ∃ (n : ℕ) (b : Module.Basis (Fin n) k V) (r : Fin n × Fin n ≃ Fin n × Fin n),
    2 ≤ n ∧
    (∀ i, Function.Bijective fun j => (r (i, j)).1) ∧
    (∀ j, Function.Bijective fun i => (r (i, j)).2) ∧
    (∀ i j k,
      let ij := r (i, j)
      let jk := r (j, k)
      let i_jk := r (i, jk.1)
      let ij_k := r (ij.2, k)
      ((r (ij.1, ij_k.1)).1, (r (ij.1, ij_k.1)).2, ij_k.2) =
        (i_jk.1, (r (i_jk.2, jk.2)).1, (r (i_jk.2, jk.2)).2)) ∧
    ∀ i j, ∃ z : k, z ≠ 0 ∧
      braid M (b i) (b j) = z • (b (r (i, j)).1 ⊗ₜ[k] b (r (i, j)).2)

theorem main :
    ∀ (k : Type) (_ : Field k) (_ : CharZero k) (_ : IsAlgClosed k)
      (H : Type) (_ : Ring H) (_ : HopfAlgebra k H) (_ : Module.Finite k H),
      IsAbelianExtension k H →
      ∀ (W : Type) (_ : AddCommGroup W) (_ : Module k W) (_ : Module.Finite k W)
        (M : YetterDrinfeld (k := k) (A := H) (V := W)),
        IsSetTheoretical M := by sorry

end

end OMA.S_arxiv_2302_09769
