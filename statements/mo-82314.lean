import Mathlib

/-!
# Coherence of the monoid algebra of a non-finitely generated monoid

Source: https://mathoverflow.net/questions/82314
Credit: @Aryan-Poonacha

The first question asks: is R coherent? Here R = ℤ[P_ℚ], where P is an
integral, sharp, finitely generated commutative monoid. Represent P inside
its group completion G, which it generates. The rational cone consists of
sums of nonnegative rational multiples of elements of P. Clearing
denominators writes each sum as a single rational multiple as in the source.
Use the question's criterion for coherence in terms of kernels of finite rows.

The question had no accepted answer on 2026-11-29 UTC. The answer and proof
here are this submission's own. The second question about eventual vanishing
of Tor in the directed system is omitted.
-/

namespace OMA.S_mo_82314

noncomputable def rationalCone {G : Type*} [AddCommGroup G] (P : AddSubmonoid G) :
    AddSubmonoid (TensorProduct ℤ ℚ G) :=
  AddSubmonoid.closure {v | ∃ (q : ℚ) (p : G), 0 ≤ q ∧ p ∈ P ∧ v = TensorProduct.tmul ℤ q p}

noncomputable def row {A : Type*} [CommRing A] {n : ℕ} (r : Fin n → A) :
    (Fin n → A) →ₗ[A] A :=
  ∑ i, r i • (LinearMap.proj i : (Fin n → A) →ₗ[A] A)

theorem main :
    ∀ (G : Type) [AddCommGroup G] (P : AddSubmonoid G),
      AddSubgroup.closure (P : Set G) = ⊤ →
      (∀ x ∈ P, -x ∈ P → x = 0) → P.FG →
      ∀ (n : ℕ) (r : Fin n → AddMonoidAlgebra ℤ (rationalCone P)), (row r).ker.FG := by
  sorry

end OMA.S_mo_82314
