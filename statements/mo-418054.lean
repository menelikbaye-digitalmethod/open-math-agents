import Mathlib

namespace OMA.S_mo_418054

abbrev Lattice (r : ℕ) := Fin r → ℤ

def pairing {r : ℕ} (y x : Lattice r) : ℤ := ∑ k, y k * x k

structure Cartan (I : Type*) where
  gram : I → I → ℤ
  symmetric : ∀ i j, gram i j = gram j i
  positive : ∀ i, 0 < gram i i
  even_diag : ∀ i, 2 ∣ gram i i
  off_diag : ∀ i j, i ≠ j → ∃ a : ℤ, a ≤ 0 ∧ 2 * gram i j = gram i i * a

structure Datum {I : Type*} (C : Cartan I) where
  rank : ℕ
  root : I ↪ Lattice rank
  coroot : I ↪ Lattice rank
  compatible : ∀ i j, C.gram i i * pairing (coroot i) (root j) = 2 * C.gram i j

def Isomorphic {I : Type*} {C : Cartan I} (D E : Datum C) : Prop :=
  ∃ (f g : Lattice D.rank ≃ₗ[ℤ] Lattice E.rank),
    (∀ i, f (D.root i) = E.root i) ∧ (∀ i, g (D.coroot i) = E.coroot i) ∧
      ∀ y x, pairing (g y) (f x) = pairing y x

theorem main : ∀ (I : Type*) [Finite I] (C : Cartan I) (D E : Datum C),
    Isomorphic D E := by
  sorry

end OMA.S_mo_418054
