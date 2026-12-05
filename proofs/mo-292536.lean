import OMAStatements.S_mo_292536

/-!
Counterexample: the symmetry group of the square (dihedral group of order 8) acting on its four
vertices. The action is transitive, so the stabiliser of the last vertex has order `8 / 4 = 2`; a
group of prime order is cyclic, but `2` does not divide `n = 3`.
-/

namespace MO292536

open Equiv

/-- The eight symmetries of the square with vertices `0, 1, 2, 3` in cyclic order. -/
def D4 : Finset (Perm (Fin 4)) :=
  {1, finRotate 4, finRotate 4 ^ 2, finRotate 4 ^ 3, swap 0 2, swap 1 3,
    swap 0 1 * swap 2 3, swap 0 3 * swap 1 2}

theorem D4_mul : ∀ a ∈ D4, ∀ b ∈ D4, a * b ∈ D4 := by decide +kernel

theorem D4_inv : ∀ a ∈ D4, a⁻¹ ∈ D4 := by decide +kernel

theorem D4_trans : ∀ x y : Fin 4, ∃ g ∈ D4, g x = y := by decide +kernel

theorem D4_one : (1 : Perm (Fin 4)) ∈ D4 := by decide +kernel

/-- The dihedral group as a subgroup of the symmetric group on four points. -/
def H : Subgroup (Perm (Fin 4)) where
  carrier := {σ | σ ∈ D4}
  mul_mem' := fun {a b} ha hb => D4_mul a ha b hb
  one_mem' := D4_one
  inv_mem' := fun {a} ha => D4_inv a ha

theorem mem_H {g : Perm (Fin 4)} : g ∈ H ↔ g ∈ D4 := Iff.rfl

theorem pretrans : MulAction.IsPretransitive H (Fin 4) := by
  refine ⟨fun x y => ?_⟩
  obtain ⟨g, hg, hxy⟩ := D4_trans x y
  exact ⟨⟨g, mem_H.mpr hg⟩, hxy⟩

theorem card_H : Nat.card H = 8 := by
  rw [Nat.card_congr (Equiv.subtypeEquivRight fun g => mem_H (g := g)),
    Nat.card_eq_fintype_card, Fintype.card_coe]
  decide +kernel

theorem card_stab : Nat.card (MulAction.stabilizer H (Fin.last 3)) = 2 := by
  have hp := pretrans
  have h1 := Subgroup.card_mul_index (MulAction.stabilizer H (Fin.last 3))
  rw [MulAction.index_stabilizer_of_transitive, card_H, Nat.card_fin] at h1
  omega

end MO292536

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_292536.main) := by
  intro h
  have hc := MO292536.card_stab
  have hprime : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hcyc : IsCyclic (MulAction.stabilizer MO292536.H (Fin.last 3)) :=
    isCyclic_of_prime_card hc
  have h3 := h 3 MO292536.H MO292536.pretrans hcyc
  rw [hc] at h3
  exact absurd h3 (by decide)
