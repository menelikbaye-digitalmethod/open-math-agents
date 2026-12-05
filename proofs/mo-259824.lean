import OMAStatements.S_mo_259824

/-!
Disproof of mo-259824.
Credit: @yhay81

The whole group `S_2` is transitive, has order `2`, so it is a `2`-group and hence nilpotent,
and it contains the transposition `swap 0 1`.
-/

namespace OMA.P259824

theorem cardTop : Nat.card (⊤ : Subgroup (Equiv.Perm (Fin 2))) = 2 ^ 1 := by
  rw [Subgroup.card_top, Nat.card_perm, Nat.card_eq_fintype_card, Fintype.card_fin]; rfl

theorem nilTop : Group.IsNilpotent (⊤ : Subgroup (Equiv.Perm (Fin 2))) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact (IsPGroup.of_card cardTop).isNilpotent

end OMA.P259824

open OMA.P259824 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_259824.main) := by
  intro h
  exact h 2 ⊤ (fun a b => ⟨Equiv.swap a b, Subgroup.mem_top _, Equiv.swap_apply_left a b⟩)
    nilTop (Equiv.swap 0 1) (Subgroup.mem_top _) ⟨0, 1, by decide, rfl⟩
