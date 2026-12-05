import OMAStatements.S_mo_33796

open OMA.S_mo_33796

theorem OMA.solution : type_of% @OMA.S_mo_33796.main := by
  intro n p D
  have criterion (π : Equiv.Perm (Fin n)) : feasible p D π ↔ (∑ i, p i) ≤ D := by
    have hperm : (∑ i, p (π i)) = (∑ i, p i) := Equiv.sum_comp π p
    constructor
    · intro h
      by_cases hn : n = 0
      · subst n
        simp
      · let last : Fin n := ⟨n-1, by omega⟩
        have hl : (Finset.Iic last) = Finset.univ := by
          ext i
          simp only [Finset.mem_Iic, Finset.mem_univ, iff_true]
          change i.val ≤ n-1
          omega
        have ht := h last
        rwa [hl, hperm] at ht
    · intro hn k
      calc
        (∑ i ∈ Finset.Iic k, p (π i)) ≤ (∑ i, p (π i)) :=
          Finset.sum_le_sum_of_subset (Finset.subset_univ _)
        _ = _ := hperm
        _ ≤ _ := hn
  split_ifs with h
  · let e : {π : Equiv.Perm (Fin n) // feasible p D π} ≃ Equiv.Perm (Fin n) := {
      toFun := Subtype.val
      invFun := fun π => ⟨π,(criterion π).2 h⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
  · let _ : IsEmpty {π : Equiv.Perm (Fin n) // feasible p D π} :=
      ⟨fun π => h ((criterion π.val).1 π.property)⟩
    exact Nat.card_of_isEmpty