import OMAStatements.S_mo_350270

open OMA.S_mo_350270

private def splitSurvivors (m n : ℕ) (h : m.Coprime n) :
    surviving (m*n) ≃ surviving m × surviving n := by
  let e := ZMod.chineseRemainder h
  let P (a : ZMod m × ZMod n) :=
    (IsUnit a.1 ∧ IsUnit (a.1+2)) ∧ (IsUnit a.2 ∧ IsUnit (a.2+2))
  have he (a : ZMod (m*n)) :
      (IsUnit a ∧ IsUnit (a+2)) ↔ P (e a) := by
    rw [← isUnit_map_iff e a, ← isUnit_map_iff e (a+2), map_add, map_ofNat]
    simp only [P, Prod.isUnit_iff, Prod.fst_add, Prod.snd_add, Prod.fst_ofNat, Prod.snd_ofNat]
    tauto
  refine (e.toEquiv.subtypeEquiv he).trans ?_
  exact ⟨fun a => (⟨a.val.1,a.property.1⟩,⟨a.val.2,a.property.2⟩),
    fun a => ⟨(a.1.val,a.2.val),a.1.property,a.2.property⟩,
    fun _ => rfl,fun _ => rfl⟩

theorem OMA.solution : type_of% @OMA.S_mo_350270.main := by
  classical
  constructor
  · intro m n h
    unfold count
    rw [Nat.card_congr (splitSurvivors m n h), Nat.card_prod]
  · intro p hp
    let _ : Fact p.Prime := ⟨hp⟩
    let _ : NeZero p := ⟨hp.ne_zero⟩
    have hz (a : ZMod p) : IsUnit a ∧ IsUnit (a+2) ↔ a ≠ 0 ∧ a ≠ -2 := by
      simp only [isUnit_iff_ne_zero, ne_eq, add_eq_zero_iff_eq_neg]
    by_cases h : p = 2
    · subst p
      have h2 : (2 : ZMod 2) = 0 := ZMod.natCast_self 2
      have he : count 2 = ((Finset.univ : Finset (ZMod 2)).erase 0).card := by
        unfold count surviving
        rw [Nat.card_eq_fintype_card]
        apply Fintype.card_of_subtype
        intro a
        change a ∈ (Finset.univ : Finset (ZMod 2)).erase 0 ↔ IsUnit a ∧ IsUnit (a+2)
        rw [h2,add_zero,and_self,isUnit_iff_ne_zero]
        simp only [Finset.mem_erase,Finset.mem_univ,and_true]
      rw [if_pos rfl, he, Finset.card_erase_of_mem (Finset.mem_univ _)]
      rw [Finset.card_univ,ZMod.card]
    · have hp' : 2 < p := lt_of_le_of_ne hp.two_le (Ne.symm h)
      have h2 : (2 : ZMod p) ≠ 0 := by
        intro e
        have he := congrArg ZMod.val e
        change ((2 : ℕ) : ZMod p).val = (0 : ZMod p).val at he
        rw [ZMod.val_natCast_of_lt hp',ZMod.val_zero] at he
        omega
      let U : Finset (ZMod p) := Finset.univ.erase 0
      have he : count p = (U.erase (-2)).card := by
        unfold count surviving
        rw [Nat.card_eq_fintype_card]
        apply Fintype.card_of_subtype
        intro a
        simp only [U, Finset.mem_erase, Finset.mem_univ, and_true, hz]
        tauto
      have hmem : (-2 : ZMod p) ∈ U := by
        simp [U,h2]
      rw [if_neg h, he, Finset.card_erase_of_mem hmem]
      simp [U,Finset.card_erase_of_mem,ZMod.card]
      omega