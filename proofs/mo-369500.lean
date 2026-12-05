import OMAStatements.S_mo_369500
import Mathlib

namespace OMA.W228b

open OMA.S_mo_369500

noncomputable def transp (p : ℕ) {H K : Type} [Group H] [Group K] (e : H ≃* K) :
    Elementary p H ≃ Elementary p K where
  toFun A := ⟨A.1.map e.toMonoidHom,
    ⟨(A.1.equivMapOfInjective e.toMonoidHom e.injective).symm.trans A.2.some⟩⟩
  invFun A := ⟨A.1.map e.symm.toMonoidHom,
    ⟨(A.1.equivMapOfInjective e.symm.toMonoidHom e.symm.injective).symm.trans A.2.some⟩⟩
  left_inv A := by
    apply Subtype.ext
    ext x
    simp [Subgroup.mem_map]
  right_inv A := by
    apply Subtype.ext
    ext x
    simp [Subgroup.mem_map]

noncomputable def restr (p : ℕ) {G : Type} [Group G] (Q : Subgroup G) :
    Elementary p Q ≃ {A : Elementary p G // A.1 ≤ Q} where
  toFun B := ⟨⟨B.1.map Q.subtype,
    ⟨(B.1.equivMapOfInjective Q.subtype Q.subtype_injective).symm.trans B.2.some⟩⟩,
    Subgroup.map_subtype_le _⟩
  invFun A := ⟨A.1.1.subgroupOf Q, ⟨(Subgroup.subgroupOfEquivOfLe A.2).trans A.1.2.some⟩⟩
  left_inv B := by
    apply Subtype.ext
    exact Subgroup.comap_map_eq_self_of_injective Q.subtype_injective B.1
  right_inv A := by
    apply Subtype.ext
    apply Subtype.ext
    exact Subgroup.map_subgroupOf_eq_of_le A.2

end OMA.W228b

open OMA.S_mo_369500 OMA.W228b in
theorem OMA.solution : type_of% @OMA.S_mo_369500.main := by
  intro p _ G _ _ P
  classical
  letI : Fintype (Elementary p G) := Fintype.ofFinite _
  have h1 : ∀ Q : Sylow p G, Nat.card (Elementary p Q) = Nat.card (Elementary p P) := fun Q =>
    Nat.card_congr (transp p (Sylow.equiv Q P))
  have h2 : ∀ Q : Sylow p G, Nat.card {A : Elementary p G // A.1 ≤ (Q : Subgroup G)} =
      Nat.card (Elementary p P) := fun Q => by
    rw [← h1 Q]; exact (Nat.card_congr (restr p (Q : Subgroup G))).symm
  letI : Fintype (Sylow p G) := Fintype.ofFinite _
  have e : (Σ A : Elementary p G, {Q : Sylow p G // A.1 ≤ (Q : Subgroup G)}) ≃
      (Σ Q : Sylow p G, {A : Elementary p G // A.1 ≤ (Q : Subgroup G)}) :=
    { toFun := fun x => ⟨x.2.1, x.1, x.2.2⟩
      invFun := fun x => ⟨x.2.1, x.1, x.2.2⟩
      left_inv := fun x => rfl
      right_inv := fun x => rfl }
  rw [← Nat.card_sigma, Nat.card_congr e, Nat.card_sigma]
  simp only [h2, Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.card_eq_fintype_card]

