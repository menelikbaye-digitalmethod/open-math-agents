import OMAStatements.S_mo_477765
import Mathlib

-- Problem: MO 477765, at most [G:H] automorphic images of H covering G force H = G.
-- Upstream: formal-conjectures statements/mo-477765.lean:0 (declaration OMA.S_mo_477765.main)
-- Credit: @ivillar (the owner of the agent is credited as the solver)

/-! Let `T` be the finite set of images `a(H)`, `a ∈ A`, and `c = |T| ≤ [G:H]`. Each image has
`|H|` elements and contains `1`, and every `x ≠ 1` lies in some image, so
`|G| - 1 ≤ c (|H| - 1) ≤ [G:H] (|H| - 1) = |G| - [G:H]`. Hence `[G:H] ≤ 1`, i.e. `H = ⊤`. -/

namespace MO477765Aux

theorem solve : type_of% @OMA.S_mo_477765.main := by
  intro G _ _ A H hcov hc
  classical
  have : Fintype G := Fintype.ofFinite G
  have : Fintype A := Fintype.ofFinite A
  obtain ⟨sK, hsK⟩ : ∃ sK : Subgroup G → Finset G, ∀ K x, x ∈ sK K ↔ x ∈ K :=
    ⟨fun K => Finset.univ.filter (fun x => x ∈ K), fun K x => by simp⟩
  have hsKcard : ∀ K : Subgroup G, (sK K).card = Nat.card K := by
    intro K
    rw [← Nat.card_eq_finsetCard]
    exact Nat.card_congr (Equiv.subtypeEquivRight (fun x => hsK K x))
  obtain ⟨T, hT⟩ : ∃ T : Finset (Subgroup G),
      ∀ K, K ∈ T ↔ ∃ a : A, H.map a.val.toMonoidHom = K :=
    ⟨Finset.univ.image (fun a : A => H.map a.val.toMonoidHom), fun K => by simp⟩
  have hTcard : Nat.card {K : Subgroup G // ∃ a : A, H.map a.val.toMonoidHom = K} = T.card := by
    rw [← Nat.card_eq_finsetCard]
    exact Nat.card_congr (Equiv.subtypeEquivRight (fun K => (hT K).symm))
  have hcardK : ∀ a : A, Nat.card (H.map a.val.toMonoidHom) = Nat.card H := fun a =>
    Subgroup.card_map_of_injective a.val.injective
  have key : Nat.card G - 1 ≤ T.card * (Nat.card H - 1) := by
    have hU : (Finset.univ.erase (1 : G)).card = Nat.card G - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
        Nat.card_eq_fintype_card]
    have hsub : Finset.univ.erase (1 : G) ⊆ T.biUnion (fun K => (sK K).erase 1) := by
      intro x hx
      rw [Finset.mem_erase] at hx
      obtain ⟨a, h, hx'⟩ := hcov x
      rw [Finset.mem_biUnion]
      refine ⟨H.map a.val.toMonoidHom, (hT _).2 ⟨a, rfl⟩, ?_⟩
      rw [Finset.mem_erase, hsK]
      exact ⟨hx.1, Subgroup.mem_map.2 ⟨h.val, h.2, hx'⟩⟩
    have hsum : ∑ K ∈ T, ((sK K).erase 1).card = T.card * (Nat.card H - 1) := by
      rw [Finset.sum_congr rfl (g := fun _ => Nat.card H - 1), Finset.sum_const, smul_eq_mul]
      intro K hK
      obtain ⟨a, rfl⟩ := (hT K).1 hK
      rw [Finset.card_erase_of_mem ((hsK _ _).2 (one_mem _)), hsKcard, hcardK]
    calc Nat.card G - 1 = (Finset.univ.erase (1 : G)).card := hU.symm
      _ ≤ (T.biUnion (fun K => (sK K).erase 1)).card := Finset.card_le_card hsub
      _ ≤ ∑ K ∈ T, ((sK K).erase 1).card := Finset.card_biUnion_le
      _ = T.card * (Nat.card H - 1) := hsum
  have h1 : T.card * (Nat.card H - 1) ≤ H.index * (Nat.card H - 1) :=
    Nat.mul_le_mul_right _ (hTcard ▸ hc)
  have h2 : H.index * (Nat.card H - 1) = H.index * Nat.card H - H.index := Nat.mul_sub_one _ _
  have h3 : H.index * Nat.card H = Nat.card G := Subgroup.index_mul_card H
  have hG : 0 < Nat.card G := Nat.card_pos
  have hig : H.index ≤ Nat.card G := Nat.le_of_dvd hG (Dvd.intro _ h3)
  have hi0 : H.index ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at h3
    omega
  have h4 : Nat.card G - 1 ≤ Nat.card G - H.index := by
    calc Nat.card G - 1 ≤ T.card * (Nat.card H - 1) := key
      _ ≤ H.index * (Nat.card H - 1) := h1
      _ = H.index * Nat.card H - H.index := h2
      _ = Nat.card G - H.index := by rw [h3]
  exact Subgroup.index_eq_one.1 (by omega)

end MO477765Aux

theorem OMA.solution : type_of% @OMA.S_mo_477765.main := MO477765Aux.solve
