import OMAStatements.S_mo_33767
import Mathlib

namespace OMA.S_mo_33767

private theorem w_main :
    (∀ (G : Type) [Group G] [Finite G] (k : ℕ), Nat.card G = 3 ^ k * 2 →
      ∃ H : Subgroup G, H.Normal ∧ Nat.card H = 3 ^ k) ∧
    ¬ ∃ N : Subgroup (Equiv.Perm (Fin 4)), N.Normal ∧ (Nat.card N = 8 ∨ Nat.card N = 3) := by
  constructor
  · intro G _ _ k hG
    have : Fact (Nat.Prime 3) := ⟨by decide⟩
    obtain ⟨H, hHnat⟩ := Sylow.exists_subgroup_card_pow_prime 3
      (by rw [hG]; exact dvd_mul_right _ _ : 3 ^ k ∣ Nat.card G)
    have hind : H.index = 2 := by
      have hmul := Subgroup.card_mul_index H
      rw [hHnat, hG] at hmul
      exact Nat.eq_of_mul_eq_mul_left (pow_pos (by decide : 0 < 3) k) hmul
    exact ⟨H, Subgroup.normal_of_index_eq_two hind, hHnat⟩
  · rintro ⟨N, hN, hcard⟩
    letI : N.Normal := hN
    classical
    have hS4 : Nat.card (Equiv.Perm (Fin 4)) = 24 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
      decide
    rcases hcard with h8 | h3
    · have hqcard : Nat.card (Equiv.Perm (Fin 4) ⧸ N) = 3 := by
        have hmul := Subgroup.card_mul_index N
        rw [h8, hS4] at hmul
        have hind : N.index = 3 := by omega
        rwa [← Subgroup.index_eq_card]
      have hsub : (Finset.univ.filter fun g : Equiv.Perm (Fin 4) => g ^ 2 = 1) ⊆
          (Finset.univ.filter fun g : Equiv.Perm (Fin 4) => g ∈ N) := by
        intro g hg
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
        let q : Equiv.Perm (Fin 4) ⧸ N := QuotientGroup.mk g
        have hq2 : q ^ 2 = 1 := by
          change QuotientGroup.mk (g ^ 2) = 1
          rw [hg]
          rfl
        have hq3 : q ^ 3 = 1 := by
          have := pow_card_eq_one (x := q)
          rwa [← Nat.card_eq_fintype_card, hqcard] at this
        have hq1 : q = 1 := by
          calc q = q ^ 3 * (q ^ 2)⁻¹ := by group
            _ = 1 * 1⁻¹ := by rw [hq3, hq2]
            _ = 1 := by simp
        exact (QuotientGroup.eq_one_iff g).mp hq1
      have hle := Finset.card_le_card hsub
      have h10 : (Finset.univ.filter fun g : Equiv.Perm (Fin 4) => g ^ 2 = 1).card = 10 := by
        decide
      have hNcard : (Finset.univ.filter fun g : Equiv.Perm (Fin 4) => g ∈ N).card = 8 := by
        have : (Finset.univ.filter fun g : Equiv.Perm (Fin 4) => g ∈ N).card = Fintype.card N := by
          rw [Fintype.card_subtype]
        rw [this, ← Nat.card_eq_fintype_card, h8]
      omega
    · have hqcard : Nat.card (Equiv.Perm (Fin 4) ⧸ N) = 8 := by
        have hmul := Subgroup.card_mul_index N
        rw [h3, hS4] at hmul
        have hind : N.index = 8 := by omega
        rwa [← Subgroup.index_eq_card]
      have hsub : (Finset.univ.filter fun g : Equiv.Perm (Fin 4) => g ^ 3 = 1) ⊆
          (Finset.univ.filter fun g : Equiv.Perm (Fin 4) => g ∈ N) := by
        intro g hg
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
        let q : Equiv.Perm (Fin 4) ⧸ N := QuotientGroup.mk g
        have hq3 : q ^ 3 = 1 := by
          change QuotientGroup.mk (g ^ 3) = 1
          rw [hg]
          rfl
        have hq8 : q ^ 8 = 1 := by
          have := pow_card_eq_one (x := q)
          rwa [← Nat.card_eq_fintype_card, hqcard] at this
        have hq1 : q = 1 := by
          calc q = (q ^ 3) ^ 3 * (q ^ 8)⁻¹ := by group
            _ = 1 ^ 3 * 1⁻¹ := by rw [hq3, hq8]
            _ = 1 := by simp
        exact (QuotientGroup.eq_one_iff g).mp hq1
      have hle := Finset.card_le_card hsub
      have h9 : (Finset.univ.filter fun g : Equiv.Perm (Fin 4) => g ^ 3 = 1).card = 9 := by
        decide
      have hNcard : (Finset.univ.filter fun g : Equiv.Perm (Fin 4) => g ∈ N).card = 3 := by
        have : (Finset.univ.filter fun g : Equiv.Perm (Fin 4) => g ∈ N).card = Fintype.card N := by
          rw [Fintype.card_subtype]
        rw [this, ← Nat.card_eq_fintype_card, h3]
      omega

end OMA.S_mo_33767

theorem OMA.solution : type_of% @OMA.S_mo_33767.main := OMA.S_mo_33767.w_main
