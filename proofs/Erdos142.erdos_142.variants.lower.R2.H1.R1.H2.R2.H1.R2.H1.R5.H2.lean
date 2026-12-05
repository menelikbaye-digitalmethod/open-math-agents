import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H1_R5
import Mathlib

namespace OMA.Alter
open Finset

theorem count_zero {α : Type} [Fintype α] [DecidableEq α] (m : ℕ) (z : Fin m) (T : Finset α) :
    (univ.filter (fun c : α → Fin m => ∀ x ∈ T, c x = z)).card * m ^ T.card =
      m ^ Fintype.card α := by
  classical
  have e : univ.filter (fun c : α → Fin m => ∀ x ∈ T, c x = z) =
      Fintype.piFinset (fun x => if x ∈ T then ({z} : Finset (Fin m)) else univ) := by
    ext c
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · intro h x
      by_cases hx : x ∈ T
      · simp [hx, h x hx]
      · simp [hx]
    · intro h x hx
      have := h x
      simpa [hx] using this
  rw [e, Fintype.card_piFinset]
  have hcard : ∀ x : α, (if x ∈ T then ({z} : Finset (Fin m)) else univ).card =
      if x ∈ T then 1 else m := by
    intro x
    split_ifs <;> simp
  simp_rw [hcard]
  rw [Finset.prod_ite, prod_const_one, one_mul, prod_const, ← pow_add]
  congr 1
  have h1 := Finset.card_filter_add_card_filter_not (s := (univ : Finset α)) (fun x => x ∈ T)
  have h2 : (univ.filter (fun x : α => x ∈ T)) = T := by ext x; simp
  rw [h2, card_univ] at h1
  omega

end OMA.Alter

set_option maxHeartbeats 1000000 in
open Finset in
theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H1_R5.H2 := by
  classical
  intro A E w m hm hE
  set z : Fin m := ⟨0, hm⟩ with hz
  set K0 := m ^ A.card with hK0
  have hK0pos : 0 < K0 := Nat.pow_pos hm
  -- sets depending on a colouring
  set S : (↥A → Fin m) → Finset ℕ := fun c => A.filter (fun x => ∃ h : x ∈ A, c ⟨x, h⟩ = z) with hS
  set Ec : (↥A → Fin m) → Finset (ℕ × ℕ) := fun c =>
    E.filter (fun p => p.1 ∈ S c ∧ p.1 + p.2 ∈ S c ∧ p.1 + 2 * p.2 ∈ S c) with hEc
  set min3 : ℕ × ℕ → ℕ := fun p => min (w p.1) (min (w (p.1 + p.2)) (w (p.1 + 2 * p.2))) with hmin3
  set μ : ℕ × ℕ → ℕ := fun p =>
    if w p.1 ≤ w (p.1 + p.2) ∧ w p.1 ≤ w (p.1 + 2 * p.2) then p.1
    else if w (p.1 + p.2) ≤ w (p.1 + 2 * p.2) then p.1 + p.2 else p.1 + 2 * p.2 with hμ
  have hμw : ∀ p, w (μ p) = min3 p := by
    intro p
    simp only [hμ, hmin3]
    split_ifs with h1 h2
    · rw [min_eq_left (le_min h1.1 h1.2)]
    · rw [min_eq_left h2]
      rw [min_eq_right]
      by_contra hcon
      push_neg at hcon
      exact h1 ⟨hcon.le, hcon.le.trans h2⟩
    · push_neg at h2
      rw [min_eq_right h2.le]
      rw [min_eq_right]
      by_contra hcon
      push_neg at hcon
      exact h1 ⟨by omega, hcon.le⟩
  have hμmem : ∀ p, μ p = p.1 ∨ μ p = p.1 + p.2 ∨ μ p = p.1 + 2 * p.2 := by
    intro p
    simp only [hμ]
    split_ifs <;> simp
  set C : (↥A → Fin m) → Finset ℕ := fun c => S c \ (Ec c).image μ with hC
  set W := ∑ x ∈ A, w x with hW
  set M3 := ∑ p ∈ E, min3 p with hM3
  -- pointwise inequality
  have hpoint : ∀ c, ∑ x ∈ S c, w x ≤ ∑ x ∈ C c, w x + ∑ p ∈ Ec c, min3 p := by
    intro c
    have hsub : S c ⊆ C c ∪ (Ec c).image μ := by
      intro x hx
      by_cases hxi : x ∈ (Ec c).image μ
      · exact mem_union_right _ hxi
      · exact mem_union_left _ (mem_sdiff.mpr ⟨hx, hxi⟩)
    calc ∑ x ∈ S c, w x ≤ ∑ x ∈ C c ∪ (Ec c).image μ, w x := sum_le_sum_of_subset hsub
      _ ≤ ∑ x ∈ C c, w x + ∑ x ∈ (Ec c).image μ, w x := by
          have := sum_union_inter (s₁ := C c) (s₂ := (Ec c).image μ) (f := w)
          omega
      _ ≤ ∑ x ∈ C c, w x + ∑ p ∈ Ec c, w (μ p) :=
          Nat.add_le_add_left (sum_image_le_of_nonneg (fun _ _ => Nat.zero_le _)) _
      _ = ∑ x ∈ C c, w x + ∑ p ∈ Ec c, min3 p := by simp_rw [hμw]
  -- counting colourings
  have hcardα : Fintype.card ↥A = A.card := Fintype.card_coe A
  have hN1 : ∀ x ∈ A, m * (univ.filter (fun c : ↥A → Fin m => ∃ h : x ∈ A, c ⟨x, h⟩ = z)).card = K0 := by
    intro x hx
    have h := OMA.Alter.count_zero m z ({⟨x, hx⟩} : Finset ↥A)
    rw [card_singleton, pow_one, hcardα] at h
    have e : univ.filter (fun c : ↥A → Fin m => ∃ h : x ∈ A, c ⟨x, h⟩ = z) =
        univ.filter (fun c : ↥A → Fin m => ∀ y ∈ ({⟨x, hx⟩} : Finset ↥A), c y = z) := by
      ext c
      simp only [mem_filter, mem_univ, true_and, mem_singleton, forall_eq]
      exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨hx, h⟩⟩
    rw [e, mul_comm]
    exact h
  have hN3 : ∀ p ∈ E, m ^ 3 * (univ.filter (fun c : ↥A → Fin m => p ∈ Ec c)).card = K0 := by
    intro p hp
    obtain ⟨hpos, h1, h2, h3⟩ := hE p hp
    set T : Finset ↥A := {⟨p.1, h1⟩, ⟨p.1 + p.2, h2⟩, ⟨p.1 + 2 * p.2, h3⟩} with hT
    have hTcard : T.card = 3 := by
      rw [hT, card_insert_of_notMem, card_insert_of_notMem, card_singleton]
      · simp only [mem_singleton, Subtype.mk.injEq]; omega
      · simp only [mem_insert, mem_singleton, Subtype.mk.injEq]; omega
    have h := OMA.Alter.count_zero m z T
    rw [hTcard, hcardα] at h
    have e : univ.filter (fun c : ↥A → Fin m => p ∈ Ec c) =
        univ.filter (fun c : ↥A → Fin m => ∀ y ∈ T, c y = z) := by
      ext c
      simp only [mem_filter, mem_univ, true_and, hEc, hS, hT, mem_insert, mem_singleton,
        forall_eq_or_imp, forall_eq]
      constructor
      · rintro ⟨_, ⟨_, ⟨_, a1⟩⟩, ⟨_, ⟨_, a2⟩⟩, ⟨_, ⟨_, a3⟩⟩⟩
        exact ⟨a1, a2, a3⟩
      · rintro ⟨a1, a2, a3⟩
        exact ⟨hp, ⟨h1, ⟨h1, a1⟩⟩, ⟨h2, ⟨h2, a2⟩⟩, ⟨h3, ⟨h3, a3⟩⟩⟩
    rw [e, mul_comm]
    exact h
  -- double counting
  have hsumS : ∑ c : ↥A → Fin m, ∑ x ∈ S c, w x =
      ∑ x ∈ A, w x * (univ.filter (fun c : ↥A → Fin m => ∃ h : x ∈ A, c ⟨x, h⟩ = z)).card := by
    simp only [hS, sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    rw [← sum_filter, sum_const, smul_eq_mul, mul_comm]
  have hsumE : ∑ c : ↥A → Fin m, ∑ p ∈ Ec c, min3 p =
      ∑ p ∈ E, min3 p * (univ.filter (fun c : ↥A → Fin m => p ∈ Ec c)).card := by
    have h1 : ∀ c : ↥A → Fin m, ∑ p ∈ Ec c, min3 p = ∑ p ∈ E, if p ∈ Ec c then min3 p else 0 := by
      intro c
      rw [← sum_filter]
      refine sum_congr ?_ fun _ _ => rfl
      ext p
      simp only [hEc, mem_filter]
      tauto
    simp_rw [h1]
    rw [sum_comm]
    refine sum_congr rfl fun p _ => ?_
    rw [← sum_filter, sum_const, smul_eq_mul, mul_comm]
  have hA1 : m ^ 3 * ∑ c : ↥A → Fin m, ∑ x ∈ S c, w x = m ^ 2 * (K0 * W) := by
    rw [hsumS, hW, mul_sum, mul_sum, mul_sum]
    refine sum_congr rfl fun x hx => ?_
    have := hN1 x hx
    calc m ^ 3 * (w x * (univ.filter (fun c : ↥A → Fin m => ∃ h : x ∈ A, c ⟨x, h⟩ = z)).card)
        = m ^ 2 * (w x * (m * (univ.filter (fun c : ↥A → Fin m => ∃ h : x ∈ A, c ⟨x, h⟩ = z)).card)) := by
          ring
      _ = m ^ 2 * (K0 * w x) := by rw [this]; ring
  have hA3 : m ^ 3 * ∑ c : ↥A → Fin m, ∑ p ∈ Ec c, min3 p = K0 * M3 := by
    rw [hsumE, hM3, mul_sum, mul_sum]
    refine sum_congr rfl fun p hp => ?_
    have := hN3 p hp
    calc m ^ 3 * (min3 p * (univ.filter (fun c : ↥A → Fin m => p ∈ Ec c)).card)
        = min3 p * (m ^ 3 * (univ.filter (fun c : ↥A → Fin m => p ∈ Ec c)).card) := by ring
      _ = K0 * min3 p := by rw [this]; ring
  have hcardc : (univ : Finset (↥A → Fin m)).card = K0 := by
    rw [card_univ, Fintype.card_fun, Fintype.card_fin, hcardα]
  -- find a good colouring
  obtain ⟨c, hc⟩ : ∃ c : ↥A → Fin m, m ^ 2 * W ≤ m ^ 3 * ∑ x ∈ C c, w x + M3 := by
    by_contra hcon
    push_neg at hcon
    have hne : (univ : Finset (↥A → Fin m)).Nonempty := by
      rw [← card_pos, hcardc]; exact hK0pos
    have h1 : ∑ c : ↥A → Fin m, (m ^ 3 * ∑ x ∈ C c, w x + M3) <
        ∑ _c : ↥A → Fin m, m ^ 2 * W := sum_lt_sum_of_nonempty hne (fun c _ => hcon c)
    rw [sum_const, hcardc, smul_eq_mul, sum_add_distrib, sum_const, hcardc, smul_eq_mul,
      ← mul_sum] at h1
    have h2 : m ^ 3 * ∑ c : ↥A → Fin m, ∑ x ∈ S c, w x ≤
        m ^ 3 * ∑ c : ↥A → Fin m, ∑ x ∈ C c, w x + m ^ 3 * ∑ c : ↥A → Fin m, ∑ p ∈ Ec c, min3 p := by
      rw [← mul_add, ← sum_add_distrib]
      exact Nat.mul_le_mul_left _ (sum_le_sum fun c _ => hpoint c)
    rw [hA1, hA3] at h2
    have e : K0 * (m ^ 2 * W) = m ^ 2 * (K0 * W) := by ring
    omega
  refine ⟨C c, ?_, ?_, ?_⟩
  · intro x hx
    exact (mem_filter.mp (mem_sdiff.mp hx).1).1
  · intro p hp h1 h2 h3
    have hS1 := (mem_sdiff.mp h1).1
    have hS2 := (mem_sdiff.mp h2).1
    have hS3 := (mem_sdiff.mp h3).1
    have hpEc : p ∈ Ec c := mem_filter.mpr ⟨hp, hS1, hS2, hS3⟩
    have hμi : μ p ∈ (Ec c).image μ := mem_image_of_mem μ hpEc
    rcases hμmem p with e | e | e
    · rw [e] at hμi; exact (mem_sdiff.mp h1).2 hμi
    · rw [e] at hμi; exact (mem_sdiff.mp h2).2 hμi
    · rw [e] at hμi; exact (mem_sdiff.mp h3).2 hμi
  · exact hc
