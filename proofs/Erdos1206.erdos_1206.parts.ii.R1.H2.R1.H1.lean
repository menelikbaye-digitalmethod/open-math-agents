import OMAReductions.R_Erdos1206_erdos_1206_parts_ii_R1_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_Erdos1206_erdos_1206_parts_ii_R1_H2_R1.H1 := by
  classical
  intro h
  obtain ⟨f, hf, hH, K, K₀, hK, hgrow⟩ := h
  have cube_lt : ∀ a b : ℕ, a < b → a ^ 3 < b ^ 3 := fun a b hab =>
    Nat.pow_lt_pow_left hab (by norm_num)
  have key : ∀ i j k l : ℕ, i ≤ j → k ≤ l →
      f i ^ 3 + f j ^ 3 = f k ^ 3 + f l ^ 3 → i = k ∧ j = l := by
    intro i j k l hij hkl he
    rcases lt_trichotomy i k with hik | hik | hki
    · have h1 := cube_lt _ _ (hf hik)
      have h2 : f l < f j := by
        by_contra hc
        push_neg at hc
        have := Nat.pow_le_pow_left hc 3
        omega
      exact absurd he (hH i j k l hik hkl (hf.lt_iff_lt.mp h2))
    · subst hik
      refine ⟨rfl, ?_⟩
      have h3 : f j ^ 3 = f l ^ 3 := by omega
      exact hf.injective (Nat.pow_left_injective (by norm_num) h3)
    · have h1 := cube_lt _ _ (hf hki)
      have h2 : f j < f l := by
        by_contra hc
        push_neg at hc
        have := Nat.pow_le_pow_left hc 3
        omega
      exact absurd he.symm (hH k l i j hki hij (hf.lt_iff_lt.mp h2))
  refine ⟨Set.range f, ?_, ?_⟩
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ _ ⟨k, rfl⟩ _ ⟨l, rfl⟩ he
    rcases le_total i j with hij | hji <;> rcases le_total k l with hkl | hlk
    · obtain ⟨rfl, rfl⟩ := key i j k l hij hkl he
      left; exact ⟨rfl, rfl⟩
    · obtain ⟨rfl, rfl⟩ := key i j l k hij hlk (by omega)
      right; exact ⟨rfl, rfl⟩
    · obtain ⟨rfl, rfl⟩ := key j i k l hji hkl (by omega)
      right; exact ⟨rfl, rfl⟩
    · obtain ⟨rfl, rfl⟩ := key j i l k hji hlk (by omega)
      left; exact ⟨rfl, rfl⟩
  · refine ⟨4 * K, 2 * K * (K₀ + 1) + 2, by omega, fun N hN => ?_⟩
    set Y := (N - 1) / K with hYdef
    have hKpos : 0 < K := by omega
    have hY1 : N - 1 < K * (Y + 1) := Nat.lt_mul_div_succ (N - 1) hKpos
    have hY2 : 2 * (K₀ + 1) ≤ Y := by
      rw [hYdef, Nat.le_div_iff_mul_le hKpos]
      have : 2 * (K₀ + 1) * K = 2 * K * (K₀ + 1) := by ring
      omega
    have hsub : (Finset.Icc K₀ Y).image f ⊆ (Finset.range N).filter (· ∈ Set.range f) := by
      intro x hx
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx
      rw [Finset.mem_Icc] at hk
      rw [Finset.mem_filter, Finset.mem_range]
      refine ⟨?_, ⟨k, rfl⟩⟩
      have h1 := hgrow k hk.1
      have h2 : K * k ≤ K * Y := Nat.mul_le_mul_left _ hk.2
      have h3 : K * Y ≤ N - 1 := Nat.mul_div_le (N - 1) K
      omega
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ hf.injective, Nat.card_Icc] at hcard
    set c := ((Finset.range N).filter (· ∈ Set.range f)).card
    have h2c : Y + 1 ≤ 2 * c := by omega
    have h4 : K * (Y + 1) ≤ K * (2 * c) := Nat.mul_le_mul_left _ h2c
    have h5 : K * (2 * c) * 2 = 4 * K * c := by ring
    omega
