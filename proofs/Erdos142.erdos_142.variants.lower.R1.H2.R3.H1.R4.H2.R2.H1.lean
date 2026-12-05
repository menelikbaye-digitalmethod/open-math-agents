import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H2_R2

open Finset




theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H2_R2.H1 := by
  intro k k' S hk hkk' hfree t ht hAP
  exfalso
  obtain ⟨a, d, ch, heq⟩ := hAP
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have htsing : t = {a} := by
      rw [heq]
      ext x
      simp only [smul_zero, add_zero, Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · rintro ⟨n, -, rfl⟩
        rfl
      · rintro rfl
        exact ⟨0, by exact_mod_cast (by omega : 0 < k'), rfl⟩
    rw [htsing] at ch
    simp at ch
    have : k' = 1 := by exact_mod_cast ch.symm
    omega
  · have hinj : Function.Injective (fun i : ℕ => a + i * d) := by
      intro i j hij
      have : i * d = j * d := by simpa using hij
      exact Nat.eq_of_mul_eq_mul_right hd this
    have D3 : Set.IsAPOfLength (((range k).image (fun i => a + i * d) : Finset ℕ) : Set ℕ) (k : ℕ∞) := by
      refine ⟨a, d, ?_, ?_⟩
      · show Set.encard _ = _
        rw [Set.encard_coe_eq_coe_finsetCard, card_image_of_injective _ hinj, card_range]
      · ext x
        simp [smul_eq_mul]
    have l4 : (((range k).image (fun i => a + i * d) : Finset ℕ) : Set ℕ) ⊆ S := by
      intro x hx
      simp only [coe_image, coe_range, Set.mem_image, Set.mem_Iio] at hx
      obtain ⟨i, hi, rfl⟩ := hx
      apply ht
      rw [heq]
      exact ⟨i, by exact_mod_cast (by omega : i < k'), by simp [smul_eq_mul]⟩
    have hle := hfree _ l4 D3
    have hk1 : k ≤ 1 := by exact_mod_cast hle
    omega
