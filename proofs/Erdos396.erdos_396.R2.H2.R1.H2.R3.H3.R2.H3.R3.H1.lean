import OMAReductions.R_Erdos396_erdos_396_R2_H2_R1_H2_R3_H3_R2_H3_R3

open Finset

lemma oma_low_digit_count (p : ℕ) (hp : 2 ≤ p) (d : ℕ) : ∀ S : Finset ℕ,
    (∀ c ∈ S, c < p ^ d ∧ ∀ r : ℕ, r < d → 2 * ((c / p ^ r) % p) < p) →
      S.card ≤ ((p + 1) / 2) ^ d := by
  induction d with
  | zero =>
    intro S hS
    have hsub : S ⊆ range 1 := by
      intro c hc
      have hc1 := (hS c hc).1
      rw [pow_zero] at hc1
      exact mem_range.mpr hc1
    exact (card_le_card hsub).trans (by simp)
  | succ d ih =>
    intro S hS
    have hS' : (S.image (fun c => c / p)).card ≤ ((p + 1) / 2) ^ d := by
      apply ih
      intro c' hc'
      obtain ⟨c, hc, rfl⟩ := mem_image.mp hc'
      obtain ⟨hlt, hdig⟩ := hS c hc
      show c / p < p ^ d ∧ ∀ r : ℕ, r < d → 2 * ((c / p / p ^ r) % p) < p
      refine ⟨?_, ?_⟩
      · rw [Nat.div_lt_iff_lt_mul (by omega)]
        rw [pow_succ] at hlt
        exact hlt
      · intro r hr
        have h1 := hdig (r + 1) (by omega)
        rw [pow_succ', ← Nat.div_div_eq_div_mul] at h1
        exact h1
    have hsub : S ⊆ (range ((p + 1) / 2) ×ˢ S.image (fun c => c / p)).image
        (fun x : ℕ × ℕ => x.1 + p * x.2) := by
      intro c hc
      rw [mem_image]
      refine ⟨(c % p, c / p), mem_product.mpr ⟨mem_range.mpr ?_,
        mem_image.mpr ⟨c, hc, rfl⟩⟩, Nat.mod_add_div c p⟩
      show c % p < (p + 1) / 2
      have h0 := (hS c hc).2 0 (Nat.succ_pos d)
      rw [pow_zero, Nat.div_one] at h0
      omega
    refine (card_le_card hsub).trans ?_
    refine card_image_le.trans ?_
    rw [card_product, card_range, pow_succ']
    exact Nat.mul_le_mul_left _ hS'

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R3_H3_R2_H3_R3.H1 := by
  intro p d hp
  apply oma_low_digit_count p hp d
  intro c hc
  obtain ⟨h1, h2⟩ := mem_filter.mp hc
  exact ⟨mem_range.mp h1, fun r hr => h2 r (mem_range.mpr hr)⟩
