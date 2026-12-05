import OMAReductions.R_Erdos142_erdos_142_variants_lower_R48_H1_R1

-- Double counting: each `x ∈ U` is missed by exactly `2 N - |S|` of the `2 N` shifts
-- (the argument of the first merged proof, applied to the complement).
open Finset in
theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R48_H1_R1.H2 := by
  classical
  intro N S U hN hS hU
  obtain ⟨t, -, h⟩ := exists_le_of_sum_le (s := range (2 * N))
    (f := fun t => (#{x ∈ U | x + N ∉ S.image (t + ·)} : ℝ)) (g := fun _ => #U * (1 - #S / (2 * N)))
    (by simp; omega) (by
      have e := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := range (2 * N)) (t := U)
        fun t x => x + N ∉ S.image (t + ·)
      simp only [bipartiteAbove, bipartiteBelow] at e
      have k : ∀ x ∈ U, #{t ∈ range (2 * N) | x + N ∉ S.image (t + ·)} = 2 * N - #S := fun x hx => by
        have hx := mem_Icc.1 (hU hx)
        have s : S.image (x + N - ·) ⊆ range (2 * N) := by
          intro t; simp; intro b hb; have := mem_Icc.1 (hS hb); omega
        rw [← card_range (2 * N), ← card_image_of_injOn (s := S) (f := (x + N - ·)), ← card_sdiff_of_subset s]
        · congr 1; ext t; simp; intro _
          constructor <;> intro h b hb hh <;> have := mem_Icc.1 (hS hb) <;> exact h b hb (by omega)
        · intro b hb c hc h; have := mem_Icc.1 (hS hb); have := mem_Icc.1 (hS hc); simp at h; omega
      rw [sum_congr rfl k] at e
      have c : #S ≤ 2 * N := by simpa using (card_le_card hS).trans (by simp; omega)
      rw [← Nat.cast_sum, e]
      simp [Nat.cast_sub c]
      field_simp
      rfl)
  exact ⟨t, h⟩
