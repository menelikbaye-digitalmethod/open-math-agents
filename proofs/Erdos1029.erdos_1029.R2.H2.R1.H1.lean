import OMAReductions.R_Erdos1029_erdos_1029_R2_H2_R1

-- Step Erdos1029.erdos_1029.R2.H2.R1.H1: hypothesis H1 of reduction Erdos1029.erdos_1029.R2.H2.R1
-- f k <= B g k <= B g m = (B/A)(A g m) <= (B/A) f m, using that g is monotone from K on.

open Filter Finset SimpleGraph

theorem OMA.solution : OMA.R_Erdos1029_erdos_1029_R2_H2_R1.H1 := by
  intro f g A B K hA hB hg hfg k m hk hkm
  have hmono : ∀ d, g k ≤ g (k + d) := by
    intro d
    induction d with
    | zero => simp
    | succ d ih => exact ih.trans (by rw [← add_assoc]; exact (hg (k + d) (by omega)).2)
  have hgkm : g k ≤ g m := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkm; exact hmono d
  have h1 := (hfg k hk).2
  have h2 := (hfg m (hk.trans hkm)).1
  calc f k ≤ B * g k := h1
    _ ≤ B * g m := mul_le_mul_of_nonneg_left hgkm hB.le
    _ = (B / A) * (A * g m) := by field_simp
    _ ≤ (B / A) * f m := mul_le_mul_of_nonneg_left h2 (div_nonneg hB.le hA.le)
