import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R3_H1_R2
import Mathlib



theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R3_H1_R2.H1 := by
  rintro k N p S hk hp hSsub ⟨a, d, hd0, had⟩
  have hSle : ∀ x ∈ S, x ≤ N := fun x hx => (Finset.mem_Icc.mp (hSsub hx)).2
  have h : ∀ i < k, ∃ x ∈ S, (x : ZMod p) = a + (i : ZMod p) * d := by
    intro i hi
    have := had i hi
    simpa using this
  choose! x hxS hx using h
  have hrel : ∀ i, i + 2 < k → x i + x (i + 2) = 2 * x (i + 1) := by
    intro i hi
    have hz : ((x i + x (i + 2) : ℕ) : ZMod p) = ((2 * x (i + 1) : ℕ) : ZMod p) := by
      push_cast
      rw [hx i (by omega), hx (i + 2) hi, hx (i + 1) (by omega)]
      push_cast
      ring
    have := (ZMod.natCast_eq_natCast_iff' _ _ p).mp hz
    have h1 := hSle _ (hxS i (by omega))
    have h2 := hSle _ (hxS (i + 2) hi)
    have h3 := hSle _ (hxS (i + 1) (by omega))
    rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
  set δ : ℤ := (x 1 : ℤ) - x 0 with hδ
  have hlin : ∀ i, i + 1 < k →
      (x i : ℤ) = x 0 + i * δ ∧ (x (i + 1) : ℤ) = x 0 + (i + 1) * δ := by
    intro i
    induction i with
    | zero => intro _; simp [hδ]
    | succ n ih =>
      intro hn
      obtain ⟨_, h2⟩ := ih (by omega)
      have hr := hrel n (by omega)
      have hr' : (x n : ℤ) + x (n + 2) = 2 * x (n + 1) := by exact_mod_cast hr
      refine ⟨by push_cast; linarith, ?_⟩
      have e1 := (ih (by omega)).1
      push_cast
      linarith
  have hall : ∀ i < k, (x i : ℤ) = x 0 + i * δ := by
    intro i hi
    rcases Nat.eq_zero_or_pos i with h0 | h0
    · subst h0; simp
    · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      rw [(hlin j (by omega)).2]
      push_cast
      ring
  have hδ0 : δ ≠ 0 := by
    intro h0
    have : x 1 = x 0 := by omega
    have e1 := hx 1 (by omega)
    have e0 := hx 0 (by omega)
    rw [this, e0] at e1
    simp at e1
    exact hd0 e1
  rcases lt_or_gt_of_ne hδ0 with hneg | hpos
  · refine ⟨x (k - 1), x 0 - x 1, by omega, ?_⟩
    intro i hi
    have key : x (k - 1) + i * (x 0 - x 1) = x (k - 1 - i) := by
      zify [show x 1 ≤ x 0 by omega]
      rw [hall (k - 1) (by omega), hall (k - 1 - i) (by omega)]
      push_cast [show 1 ≤ k by omega, show i ≤ k - 1 by omega]
      rw [hδ]
      ring
    rw [key]
    exact hxS _ (by omega)
  · refine ⟨x 0, x 1 - x 0, by omega, ?_⟩
    intro i hi
    have key : x 0 + i * (x 1 - x 0) = x i := by
      zify [show x 0 ≤ x 1 by omega]
      rw [hall i hi, hδ]
    rw [key]
    exact hxS i hi
