import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R3_H2_R2_H2_R2_H2_R1

namespace OMA.P142sol

lemma cast_inj {p x y : ℕ} (hx : x < p) (hy : y < p)
    (h : (x : ZMod p) = (y : ZMod p)) : x = y := by
  rw [ZMod.natCast_eq_natCast_iff'] at h
  rwa [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at h

lemma int_zero {p : ℕ} {v : ℤ} (hv : (v : ZMod p) = 0) (hb : |v| < p) : v = 0 := by
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hv
  obtain ⟨c, rfl⟩ := hv
  rw [abs_lt] at hb
  have hp : (0 : ℤ) ≤ p := by positivity
  rcases lt_trichotomy c 0 with h | h | h
  · exfalso
    nlinarith
  · simp [h]
  · exfalso
    nlinarith

end OMA.P142sol

open OMA.P142sol in
theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R3_H2_R2_H2_R2_H2_R1.H1 := by
  intro k N p hk hp S hS hno
  classical
  refine ⟨S.image (fun n : ℕ => (n : ZMod p)), ?_, ?_⟩
  · apply Finset.card_image_of_injOn
    intro x hx y hy hxy
    have hx' := Finset.mem_Icc.mp (hS hx)
    have hy' := Finset.mem_Icc.mp (hS hy)
    exact cast_inj (by omega) (by omega) hxy
  · rintro ⟨a, d, hd, hAP⟩
    have hmem : ∀ i, ∃ x : ℕ, i < k → x ∈ S ∧ (x : ZMod p) = a + (i : ZMod p) * d := by
      intro i
      by_cases hi : i < k
      · obtain ⟨x, hx, hxe⟩ := Finset.mem_image.mp (hAP i hi)
        exact ⟨x, fun _ => ⟨hx, hxe⟩⟩
      · exact ⟨0, fun h => absurd h hi⟩
    choose x hx using hmem
    have hbd : ∀ i, i < k → 1 ≤ x i ∧ x i ≤ N := fun i hi => Finset.mem_Icc.mp (hS (hx i hi).1)
    have h3 : ∀ i, i + 2 < k → (x i : ℤ) + x (i+2) = 2 * x (i+1) := by
      intro i hi
      have e : (((x i : ℤ) + x (i+2) - 2 * x (i+1) : ℤ) : ZMod p) = 0 := by
        have e0 := (hx i (by omega)).2
        have e1 := (hx (i+1) (by omega)).2
        have e2 := (hx (i+2) (by omega)).2
        push_cast
        rw [e0, e1, e2]
        push_cast
        ring
      have b0 := hbd i (by omega)
      have b1 := hbd (i+1) (by omega)
      have b2 := hbd (i+2) (by omega)
      have := int_zero e (by rw [abs_lt]; constructor <;> omega)
      linarith
    have hlin : ∀ i, i < k → (x i : ℤ) = x 0 + i * ((x 1 : ℤ) - x 0) := by
      intro i
      induction i using Nat.strong_induction_on with
      | _ i ih =>
        intro hi
        match i, ih with
        | 0, _ => simp
        | 1, _ => simp
        | j+2, ih =>
          have h := h3 j hi
          have a0 := ih j (by omega) (by omega)
          have a1 := ih (j+1) (by omega) (by omega)
          push_cast at a1 ⊢
          linear_combination h + 2 * a1 - a0
    have he : (x 1 : ℤ) - x 0 ≠ 0 := by
      intro h0
      have h10 : x 1 = x 0 := by omega
      apply hd
      have e0 := (hx 0 (by omega)).2
      have e1 := (hx 1 (by omega)).2
      rw [h10, e0] at e1
      simpa using e1
    rcases lt_or_gt_of_ne he with hneg | hpos
    · apply hno
      refine ⟨x (k-1), ((x 0 : ℤ) - x 1).toNat, by omega, ?_⟩
      intro i hi
      obtain ⟨m, hm⟩ : ∃ m, k - 1 = m + i := ⟨k-1-i, by omega⟩
      have key : x (k-1) + i * ((x 0 : ℤ) - x 1).toNat = x m := by
        have ht : ((((x 0 : ℤ) - x 1).toNat : ℕ) : ℤ) = (x 0 : ℤ) - x 1 :=
          Int.toNat_of_nonneg (by omega)
        have l1 := hlin (m+i) (by omega)
        have l2 := hlin m (by omega)
        rw [hm]
        zify
        rw [ht]
        push_cast at l1
        linear_combination l1 - l2
      rw [key]
      exact (hx m (by omega)).1
    · apply hno
      refine ⟨x 0, ((x 1 : ℤ) - x 0).toNat, by omega, ?_⟩
      intro i hi
      have key : x 0 + i * ((x 1 : ℤ) - x 0).toNat = x i := by
        have ht : ((((x 1 : ℤ) - x 0).toNat : ℕ) : ℤ) = (x 1 : ℤ) - x 0 :=
          Int.toNat_of_nonneg (by omega)
        have l1 := hlin i hi
        zify
        rw [ht]
        linear_combination -l1
      rw [key]
      exact (hx i hi).1
