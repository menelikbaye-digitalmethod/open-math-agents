import OMAReductions.R_Erdos101_erdos_101_R3_H2_R6_H2_R1_H2_R3

-- Step Erdos101.erdos_101.R3.H2.R6.H2.R1.H2.R3.H2: hypothesis H2 of reduction Erdos101.erdos_101.R3.H2.R6.H2.R1.H2.R3
-- Credit: @josusanmartin
-- Each such line is determined by a point of B and another point of U on it, so there are at most |B| |T| of them, and |B| is at most the square root of C |T|.

open EuclideanGeometry

lemma oma_mem_lines {S : Set ℝ²} {L : AffineSubspace ℝ ℝ²} (h : L ∈ linesWithPointsFor 4 S) :
    (∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ affineSpan ℝ {a, b} = L) ∧ ((L : Set ℝ²) ∩ S).ncard = 4 := by
  obtain ⟨⟨a, ha, b, hb, hab, hL⟩, h4⟩ := h
  exact ⟨⟨a, ha, b, hb, hab, hL⟩, h4⟩

lemma oma_line_eq {L : AffineSubspace ℝ ℝ²} {a b p x : ℝ²} (hab : a ≠ b)
    (hL : affineSpan ℝ {a, b} = L) (hp : p ∈ L) (hx : x ∈ L) (hpx : p ≠ x) :
    L = affineSpan ℝ {p, x} := by
  subst hL
  have hcol := collinear_insert_insert_of_mem_affineSpan_pair hp hx
  have h1 := hcol.affineSpan_eq_of_ne (by simp) (by simp) hpx
  have h2 := hcol.affineSpan_eq_of_ne (by simp) (by simp) hab
  exact h2.trans h1.symm

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R6_H2_R1_H2_R3.H2 := by
  classical
  intro s C
  refine ⟨16 * s ^ 2 * C + 1, ?_⟩
  intro T B U hN hB hU A hA
  have h1 : ∀ L ∈ A, ∃ a ∈ B, a ∈ L := fun L hL => (hA L hL).2
  choose! fa hfa hfaL using h1
  have h2 : ∀ L ∈ A, ∃ u ∈ U, u ∈ L ∧ u ≠ fa L := by
    intro L hL
    have h4 := (oma_mem_lines (hA L hL).1).2
    obtain ⟨b, hb, hba⟩ := Set.exists_ne_of_one_lt_ncard (show 1 < ((L : Set ℝ²) ∩ (U : Set ℝ²)).ncard by omega) (fa L)
    exact ⟨b, Finset.mem_coe.mp hb.2, hb.1, hba⟩
  choose! fu hfu hfuL hne using h2
  have hLeq : ∀ L ∈ A, L = affineSpan ℝ {fa L, fu L} := by
    intro L hL
    obtain ⟨a, _, b, _, hab, hLe⟩ := (oma_mem_lines (hA L hL).1).1
    exact oma_line_eq hab hLe (hfaL L hL) (hfuL L hL) (hne L hL).symm
  have hinj : A.card ≤ (B ×ˢ U).card := by
    apply Finset.card_le_card_of_injOn (fun L => (fa L, fu L))
    · intro L hL
      try simp only [Finset.mem_coe] at hL ⊢
      exact Finset.mem_product.mpr ⟨hfa L hL, hfu L hL⟩
    · intro L hL L' hL' heq
      try simp only [Finset.mem_coe] at hL hL'
      have hh : (fa L, fu L) = (fa L', fu L') := heq
      have e1 := (Prod.mk.inj hh).1
      have e2 := (Prod.mk.inj hh).2
      refine (hLeq L hL).trans ?_
      rw [e1, e2]
      exact (hLeq L' hL').symm
  rw [Finset.card_product] at hinj
  have hUT : U.card ≤ T.card := Finset.card_le_card hU
  have k1 : 16 * s ^ 2 * (B.card ^ 2) ≤ 16 * s ^ 2 * (C * T.card) := Nat.mul_le_mul_left _ hB
  have k2 : 16 * s ^ 2 * C * T.card ≤ T.card * T.card := Nat.mul_le_mul_right _ (by omega)
  have k3 : (4 * s * B.card) * (4 * s * B.card) ≤ T.card * T.card := by
    calc (4 * s * B.card) * (4 * s * B.card) = 16 * s ^ 2 * (B.card ^ 2) := by ring
      _ ≤ 16 * s ^ 2 * (C * T.card) := k1
      _ = 16 * s ^ 2 * C * T.card := by ring
      _ ≤ T.card * T.card := k2
  have k4 : 4 * s * B.card ≤ T.card := Nat.mul_self_le_mul_self_iff.mp k3
  calc 4 * s * A.card ≤ 4 * s * (B.card * U.card) := Nat.mul_le_mul_left _ hinj
    _ ≤ 4 * s * (B.card * T.card) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hUT)
    _ = (4 * s * B.card) * T.card := by ring
    _ ≤ T.card * T.card := Nat.mul_le_mul_right _ k4
    _ = T.card ^ 2 := by ring
