import OMAReductions.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R2_H2_R1_H2_R1

-- Reduction Erdos101.erdos_101.R3.H2.R2.H2.R3.H2.R2.H2.R1.H2.R1.H1.R1 of step Erdos101.erdos_101.R3.H2.R2.H2.R3.H2.R2.H2.R1.H2.R1.H1
-- Credit: @scott-cmd11

namespace OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R2_H2_R1_H2_R1_H1_R1

open EuclideanGeometry Finset
open scoped Classical

private def HasSlopeSign (σ : ℝ) (L : AffineSubspace ℝ ℝ²) : Prop :=
  ∀ x ∈ L, ∀ y ∈ L, x ≠ y → 0 < σ * (x 0 - y 0) * (x 1 - y 1)

private lemma line_coord_eq_of_pair {p₁ p₂ : ℝ²} (hne : p₁ ≠ p₂) (j : Fin 2)
    (hj : p₁ j = p₂ j) : ∀ q : ℝ², q ∈ line[ℝ, p₁, p₂] ↔ q j = p₁ j := by
  intro q
  constructor
  · intro hq
    rw [mem_affineSpan_pair_iff_exists_lineMap_eq] at hq
    rcases hq with ⟨t, rfl⟩
    simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    rw [hj]; ring
  · intro hq
    rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
    fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one] at hj hq
    · have h1 : p₂ 1 - p₁ 1 ≠ 0 := by
        intro h0; apply hne; ext i; fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one]
        · exact hj
        · linarith
      refine ⟨(q 1 - p₁ 1) / (p₂ 1 - p₁ 1), ?_⟩
      ext i; fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, AffineMap.lineMap_apply_module,
        PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      · rw [hq, ← hj]; ring
      · field_simp [h1]; ring
    · have h0 : p₂ 0 - p₁ 0 ≠ 0 := by
        intro h0; apply hne; ext i; fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one]
        · linarith
        · exact hj
      refine ⟨(q 0 - p₁ 0) / (p₂ 0 - p₁ 0), ?_⟩
      ext i; fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, AffineMap.lineMap_apply_module,
        PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      · field_simp [h0]; ring
      · rw [hq, ← hj]; ring

private lemma axis_lines_card_le {T : Finset ℝ²} {A : Finset (AffineSubspace ℝ ℝ²)} (j : Fin 2)
    (hA : ∀ L ∈ A, ∃ p₁ ∈ T, ∃ p₂ ∈ T, p₁ ≠ p₂ ∧ L = line[ℝ, p₁, p₂]) :
    (A.filter (fun L => ∀ x ∈ L, ∀ y ∈ L, x j = y j)).card ≤ T.card := by
  let S := A.filter (fun L => ∀ x ∈ L, ∀ y ∈ L, x j = y j)
  let f : AffineSubspace ℝ ℝ² → ℝ := fun L =>
    if h : L ∈ A then (hA L h).choose j else 0
  have hf_mem : ∀ L ∈ S, f L ∈ T.image (fun p => p j) := by
    intro L hL
    have hLA : L ∈ A := (Finset.mem_filter.mp hL).1
    dsimp [f]; rw [dif_pos hLA]
    exact Finset.mem_image_of_mem _ (hA L hLA).choose_spec.1
  have hf_inj : Set.InjOn f S := by
    intro L₁ hL₁ L₂ hL₂ hfeq
    have hL₁A : L₁ ∈ A := (Finset.mem_filter.mp hL₁).1
    have hL₂A : L₂ ∈ A := (Finset.mem_filter.mp hL₂).1
    have hconst₁ := (Finset.mem_filter.mp hL₁).2
    have hconst₂ := (Finset.mem_filter.mp hL₂).2
    dsimp [f] at hfeq
    rw [dif_pos hL₁A, dif_pos hL₂A] at hfeq
    set p₁ := (hA L₁ hL₁A).choose
    set p₂ := (hA L₁ hL₁A).choose_spec.2.choose
    obtain ⟨hne₁, hLeq₁⟩ := (hA L₁ hL₁A).choose_spec.2.choose_spec.2
    set q₁ := (hA L₂ hL₂A).choose
    set q₂ := (hA L₂ hL₂A).choose_spec.2.choose
    obtain ⟨hne₂, hLeq₂⟩ := (hA L₂ hL₂A).choose_spec.2.choose_spec.2
    have hp₁L : p₁ ∈ L₁ := hLeq₁.symm ▸ left_mem_affineSpan_pair ℝ p₁ p₂
    have hp₂L : p₂ ∈ L₁ := hLeq₁.symm ▸ right_mem_affineSpan_pair ℝ p₁ p₂
    have hq₁L : q₁ ∈ L₂ := hLeq₂.symm ▸ left_mem_affineSpan_pair ℝ q₁ q₂
    have hq₂L : q₂ ∈ L₂ := hLeq₂.symm ▸ right_mem_affineSpan_pair ℝ q₁ q₂
    ext r
    rw [hLeq₁, hLeq₂,
      line_coord_eq_of_pair hne₁ j (hconst₁ p₁ hp₁L p₂ hp₂L),
      line_coord_eq_of_pair hne₂ j (hconst₂ q₁ hq₁L q₂ hq₂L), hfeq]
  calc S.card ≤ (T.image (fun p => p j)).card := Finset.card_le_card_of_injOn f hf_mem hf_inj
    _ ≤ T.card := Finset.card_image_le

private lemma slope_trichotomy {p₁ p₂ : ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hLeq : L = line[ℝ, p₁, p₂]) :
    (∀ x ∈ L, ∀ y ∈ L, x 0 = y 0) ∨
    (∀ x ∈ L, ∀ y ∈ L, x 1 = y 1) ∨
    HasSlopeSign 1 L ∨ HasSlopeSign (-1) L := by
  have hdiff : ∀ x ∈ L, ∀ y ∈ L, ∃ d : ℝ,
      (x ≠ y → d ≠ 0) ∧ x 0 - y 0 = d * (p₂ 0 - p₁ 0) ∧ x 1 - y 1 = d * (p₂ 1 - p₁ 1) := by
    intro x hx y hy
    rw [hLeq, mem_affineSpan_pair_iff_exists_lineMap_eq] at hx hy
    rcases hx with ⟨tx, rfl⟩
    rcases hy with ⟨ty, rfl⟩
    refine ⟨tx - ty, ?_, ?_, ?_⟩
    · intro hne h0; exact hne (by rw [sub_eq_zero.mp h0])
    · simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    · simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  by_cases h0 : p₂ 0 - p₁ 0 = 0
  · left; intro x hx y hy; obtain ⟨d, -, hd0, -⟩ := hdiff x hx y hy; rw [h0, mul_zero] at hd0; linarith
  · by_cases h1 : p₂ 1 - p₁ 1 = 0
    · right; left; intro x hx y hy; obtain ⟨d, -, -, hd1⟩ := hdiff x hx y hy; rw [h1, mul_zero] at hd1; linarith
    · rcases lt_or_gt_of_ne (mul_ne_zero h0 h1) with hneg | hpos
      · right; right; right
        intro x hx y hy hne; obtain ⟨d, hd, hd0, hd1⟩ := hdiff x hx y hy
        rw [hd0, hd1]; have hd2 : 0 < d ^ 2 := sq_pos_of_ne_zero (hd hne); nlinarith
      · right; right; left
        intro x hx y hy hne; obtain ⟨d, hd, hd0, hd1⟩ := hdiff x hx y hy
        rw [hd0, hd1]; have hd2 : 0 < d ^ 2 := sq_pos_of_ne_zero (hd hne); nlinarith

private def DirStep (σ : ℝ) : Prop :=
  ∀ C : ℕ, 1 ≤ C → ∃ N : ℕ, ∀ T B : Finset ℝ², N ≤ T.card →
    NonCollinearFor 5 (T : Set ℝ²) → B ⊆ T → 3 ≤ B.card → 2 * B.card ≤ T.card →
    B.card ^ 2 ≤ C * T.card →
    (∀ p ∈ T, p ∈ B ∨ ∃ a ∈ B, ∃ b ∈ B, ∃ c ∈ B, ∃ d ∈ B,
        a ≠ b ∧ c ≠ d ∧ line[ℝ, a, b] ≠ line[ℝ, c, d] ∧
        p ∈ line[ℝ, a, b] ∧ p ∈ line[ℝ, c, d]) →
    (∀ G ⊆ B,
      let U := T.filter fun p => ¬ (p ∈ G ∨ ∃ a ∈ G, ∃ b ∈ G, ∃ c ∈ G, ∃ d ∈ G,
        a ≠ b ∧ c ≠ d ∧ line[ℝ, a, b] ≠ line[ℝ, c, d] ∧
        p ∈ line[ℝ, a, b] ∧ p ∈ line[ℝ, c, d])
      (∀ L ∈ linesWithPointsFor 4 (T : Set ℝ²),
        3 ≤ ((T.filter fun p => p ∈ L).filter (fun p => p ∉ U)).card →
        ∃ a ∈ G, ∃ b ∈ G, a ≠ b ∧ line[ℝ, a, b] = L) →
      T.card ^ 2 ≤ 12 * U.card ^ 2) →
    ∀ Adir : Finset (AffineSubspace ℝ ℝ²),
      12 * Adir.card ≤ (T \ B).card * ((T \ B).card - 1) →
      (∀ L ∈ Adir, L ∈ linesWithPointsFor 4 (T : Set ℝ²) ∧ (∀ b ∈ B, b ∉ L) ∧ HasSlopeSign σ L) →
      72 * Adir.card ≤ T.card ^ 2

/-- Positive-slope oblique 4-point lines avoiding `B` satisfy `72 * Apos.card ≤ T.card ^ 2` (with `s` eliminated via `s ≤ 12`). -/
def H1 : Prop := DirStep 1

/-- Negative-slope oblique 4-point lines avoiding `B` satisfy `72 * Aneg.card ≤ T.card ^ 2` (with `s` eliminated via `s ≤ 12`). -/
def H2 : Prop := DirStep (-1)

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R2_H2_R1_H2_R1.H1 := by
  intro h1 h2 s C _ hs12 hC
  obtain ⟨N₁, hN₁⟩ := h1 C hC
  obtain ⟨N₂, hN₂⟩ := h2 C hC
  refine ⟨max (max N₁ N₂) 145, ?_⟩
  intro T B hT h5 hBT hB3 h2B hB2 hgen hG A _ h12A hA
  have hG12 : ∀ G ⊆ B,
      let U := T.filter fun p => ¬ (p ∈ G ∨ ∃ a ∈ G, ∃ b ∈ G, ∃ c ∈ G, ∃ d ∈ G,
        a ≠ b ∧ c ≠ d ∧ line[ℝ, a, b] ≠ line[ℝ, c, d] ∧
        p ∈ line[ℝ, a, b] ∧ p ∈ line[ℝ, c, d])
      (∀ L ∈ linesWithPointsFor 4 (T : Set ℝ²),
        3 ≤ ((T.filter fun p => p ∈ L).filter (fun p => p ∉ U)).card →
        ∃ a ∈ G, ∃ b ∈ G, a ≠ b ∧ line[ℝ, a, b] = L) →
      T.card ^ 2 ≤ 12 * U.card ^ 2 := by
    intro G hGB U hL
    have hle := hG G hGB hL
    calc T.card ^ 2 ≤ s * U.card ^ 2 := hle
      _ ≤ 12 * U.card ^ 2 := Nat.mul_le_mul_right _ hs12
  have hA_pts : ∀ L ∈ A, ∃ p₁ ∈ T, ∃ p₂ ∈ T, p₁ ≠ p₂ ∧ L = line[ℝ, p₁, p₂] := by
    intro L hL
    obtain ⟨⟨p₁, hp₁, p₂, hp₂, hne, hLeq⟩, _⟩ := (hA L hL).1
    exact ⟨p₁, hp₁, p₂, hp₂, hne, hLeq.symm⟩
  let Av := A.filter (fun L => ∀ x ∈ L, ∀ y ∈ L, x 0 = y 0)
  let Ah := A.filter (fun L => ∀ x ∈ L, ∀ y ∈ L, x 1 = y 1)
  let Apos := A.filter (fun L => HasSlopeSign 1 L)
  let Aneg := A.filter (fun L => HasSlopeSign (-1) L)
  have hAv : Av.card ≤ T.card := axis_lines_card_le 0 hA_pts
  have hAh : Ah.card ≤ T.card := axis_lines_card_le 1 hA_pts
  have hcov : A ⊆ Av ∪ Ah ∪ Apos ∪ Aneg := by
    intro L hL
    obtain ⟨p₁, -, p₂, -, -, hLeq⟩ := hA_pts L hL
    simp only [Finset.mem_union, Av, Ah, Apos, Aneg, Finset.mem_filter]
    rcases slope_trichotomy hLeq with hv | hh | hp | hn
    · left; left; left; exact ⟨hL, hv⟩
    · left; left; right; exact ⟨hL, hh⟩
    · left; right; exact ⟨hL, hp⟩
    · right; exact ⟨hL, hn⟩
  have hcard_cov : A.card ≤ Av.card + Ah.card + Apos.card + Aneg.card := by
    calc A.card ≤ (Av ∪ Ah ∪ Apos ∪ Aneg).card := Finset.card_le_card hcov
      _ ≤ (Av ∪ Ah ∪ Apos).card + Aneg.card := Finset.card_union_le _ _
      _ ≤ (Av ∪ Ah).card + Apos.card + Aneg.card := by
          have := Finset.card_union_le (Av ∪ Ah) Apos; omega
      _ ≤ Av.card + Ah.card + Apos.card + Aneg.card := by
          have := Finset.card_union_le Av Ah; omega
  have hN1T : N₁ ≤ T.card := le_trans (le_trans (le_max_left N₁ N₂) (le_max_left _ _)) hT
  have hN2T : N₂ ≤ T.card := le_trans (le_trans (le_max_right N₁ N₂) (le_max_left _ _)) hT
  have h145 : 145 ≤ T.card := le_trans (le_max_right _ _) hT
  have hpos_le : 72 * Apos.card ≤ T.card ^ 2 := by
    apply hN₁ T B hN1T h5 hBT hB3 h2B hB2 hgen hG12 Apos
    · have hsub : Apos.card ≤ A.card := Finset.card_le_card (Finset.filter_subset _ _)
      omega
    · intro L hL
      have hLA := (Finset.mem_filter.mp hL).1
      exact ⟨(hA L hLA).1, (hA L hLA).2, (Finset.mem_filter.mp hL).2⟩
  have hneg_le : 72 * Aneg.card ≤ T.card ^ 2 := by
    apply hN₂ T B hN2T h5 hBT hB3 h2B hB2 hgen hG12 Aneg
    · have hsub : Aneg.card ≤ A.card := Finset.card_le_card (Finset.filter_subset _ _)
      omega
    · intro L hL
      have hLA := (Finset.mem_filter.mp hL).1
      exact ⟨(hA L hLA).1, (hA L hLA).2, (Finset.mem_filter.mp hL).2⟩
  have h144T : 144 * T.card < T.card ^ 2 := by
    rw [sq]; exact Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
  have h24A : 24 * A.card < T.card ^ 2 := by
    have h72A : 72 * A.card ≤ 144 * T.card + 72 * Apos.card + 72 * Aneg.card := by omega
    omega
  have h2s : 2 * s * A.card ≤ 24 * A.card := Nat.mul_le_mul_right A.card (by omega)
  omega

end OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R2_H2_R1_H2_R1_H1_R1
