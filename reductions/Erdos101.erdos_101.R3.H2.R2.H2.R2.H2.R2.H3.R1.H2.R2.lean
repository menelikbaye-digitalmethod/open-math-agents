import OMAReductions.R_Erdos101_erdos_101_R3_H2_R2_H2_R2_H2_R2_H3_R1
import Mathlib

-- Reduction Erdos101.erdos_101.R3.H2.R2.H2.R2.H2.R2.H3.R1.H2.R2 of step Erdos101.erdos_101.R3.H2.R2.H2.R2.H2.R2.H3.R1.H2
-- Credit: @joshuadc11

/-! Elementary reduction of Erdős 101 `H2`:
1. Eliminates `s ≤ 14` (`15 ≤ s`) directly from `12 * L4(T) + 2 * L2(T) ≤ |T| * (|T| - 1)` and `L4(T) ≤ L2(T)`.
2. Eliminates `C = 0` (`1 ≤ C`, `1 ≤ B.card`, `3 ≤ U.card`).
3. Proves every 4-rich line of `U = T \ B` is a 4-rich line of `T` disjoint from `B`, extracts a non-`B`-spanned
   4-rich line of `T` from the `G = B` case, and splits `U`'s 4-rich lines into positive-slope (`H1`) and
   negative-slope (`H2`) families. -/

namespace OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R2_H2_R2_H3_R1_H2_R2

open EuclideanGeometry
open scoped Classical

private theorem lines_finite (k : ℕ) (T : Finset ℝ²) :
    (linesWithPointsFor k (T : Set ℝ²)).Finite := by
  apply (T.finite_toSet.image2 (fun p q => line[ℝ, p, q]) T.finite_toSet).subset
  rintro L ⟨⟨p, hp, q, hq, _, he⟩, _⟩
  exact ⟨p, hp, q, hq, he⟩

private theorem line_points_card {k : ℕ} {T : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor k (T : Set ℝ²)) :
    (T.filter (fun p => p ∈ L)).card = k := by
  have he : ((T.filter (fun p => p ∈ L) : Finset ℝ²) : Set ℝ²) = (L : Set ℝ²) ∩ T := by
    ext p
    simp [and_comm]
  rw [← Set.ncard_coe_finset, he]
  exact hL.2

private theorem line_eq_of_mem {k : ℕ} {T : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor k (T : Set ℝ²)) {p q : ℝ²}
    (hp : p ∈ L) (hq : q ∈ L) (hne : p ≠ q) : line[ℝ, p, q] = L := by
  obtain ⟨⟨a, _, b, _, _, rfl⟩, _⟩ := hL
  exact affineSpan_pair_eq_of_mem_of_mem_of_ne hp hq hne

private theorem s_ge_15 {s : ℕ} {T : Finset ℝ²} (_hs : 0 < s) (h5 : 5 ≤ T.card)
    (hmel : (linesWithPointsFor 4 (T : Set ℝ²)).ncard ≤ (linesWithPointsFor 2 (T : Set ℝ²)).ncard)
    (hT4 : T.card ^ 2 ≤ s * (linesWithPointsFor 4 (T : Set ℝ²)).ncard) : 15 ≤ s := by
  let A4 := (lines_finite 4 T).toFinset
  let A2 := (lines_finite 2 T).toFinset
  have hA4_card : A4.card = (linesWithPointsFor 4 (T : Set ℝ²)).ncard := by
    rw [← Set.ncard_coe_finset A4]
    congr 1
    ext L
    simp [A4]
  have hA2_card : A2.card = (linesWithPointsFor 2 (T : Set ℝ²)).ncard := by
    rw [← Set.ncard_coe_finset A2]
    congr 1
    ext L
    simp [A2]
  have hdisj42 : Disjoint A4 A2 := by
    rw [Finset.disjoint_left]
    intro L hL4 hL2
    have h4L : L ∈ linesWithPointsFor 4 (T : Set ℝ²) := by simpa [A4] using hL4
    have h2L : L ∈ linesWithPointsFor 2 (T : Set ℝ²) := by simpa [A2] using hL2
    have c4 := line_points_card h4L
    have c2 := line_points_card h2L
    omega
  let pairs : AffineSubspace ℝ ℝ² → Finset (ℝ² × ℝ²) :=
    fun L => (T.filter (fun p => p ∈ L)).offDiag
  have hsub : (A4 ∪ A2).biUnion pairs ⊆ T.offDiag := by
    intro xy hxy
    obtain ⟨L, _, hxyL⟩ := Finset.mem_biUnion.mp hxy
    rw [Finset.mem_offDiag] at hxyL ⊢
    exact ⟨(Finset.mem_filter.mp hxyL.1).1, (Finset.mem_filter.mp hxyL.2.1).1, hxyL.2.2⟩
  have hpw : ((A4 ∪ A2 : Finset (AffineSubspace ℝ ℝ²)) : Set (AffineSubspace ℝ ℝ²)).PairwiseDisjoint
      pairs := by
    intro L hL M hM hne
    refine Finset.disjoint_left.mpr fun xy hxyL hxyM => ?_
    rw [Finset.mem_offDiag] at hxyL hxyM
    have hLmem : L ∈ linesWithPointsFor 4 (T : Set ℝ²) ∨ L ∈ linesWithPointsFor 2 (T : Set ℝ²) := by
      simpa [A4, A2] using hL
    have hMmem : M ∈ linesWithPointsFor 4 (T : Set ℝ²) ∨ M ∈ linesWithPointsFor 2 (T : Set ℝ²) := by
      simpa [A4, A2] using hM
    have hLx : xy.1 ∈ L := (Finset.mem_filter.mp hxyL.1).2
    have hLy : xy.2 ∈ L := (Finset.mem_filter.mp hxyL.2.1).2
    have hMx : xy.1 ∈ M := (Finset.mem_filter.mp hxyM.1).2
    have hMy : xy.2 ∈ M := (Finset.mem_filter.mp hxyM.2.1).2
    have h1 : line[ℝ, xy.1, xy.2] = L := by
      rcases hLmem with h | h <;> exact line_eq_of_mem h hLx hLy hxyL.2.2
    have h2 : line[ℝ, xy.1, xy.2] = M := by
      rcases hMmem with h | h <;> exact line_eq_of_mem h hMx hMy hxyM.2.2
    exact hne (h1.symm.trans h2)
  have h4_pairs : ∀ L ∈ A4, (pairs L).card = 12 := by
    intro L hL
    have hL' : L ∈ linesWithPointsFor 4 (T : Set ℝ²) := by simpa [A4] using hL
    dsimp [pairs]
    rw [Finset.offDiag_card, line_points_card hL']
  have h2_pairs : ∀ L ∈ A2, (pairs L).card = 2 := by
    intro L hL
    have hL' : L ∈ linesWithPointsFor 2 (T : Set ℝ²) := by simpa [A2] using hL
    dsimp [pairs]
    rw [Finset.offDiag_card, line_points_card hL']
  have hsum : 12 * A4.card + 2 * A2.card ≤ T.card * T.card - T.card := by
    calc 12 * A4.card + 2 * A2.card
        = (∑ L ∈ A4, (pairs L).card) + (∑ L ∈ A2, (pairs L).card) := by
          rw [Finset.sum_congr rfl h4_pairs, Finset.sum_congr rfl h2_pairs,
            Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul, mul_comm A4.card 12,
            mul_comm A2.card 2]
      _ = ∑ L ∈ A4 ∪ A2, (pairs L).card := (Finset.sum_union hdisj42).symm
      _ = ((A4 ∪ A2).biUnion pairs).card := (Finset.card_biUnion hpw).symm
      _ ≤ T.offDiag.card := Finset.card_le_card hsub
      _ = T.card * T.card - T.card := Finset.offDiag_card T
  have hsum' : 12 * (linesWithPointsFor 4 (T : Set ℝ²)).ncard +
      2 * (linesWithPointsFor 2 (T : Set ℝ²)).ncard ≤ T.card * T.card - T.card := by
    simpa [hA4_card, hA2_card] using hsum
  have h14 : 14 * (linesWithPointsFor 4 (T : Set ℝ²)).ncard ≤ T.card * T.card - T.card := by
    omega
  have hsq : T.card * T.card - T.card < T.card ^ 2 := by
    rw [sq]
    have hle : T.card ≤ T.card * T.card := by nlinarith
    omega
  have hmul : 14 * (linesWithPointsFor 4 (T : Set ℝ²)).ncard <
      s * (linesWithPointsFor 4 (T : Set ℝ²)).ncard := lt_of_le_of_lt h14 (lt_of_lt_of_le hsq hT4)
  nlinarith

private theorem C_pos_and_B_pos {C : ℕ} {T B : Finset ℝ²} (h5 : 5 ≤ T.card)
    (hB2 : B.card ^ 2 ≤ C * T.card) (hT2U : T.card ≤ 2 * (T \ B).card)
    (hUB2 : (T \ B).card ≤ 2 * B.card ^ 2) :
    1 ≤ C ∧ 1 ≤ B.card ∧ 3 ≤ (T \ B).card := by
  have hU3 : 3 ≤ (T \ B).card := by omega
  have hB1 : 1 ≤ B.card := by
    by_contra hB0
    have hz : B.card = 0 := by omega
    rw [hz] at hUB2
    omega
  have hC1 : 1 ≤ C := by
    by_contra hC0
    have hz : C = 0 := by omega
    rw [hz, zero_mul] at hB2
    nlinarith
  exact ⟨hC1, hB1, hU3⟩

private lemma line_coord_eq_of_pair {p₁ p₂ : ℝ²} (hne : p₁ ≠ p₂) (j : Fin 2)
    (hj : p₁ j = p₂ j) : ∀ q : ℝ², q ∈ line[ℝ, p₁, p₂] ↔ q j = p₁ j := by
  intro q
  constructor
  · intro hq
    rw [mem_affineSpan_pair_iff_exists_lineMap_eq] at hq
    rcases hq with ⟨t, rfl⟩
    simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    rw [hj]
    ring
  · intro hq
    rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
    fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one] at hj hq
    · have h1 : p₂ 1 - p₁ 1 ≠ 0 := by
        intro h0
        apply hne
        ext i
        fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one]
        · exact hj
        · linarith
      refine ⟨(q 1 - p₁ 1) / (p₂ 1 - p₁ 1), ?_⟩
      ext i
      fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, AffineMap.lineMap_apply_module,
        PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      · rw [hq, ← hj]; ring
      · field_simp [h1]; ring
    · have h0 : p₂ 0 - p₁ 0 ≠ 0 := by
        intro h0
        apply hne
        ext i
        fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one]
        · linarith
        · exact hj
      refine ⟨(q 0 - p₁ 0) / (p₂ 0 - p₁ 0), ?_⟩
      ext i
      fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, AffineMap.lineMap_apply_module,
        PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      · field_simp [h0]; ring
      · rw [hq, ← hj]; ring

private lemma axis_lines_card_le {W : Finset ℝ²} {A : Finset (AffineSubspace ℝ ℝ²)} (j : Fin 2)
    (hA : ∀ L ∈ A, ∃ p₁ ∈ W, ∃ p₂ ∈ W, p₁ ≠ p₂ ∧ L = line[ℝ, p₁, p₂]) :
    (A.filter (fun L => ∀ x ∈ L, ∀ y ∈ L, x j = y j)).card ≤ W.card := by
  let S := A.filter (fun L => ∀ x ∈ L, ∀ y ∈ L, x j = y j)
  let f : AffineSubspace ℝ ℝ² → ℝ := fun L =>
    if h : L ∈ A then (hA L h).choose j else 0
  have hf_mem : ∀ L ∈ S, f L ∈ W.image (fun p => p j) := by
    intro L hL
    have hLA : L ∈ A := (Finset.mem_filter.mp hL).1
    dsimp [f]
    rw [dif_pos hLA]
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
  calc S.card ≤ (W.image (fun p => p j)).card :=
        Finset.card_le_card_of_injOn f hf_mem hf_inj
    _ ≤ W.card := Finset.card_image_le

private lemma slope_trichotomy {p₁ p₂ : ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hLeq : L = line[ℝ, p₁, p₂]) :
    (∀ x ∈ L, ∀ y ∈ L, x 0 = y 0) ∨
    (∀ x ∈ L, ∀ y ∈ L, x 1 = y 1) ∨
    (∀ x ∈ L, ∀ y ∈ L, x ≠ y → 0 < (x 0 - y 0) * (x 1 - y 1)) ∨
    (∀ x ∈ L, ∀ y ∈ L, x ≠ y → 0 < -1 * (x 0 - y 0) * (x 1 - y 1)) := by
  have hdiff : ∀ x ∈ L, ∀ y ∈ L, ∃ d : ℝ,
      (x ≠ y → d ≠ 0) ∧ x 0 - y 0 = d * (p₂ 0 - p₁ 0) ∧ x 1 - y 1 = d * (p₂ 1 - p₁ 1) := by
    intro x hx y hy
    rw [hLeq, mem_affineSpan_pair_iff_exists_lineMap_eq] at hx hy
    rcases hx with ⟨tx, rfl⟩
    rcases hy with ⟨ty, rfl⟩
    refine ⟨tx - ty, ?_, ?_, ?_⟩
    · intro hne h0
      exact hne (by rw [sub_eq_zero.mp h0])
    · simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    · simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
  by_cases h0 : p₂ 0 - p₁ 0 = 0
  · left
    intro x hx y hy
    obtain ⟨d, -, hd0, -⟩ := hdiff x hx y hy
    rw [h0, mul_zero] at hd0
    linarith
  · by_cases h1 : p₂ 1 - p₁ 1 = 0
    · right; left
      intro x hx y hy
      obtain ⟨d, -, -, hd1⟩ := hdiff x hx y hy
      rw [h1, mul_zero] at hd1
      linarith
    · rcases lt_or_gt_of_ne (mul_ne_zero h0 h1) with hneg | hpos
      · right; right; right
        intro x hx y hy hne
        obtain ⟨d, hd, hd0, hd1⟩ := hdiff x hx y hy
        rw [hd0, hd1]
        have hd2 : 0 < d ^ 2 := sq_pos_of_ne_zero (hd hne)
        nlinarith
      · right; right; left
        intro x hx y hy hne
        obtain ⟨d, hd, hd0, hd1⟩ := hdiff x hx y hy
        rw [hd0, hd1]
        have hd2 : 0 < d ^ 2 := sq_pos_of_ne_zero (hd hne)
        nlinarith

private theorem u_four_line_in_T_disjoint_B {T B : Finset ℝ²} (h5 : NonCollinearFor 5 (T : Set ℝ²))
    (hBT : B ⊆ T) {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 ((T \ B : Finset ℝ²) : Set ℝ²)) :
    L ∈ linesWithPointsFor 4 (T : Set ℝ²) ∧ ∀ b ∈ B, b ∉ L := by
  rcases hL with ⟨⟨p, hp, q, hq, hpq, hLpq⟩, hcard⟩
  have hpT : p ∈ (T : Set ℝ²) := Finset.mem_coe.mpr (Finset.mem_sdiff.mp (Finset.mem_coe.mp hp)).1
  have hqT : q ∈ (T : Set ℝ²) := Finset.mem_coe.mpr (Finset.mem_sdiff.mp (Finset.mem_coe.mp hq)).1
  have hdet : L ∈ { affineSpan ℝ {p', q'} | (p' ∈ (T : Set ℝ²)) (q' ∈ (T : Set ℝ²)) (_ : p' ≠ q') } :=
    ⟨p, hpT, q, hqT, hpq, hLpq⟩
  have hAU : ((T \ B).filter (fun x => x ∈ L)).card = 4 := by
    have hset : (((T \ B).filter (fun x => x ∈ L) : Finset ℝ²) : Set ℝ²) =
        (L : Set ℝ²) ∩ ((T \ B : Finset ℝ²) : Set ℝ²) := by
      ext x
      simp [and_comm]
    rw [← Set.ncard_coe_finset, hset]
    exact hcard
  have hdisj : ∀ b ∈ B, b ∉ L := by
    intro b hbB hbL
    let A := insert b ((T \ B).filter (fun x => x ∈ L))
    have hb_not : b ∉ (T \ B).filter (fun x => x ∈ L) := by
      intro hmem
      exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hmem).1).2 hbB
    have hAcard : A.card = 5 := by
      rw [Finset.card_insert_of_notMem hb_not, hAU]
    have hAT : A ⊆ T := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact hBT hbB
      · exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hx').1).1
    have hAcol : Collinear ℝ (A : Set ℝ²) := by
      rw [collinear_iff_exists_forall_eq_smul_vadd]
      refine ⟨p, q - p, fun x hx => ?_⟩
      have hxL : x ∈ L := by
        rcases Finset.mem_insert.mp (Finset.mem_coe.mp hx) with rfl | hx'
        · exact hbL
        · exact (Finset.mem_filter.mp hx').2
      rw [← hLpq] at hxL
      obtain ⟨t, ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hxL
      exact ⟨t, by simpa [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add] using ht.symm⟩
    exact h5 (A : Set ℝ²) (Finset.coe_subset.mpr hAT) A.finite_toSet (by simpa using hAcard) hAcol
  have hTL : (L : Set ℝ²) ∩ (T : Set ℝ²) = (L : Set ℝ²) ∩ ((T \ B : Finset ℝ²) : Set ℝ²) := by
    ext x
    constructor
    · rintro ⟨hxL, hxT⟩
      refine ⟨hxL, Finset.mem_coe.mpr (Finset.mem_sdiff.mpr ⟨Finset.mem_coe.mp hxT, ?_⟩)⟩
      intro hxB
      exact hdisj x hxB hxL
    · rintro ⟨hxL, hxU⟩
      exact ⟨hxL, Finset.mem_coe.mpr (Finset.mem_sdiff.mp (Finset.mem_coe.mp hxU)).1⟩
  refine ⟨⟨hdet, ?_⟩, hdisj⟩
  rw [hTL]
  exact hcard

private theorem non_B_spanned_four_line {s : ℕ} {T B : Finset ℝ²} (h5 : 5 ≤ T.card)
    (hcov : ∀ p ∈ T, p ∈ B ∨ ∃ a ∈ B, ∃ b ∈ B, ∃ c ∈ B, ∃ d ∈ B,
      a ≠ b ∧ c ≠ d ∧ line[ℝ, a, b] ≠ line[ℝ, c, d] ∧ p ∈ line[ℝ, a, b] ∧ p ∈ line[ℝ, c, d])
    (hG : ∀ G ⊆ B,
      let U := T.filter fun p => ¬ (p ∈ G ∨ ∃ a ∈ G, ∃ b ∈ G, ∃ c ∈ G, ∃ d ∈ G,
        a ≠ b ∧ c ≠ d ∧ line[ℝ, a, b] ≠ line[ℝ, c, d] ∧ p ∈ line[ℝ, a, b] ∧ p ∈ line[ℝ, c, d])
      (∀ L ∈ linesWithPointsFor 4 (T : Set ℝ²),
        3 ≤ ((T.filter fun p => p ∈ L).filter (fun p => p ∉ U)).card →
        ∃ a ∈ G, ∃ b ∈ G, a ≠ b ∧ line[ℝ, a, b] = L) →
      T.card ^ 2 ≤ s * U.card ^ 2) :
    ∃ L ∈ linesWithPointsFor 4 (T : Set ℝ²), ¬ ∃ a ∈ B, ∃ b ∈ B, a ≠ b ∧ line[ℝ, a, b] = L := by
  by_contra! hno
  have hle := hG B Finset.Subset.rfl (fun L hL _ => hno L hL)
  have hUempty : (T.filter fun p => ¬ (p ∈ B ∨ ∃ a ∈ B, ∃ b ∈ B, ∃ c ∈ B, ∃ d ∈ B,
      a ≠ b ∧ c ≠ d ∧ line[ℝ, a, b] ≠ line[ℝ, c, d] ∧ p ∈ line[ℝ, a, b] ∧ p ∈ line[ℝ, c, d])) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro p hp
    push Not
    exact hcov p hp
  rw [hUempty, Finset.card_empty] at hle
  nlinarith

private theorem slope_split_pos_neg {s : ℕ} {U : Finset ℝ²} (h8s : 8 * s ≤ U.card)
    (h3U : 3 * U.card ^ 2 ≤ 4 * s * (linesWithPointsFor 4 (U : Set ℝ²)).ncard) :
    ∃ A : Finset (AffineSubspace ℝ ℝ²),
      (∀ L ∈ A, L ∈ linesWithPointsFor 4 (U : Set ℝ²)) ∧
      ((∀ L ∈ A, ∀ x ∈ L, ∀ y ∈ L, x ≠ y → 0 < (x 0 - y 0) * (x 1 - y 1)) ∨
       (∀ L ∈ A, ∀ x ∈ L, ∀ y ∈ L, x ≠ y → 0 < -1 * (x 0 - y 0) * (x 1 - y 1))) ∧
      U.card ^ 2 ≤ 4 * s * A.card := by
  let A4 := ((U ×ˢ U).image (fun pq => line[ℝ, pq.1, pq.2])).filter
    (fun L => L ∈ linesWithPointsFor 4 (U : Set ℝ²))
  have hA4_coe : (A4 : Set (AffineSubspace ℝ ℝ²)) = linesWithPointsFor 4 (U : Set ℝ²) := by
    ext L
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_image, Finset.mem_product, Prod.exists,
      A4, and_iff_right_iff_imp]
    rintro ⟨⟨p, hp, q, hq, -, hL⟩, -⟩
    exact ⟨p, q, ⟨Finset.mem_coe.mp hp, Finset.mem_coe.mp hq⟩, hL⟩
  have hA4_card : A4.card = (linesWithPointsFor 4 (U : Set ℝ²)).ncard := by
    rw [← Set.ncard_coe_finset, hA4_coe]
  have hA4_U : ∀ L ∈ A4, ∃ p₁ ∈ U, ∃ p₂ ∈ U, p₁ ≠ p₂ ∧ L = line[ℝ, p₁, p₂] := by
    intro L hL
    obtain ⟨⟨p₁, hp₁, p₂, hp₂, hne, hLeq⟩, -⟩ := (Finset.mem_filter.mp hL).2
    exact ⟨p₁, Finset.mem_coe.mp hp₁, p₂, Finset.mem_coe.mp hp₂, hne, hLeq.symm⟩
  let Av := A4.filter (fun L => ∀ x ∈ L, ∀ y ∈ L, x 0 = y 0)
  let Ah := A4.filter (fun L => ∀ x ∈ L, ∀ y ∈ L, x 1 = y 1)
  let Apos := A4.filter (fun L => ∀ x ∈ L, ∀ y ∈ L, x ≠ y → 0 < (x 0 - y 0) * (x 1 - y 1))
  let Aneg := A4.filter (fun L => ∀ x ∈ L, ∀ y ∈ L, x ≠ y → 0 < -1 * (x 0 - y 0) * (x 1 - y 1))
  have hAv : Av.card ≤ U.card := axis_lines_card_le 0 hA4_U
  have hAh : Ah.card ≤ U.card := axis_lines_card_le 1 hA4_U
  have hcov : A4 ⊆ Av ∪ Ah ∪ Apos ∪ Aneg := by
    intro L hL
    obtain ⟨p₁, -, p₂, -, -, hLeq⟩ := hA4_U L hL
    simp only [Finset.mem_union, Av, Ah, Apos, Aneg, Finset.mem_filter]
    rcases slope_trichotomy hLeq with hv | hh | hp | hn
    · left; left; left; exact ⟨hL, hv⟩
    · left; left; right; exact ⟨hL, hh⟩
    · left; right; exact ⟨hL, hp⟩
    · right; exact ⟨hL, hn⟩
  have hcard_cov : A4.card ≤ Av.card + Ah.card + Apos.card + Aneg.card := by
    calc A4.card ≤ (Av ∪ Ah ∪ Apos ∪ Aneg).card := Finset.card_le_card hcov
      _ ≤ (Av ∪ Ah ∪ Apos).card + Aneg.card := Finset.card_union_le _ _
      _ ≤ (Av ∪ Ah).card + Apos.card + Aneg.card := by
          have := Finset.card_union_le (Av ∪ Ah) Apos; omega
      _ ≤ Av.card + Ah.card + Apos.card + Aneg.card := by
          have := Finset.card_union_le Av Ah; omega
  have h2U : 4 * s * (2 * U.card) ≤ U.card ^ 2 := by
    nlinarith
  have hsum : 2 * U.card ^ 2 ≤ 4 * s * Apos.card + 4 * s * Aneg.card := by
    have h1 : 3 * U.card ^ 2 ≤ 4 * s * A4.card := hA4_card ▸ h3U
    have h2 : 4 * s * A4.card ≤ 4 * s * (2 * U.card + Apos.card + Aneg.card) :=
      Nat.mul_le_mul_left _ (by omega)
    nlinarith
  by_cases hpos : U.card ^ 2 ≤ 4 * s * Apos.card
  · exact ⟨Apos, fun L hL => (Finset.mem_filter.mp (Finset.mem_filter.mp hL).1).2,
      Or.inl fun L hL => (Finset.mem_filter.mp hL).2, hpos⟩
  · have hneg : U.card ^ 2 ≤ 4 * s * Aneg.card := by omega
    exact ⟨Aneg, fun L hL => (Finset.mem_filter.mp (Finset.mem_filter.mp hL).1).2,
      Or.inr fun L hL => (Finset.mem_filter.mp hL).2, hneg⟩

def H1 : Prop :=
  ∀ s C : ℕ, 15 ≤ s → 1 ≤ C → ∃ N : ℕ, ∀ T B : Finset ℝ², N ≤ T.card →
    NonCollinearFor 5 (T : Set ℝ²) → B ⊆ T → 1 ≤ B.card → B.card ^ 2 ≤ C * T.card →
    let U := T \ B
    8 * s ≤ U.card → T.card ≤ 2 * U.card →
    (∀ a ∈ B, ∀ b ∈ B, a ≠ b → (U.filter (fun p => p ∈ line[ℝ, a, b])).card ≤ 2) →
    (∀ p ∈ U, ∃ a ∈ B, ∃ b ∈ B, ∃ c ∈ B, ∃ d ∈ B,
      a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      line[ℝ, a, b] ≠ line[ℝ, c, d] ∧ p ∈ line[ℝ, a, b] ∧ p ∈ line[ℝ, c, d]) →
    B.card ≤ U.card → B.card ^ 2 ≤ 2 * C * U.card → U.card ≤ 2 * B.card ^ 2 →
    NonCollinearFor 5 (U : Set ℝ²) →
    (∃ L₀ ∈ linesWithPointsFor 4 (T : Set ℝ²), ¬ ∃ a ∈ B, ∃ b ∈ B, a ≠ b ∧ line[ℝ, a, b] = L₀) →
    ∀ A : Finset (AffineSubspace ℝ ℝ²),
      (∀ L ∈ A, L ∈ linesWithPointsFor 4 (U : Set ℝ²) ∧ L ∈ linesWithPointsFor 4 (T : Set ℝ²) ∧
        (∀ b ∈ B, b ∉ L) ∧ ∀ x ∈ L, ∀ y ∈ L, x ≠ y → 0 < (x 0 - y 0) * (x 1 - y 1)) →
      U.card ^ 2 ≤ 4 * s * A.card → False

def H2 : Prop :=
  ∀ s C : ℕ, 15 ≤ s → 1 ≤ C → ∃ N : ℕ, ∀ T B : Finset ℝ², N ≤ T.card →
    NonCollinearFor 5 (T : Set ℝ²) → B ⊆ T → 1 ≤ B.card → B.card ^ 2 ≤ C * T.card →
    let U := T \ B
    8 * s ≤ U.card → T.card ≤ 2 * U.card →
    (∀ a ∈ B, ∀ b ∈ B, a ≠ b → (U.filter (fun p => p ∈ line[ℝ, a, b])).card ≤ 2) →
    (∀ p ∈ U, ∃ a ∈ B, ∃ b ∈ B, ∃ c ∈ B, ∃ d ∈ B,
      a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      line[ℝ, a, b] ≠ line[ℝ, c, d] ∧ p ∈ line[ℝ, a, b] ∧ p ∈ line[ℝ, c, d]) →
    B.card ≤ U.card → B.card ^ 2 ≤ 2 * C * U.card → U.card ≤ 2 * B.card ^ 2 →
    NonCollinearFor 5 (U : Set ℝ²) →
    (∃ L₀ ∈ linesWithPointsFor 4 (T : Set ℝ²), ¬ ∃ a ∈ B, ∃ b ∈ B, a ≠ b ∧ line[ℝ, a, b] = L₀) →
    ∀ A : Finset (AffineSubspace ℝ ℝ²),
      (∀ L ∈ A, L ∈ linesWithPointsFor 4 (U : Set ℝ²) ∧ L ∈ linesWithPointsFor 4 (T : Set ℝ²) ∧
        (∀ b ∈ B, b ∉ L) ∧ ∀ x ∈ L, ∀ y ∈ L, x ≠ y → 0 < -1 * (x 0 - y 0) * (x 1 - y 1)) →
      U.card ^ 2 ≤ 4 * s * A.card → False

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R2_H2_R2_H3_R1.H2 := by
  intro h1 h2 s C hs
  by_cases h15 : 15 ≤ s
  · by_cases hC1 : 1 ≤ C
    · obtain ⟨N₁, hN₁⟩ := h1 s C h15 hC1
      obtain ⟨N₂, hN₂⟩ := h2 s C h15 hC1
      refine ⟨max (max N₁ N₂) (max 5 (16 * s)), ?_⟩
      intro T B hT h5 hmel hBT hB2 hcov hG hT4 U hT2U _ hsec hUcov hBU hB2U h3U4U hUB2 h5U
      have h5T : 5 ≤ T.card := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hT
      have h16s : 16 * s ≤ T.card := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hT
      have h8s : 8 * s ≤ U.card := by omega
      have ⟨_, hB1, _⟩ := C_pos_and_B_pos h5T hB2 hT2U hUB2
      have hL0 := non_B_spanned_four_line h5T hcov hG
      obtain ⟨A, hAU, hslope, hAcard⟩ := slope_split_pos_neg h8s h3U4U
      have hNT1 : N₁ ≤ T.card := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hT
      have hNT2 : N₂ ≤ T.card := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hT
      rcases hslope with hpos | hneg
      · exact hN₁ T B hNT1 h5 hBT hB1 hB2 h8s hT2U hsec hUcov hBU hB2U hUB2 h5U hL0 A
          (fun L hL =>
            let ⟨hLT, hdisj⟩ := u_four_line_in_T_disjoint_B h5 hBT (hAU L hL)
            ⟨hAU L hL, hLT, hdisj, hpos L hL⟩) hAcard
      · exact hN₂ T B hNT2 h5 hBT hB1 hB2 h8s hT2U hsec hUcov hBU hB2U hUB2 h5U hL0 A
          (fun L hL =>
            let ⟨hLT, hdisj⟩ := u_four_line_in_T_disjoint_B h5 hBT (hAU L hL)
            ⟨hAU L hL, hLT, hdisj, hneg L hL⟩) hAcard
    · refine ⟨5, ?_⟩
      intro T B hT _ _ _ hB2 _ _ _ U hT2U _ _ _ _ _ _ hUB2 _
      have ⟨hC1', _, _⟩ := C_pos_and_B_pos hT hB2 hT2U hUB2
      exact hC1 hC1'
  · refine ⟨5, ?_⟩
    intro T B hT _ hmel _ _ _ _ hT4 _ _ _ _ _ _ _ _ _ _
    exact h15 (s_ge_15 hs hT (hmel hT) hT4)

end OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R2_H2_R2_H3_R1_H2_R2
