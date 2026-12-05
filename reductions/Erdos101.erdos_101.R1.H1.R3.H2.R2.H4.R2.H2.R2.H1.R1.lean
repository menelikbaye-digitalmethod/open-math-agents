import OMAReductions.R_Erdos101_erdos_101_R1_H1_R3_H2_R2_H4_R2_H2_R2

-- Reduction Erdos101.erdos_101.R1.H1.R3.H2.R2.H4.R2.H2.R2.H1.R1 of step Erdos101.erdos_101.R1.H1.R3.H2.R2.H4.R2.H2.R2.H1
-- Credit: @scott-cmd11

namespace OMA.R_Erdos101_erdos_101_R1_H1_R3_H2_R2_H4_R2_H2_R2_H1_R1

open EuclideanGeometry MvPolynomial
open scoped Classical

private def HasSlopeSign (σ : ℝ) (L : AffineSubspace ℝ ℝ²) : Prop :=
  ∀ x ∈ L, ∀ y ∈ L, x ≠ y → 0 < σ * (x 0 - y 0) * (x 1 - y 1)

private lemma line_eq_of_mem_pair {p₁ p₂ x y : ℝ²} (hxy : x ≠ y)
    (hx : x ∈ line[ℝ, p₁, p₂]) (hy : y ∈ line[ℝ, p₁, p₂]) :
    line[ℝ, x, y] = line[ℝ, p₁, p₂] := by
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq] at hx hy
  rcases hx with ⟨tx, rfl⟩
  rcases hy with ⟨ty, rfl⟩
  have htxy : tx ≠ ty := fun h => hxy (by rw [h])
  have hsub : ty - tx ≠ 0 := sub_ne_zero.mpr (Ne.symm htxy)
  apply le_antisymm
  · rw [affineSpan_le]
    intro z hz
    rcases Set.mem_insert_iff.mp hz with rfl | hz
    · exact mem_affineSpan_pair_iff_exists_lineMap_eq.mpr ⟨tx, rfl⟩
    · rw [Set.mem_singleton_iff.mp hz]
      exact mem_affineSpan_pair_iff_exists_lineMap_eq.mpr ⟨ty, rfl⟩
  · rw [affineSpan_le]
    intro z hz
    rcases Set.mem_insert_iff.mp hz with rfl | hz
    · rw [SetLike.mem_coe, mem_affineSpan_pair_iff_exists_lineMap_eq]
      refine ⟨-tx / (ty - tx), ?_⟩
      ext i; simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      field_simp [hsub]; ring
    · rw [Set.mem_singleton_iff.mp hz, SetLike.mem_coe, mem_affineSpan_pair_iff_exists_lineMap_eq]
      refine ⟨(1 - tx) / (ty - tx), ?_⟩
      ext i; simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      field_simp [hsub]; ring

private lemma twelve_mul_card_le_offDiag {S : Finset ℝ²} {A : Finset (AffineSubspace ℝ ℝ²)}
    (hA : ∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    12 * A.card ≤ S.card * (S.card - 1) := by
  let pairs : AffineSubspace ℝ ℝ² → Finset (ℝ² × ℝ²) :=
    fun L => (S.filter (fun p => p ∈ L)).offDiag
  have h12 : ∀ L ∈ A, (pairs L).card = 12 := by
    intro L hL
    have hcard4 : (S.filter (fun p => p ∈ L)).card = 4 := by
      have heset : ((S.filter (fun p => p ∈ L) : Finset ℝ²) : Set ℝ²) = (L : Set ℝ²) ∩ S := by
        ext p; simp [and_comm]
      rw [← Set.ncard_coe_finset, heset]
      exact (hA L hL).2
    dsimp [pairs]
    rw [Finset.offDiag_card, hcard4]
  have hdisj : (A : Set (AffineSubspace ℝ ℝ²)).PairwiseDisjoint pairs := by
    intro L₁ hL₁ L₂ hL₂ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro pq h1 h2
    obtain ⟨hp1, hq1, hpqne⟩ := Finset.mem_offDiag.mp h1
    obtain ⟨hp2, hq2, _⟩ := Finset.mem_offDiag.mp h2
    obtain ⟨⟨a₁, _, b₁, _, _, rfl⟩, _⟩ := hA L₁ hL₁
    obtain ⟨⟨a₂, _, b₂, _, _, rfl⟩, _⟩ := hA L₂ hL₂
    have hl1 := line_eq_of_mem_pair hpqne (Finset.mem_filter.mp hp1).2 (Finset.mem_filter.mp hq1).2
    have hl2 := line_eq_of_mem_pair hpqne (Finset.mem_filter.mp hp2).2 (Finset.mem_filter.mp hq2).2
    exact hne (hl1.symm.trans hl2)
  have hsub : A.biUnion pairs ⊆ S.offDiag := by
    refine Finset.biUnion_subset.mpr (fun L _ pq hpq => ?_)
    obtain ⟨hp, hq, hne⟩ := Finset.mem_offDiag.mp hpq
    exact Finset.mem_offDiag.mpr ⟨(Finset.mem_filter.mp hp).1, (Finset.mem_filter.mp hq).1, hne⟩
  have hoff : S.offDiag.card = S.card * (S.card - 1) := by
    rw [Finset.offDiag_card, Nat.mul_sub_left_distrib, mul_one]
  calc 12 * A.card = ∑ _L ∈ A, 12 := by simp [mul_comm]
    _ = ∑ L ∈ A, (pairs L).card := Finset.sum_congr rfl (fun L hL => (h12 L hL).symm)
    _ = (A.biUnion pairs).card := (Finset.card_biUnion hdisj).symm
    _ ≤ S.offDiag.card := Finset.card_le_card hsub
    _ = S.card * (S.card - 1) := hoff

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

private lemma axis_lines_card_le {S : Finset ℝ²} {A : Finset (AffineSubspace ℝ ℝ²)} (j : Fin 2)
    (hA : ∀ L ∈ A, ∃ p₁ ∈ S, ∃ p₂ ∈ S, p₁ ≠ p₂ ∧ L = line[ℝ, p₁, p₂]) :
    (A.filter (fun L => ∀ x ∈ L, ∀ y ∈ L, x j = y j)).card ≤ S.card := by
  let F := A.filter (fun L => ∀ x ∈ L, ∀ y ∈ L, x j = y j)
  let f : AffineSubspace ℝ ℝ² → ℝ := fun L =>
    if h : L ∈ A then (hA L h).choose j else 0
  have hf_mem : ∀ L ∈ F, f L ∈ S.image (fun p => p j) := by
    intro L hL
    have hLA : L ∈ A := (Finset.mem_filter.mp hL).1
    dsimp [f]; rw [dif_pos hLA]
    exact Finset.mem_image_of_mem _ (hA L hLA).choose_spec.1
  have hf_inj : Set.InjOn f F := by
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
  calc F.card ≤ (S.image (fun p => p j)).card := Finset.card_le_card_of_injOn f hf_mem hf_inj
    _ ≤ S.card := Finset.card_image_le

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
  ∀ η : ℝ, 0 < η → η < 1 / 3 → ∃ d : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
    ∀ S W : Finset ℝ², N ≤ S.card → W ⊆ S → NonCollinearFor 5 (S : Set ℝ²) →
    η * S.card ≤ W.card →
    ∀ q1 q2 q3 : ℝ², q1 ∈ S → q2 ∈ S → q3 ∈ S → ¬ Collinear ℝ ({q1, q2, q3} : Set ℝ²) →
    (∀ p ∈ W, p ∉ line[ℝ, q1, q2] ∧ p ∉ line[ℝ, q2, q3] ∧ p ∉ line[ℝ, q3, q1] ∧
      line[ℝ, q1, p] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      line[ℝ, q2, p] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      line[ℝ, q3, p] ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
    (∀ p ∈ W, ∃ A : Finset (AffineSubspace ℝ ℝ²), η * S.card ≤ A.card ∧
      ∀ L ∈ A, p ∈ L ∧ L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
    let P1 := W.image (fun p => line[ℝ, q1, p])
    let P2 := W.image (fun p => line[ℝ, q2, p])
    let P3 := W.image (fun p => line[ℝ, q3, p])
    Disjoint P1 P2 → Disjoint P2 P3 → Disjoint P3 P1 →
    η * S.card ≤ P1.card → η * S.card ≤ P2.card → η * S.card ≤ P3.card →
    3 * P1.card ≤ S.card - 1 → 3 * P2.card ≤ S.card - 1 → 3 * P3.card ≤ S.card - 1 →
    W.card ≤ P1.card * P2.card → W.card ≤ P2.card * P3.card → W.card ≤ P3.card * P1.card →
    2 * P1.card < W.card → W.card ≤ 3 * P1.card →
    (∃ L ∈ P1, 3 ≤ (W.filter (fun p => p ∈ L)).card) → W.card ≤ 2 * P2.card → P1.card < P2.card →
    ∀ A0 Adir : Finset (AffineSubspace ℝ ℝ²), Adir ⊆ A0 →
      (∀ L ∈ A0, q1 ∉ L ∧ q2 ∉ L ∧ q3 ∉ L ∧ L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
      12 * A0.card ≤ S.card * (S.card - 1) →
      (η ^ 2 / 8) * (S.card : ℝ) ^ 2 ≤ (A0.card : ℝ) →
      (3 * η ^ 2 / 64) * (S.card : ℝ) ^ 2 ≤ (Adir.card : ℝ) →
      (∀ L ∈ Adir, HasSlopeSign σ L) →
    ∀ t : ℝ, (∀ p ∈ S, ∀ q ∈ S, p 0 + t * p 1 = q 0 + t * q 1 → p = q) →
    ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ d ∧
      c * S.card ≤ (W.filter (fun p => eval (fun i => p i) F = 0)).card

/-- Positive-slope oblique subfamily `Adir ⊆ A0` at density `3 * η ^ 2 / 64`, with `12 * A0.card ≤ S.card * (S.card - 1)` and `P1.card < P2.card`. -/
def H1 : Prop := DirStep 1

/-- Negative-slope oblique subfamily `Adir ⊆ A0` at density `3 * η ^ 2 / 64`, with `12 * A0.card ≤ S.card * (S.card - 1)` and `P1.card < P2.card`. -/
def H2 : Prop := DirStep (-1)

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R1_H1_R3_H2_R2_H4_R2_H2_R2.H1 := by
  intro h1 h2 η hη hη3
  obtain ⟨d₁, c₁, hc₁, N₁, hN₁⟩ := h1 η hη hη3
  obtain ⟨d₂, c₂, hc₂, N₂, hN₂⟩ := h2 η hη hη3
  refine ⟨max d₁ d₂, min c₁ c₂, lt_min hc₁ hc₂,
    max (max N₁ N₂) (max (Nat.ceil (6 / η) + 1) (Nat.ceil (64 / η ^ 2) + 1)), ?_⟩
  intro S W hS hWS h5 hW q1 q2 q3 hq1 hq2 hq3 hnc hWlines hWdeg P1 P2 P3
    hd12 hd23 hd31 hP1c hP2c hP3c h3P1 h3P2 h3P3 hW12 hW23 hW31 h2P1 h3P1W hL3 h2P2
    A0 hA0 hA0low t ht
  have h12A0 : 12 * A0.card ≤ S.card * (S.card - 1) :=
    twelve_mul_card_le_offDiag (fun L hL => (hA0 L hL).2.2.2)
  have hP1lt2 : P1.card < P2.card := by omega
  have hS_ge6 : 6 / η ≤ (S.card : ℝ) := by
    have h1' : Nat.ceil (6 / η) ≤ S.card := by
      have := le_trans (le_trans (le_max_left _ _) (le_max_right (max N₁ N₂) _)) hS
      omega
    exact le_trans (Nat.le_ceil _) (Nat.cast_le.mpr h1')
  have hS_ge64 : 64 / η ^ 2 ≤ (S.card : ℝ) := by
    have h1' : Nat.ceil (64 / η ^ 2) ≤ S.card := by
      have := le_trans (le_trans (le_max_right _ _) (le_max_right (max N₁ N₂) _)) hS
      omega
    exact le_trans (Nat.le_ceil _) (Nat.cast_le.mpr h1')
  have hη2 : 0 < η ^ 2 := by positivity
  have hS_pos : (0 : ℝ) < (S.card : ℝ) := lt_of_lt_of_le (div_pos (by norm_num) hη) hS_ge6
  have h6 : (6 : ℝ) ≤ (S.card : ℝ) * η := (div_le_iff₀ hη).mp hS_ge6
  have hA0_quad : (η ^ 2 / 8) * (S.card : ℝ) ^ 2 ≤ (A0.card : ℝ) := by
    have hsub : (η / 2) * (S.card : ℝ) ≤ η * (S.card : ℝ) - 3 := by linarith
    have hW0 : (0 : ℝ) ≤ (W.card : ℝ) := Nat.cast_nonneg _
    have hprod : (η / 2) * (S.card : ℝ) * (η * (S.card : ℝ)) ≤ (η * (S.card : ℝ) - 3) * (W.card : ℝ) := by
      have h1' : (η / 2) * (S.card : ℝ) * (η * (S.card : ℝ)) ≤ (η / 2) * (S.card : ℝ) * (W.card : ℝ) :=
        mul_le_mul_of_nonneg_left hW (by positivity)
      have h2' : (η / 2) * (S.card : ℝ) * (W.card : ℝ) ≤ (η * (S.card : ℝ) - 3) * (W.card : ℝ) :=
        mul_le_mul_of_nonneg_right hsub hW0
      linarith
    nlinarith
  have hA0_pts : ∀ L ∈ A0, ∃ p₁ ∈ S, ∃ p₂ ∈ S, p₁ ≠ p₂ ∧ L = line[ℝ, p₁, p₂] := by
    intro L hL
    obtain ⟨⟨p₁, hp₁, p₂, hp₂, hne, hLeq⟩, _⟩ := (hA0 L hL).2.2.2
    exact ⟨p₁, hp₁, p₂, hp₂, hne, hLeq.symm⟩
  let Av := A0.filter (fun L => ∀ x ∈ L, ∀ y ∈ L, x 0 = y 0)
  let Ah := A0.filter (fun L => ∀ x ∈ L, ∀ y ∈ L, x 1 = y 1)
  let Apos := A0.filter (fun L => HasSlopeSign 1 L)
  let Aneg := A0.filter (fun L => HasSlopeSign (-1) L)
  have hAv : Av.card ≤ S.card := axis_lines_card_le 0 hA0_pts
  have hAh : Ah.card ≤ S.card := axis_lines_card_le 1 hA0_pts
  have hcov : A0 ⊆ Av ∪ Ah ∪ Apos ∪ Aneg := by
    intro L hL
    obtain ⟨p₁, -, p₂, -, -, hLeq⟩ := hA0_pts L hL
    simp only [Finset.mem_union, Av, Ah, Apos, Aneg, Finset.mem_filter]
    rcases slope_trichotomy hLeq with hv | hh | hp | hn
    · left; left; left; exact ⟨hL, hv⟩
    · left; left; right; exact ⟨hL, hh⟩
    · left; right; exact ⟨hL, hp⟩
    · right; exact ⟨hL, hn⟩
  have hcard_cov : A0.card ≤ Av.card + Ah.card + Apos.card + Aneg.card := by
    calc A0.card ≤ (Av ∪ Ah ∪ Apos ∪ Aneg).card := Finset.card_le_card hcov
      _ ≤ (Av ∪ Ah ∪ Apos).card + Aneg.card := Finset.card_union_le _ _
      _ ≤ (Av ∪ Ah).card + Apos.card + Aneg.card := by
          have := Finset.card_union_le (Av ∪ Ah) Apos; omega
      _ ≤ Av.card + Ah.card + Apos.card + Aneg.card := by
          have := Finset.card_union_le Av Ah; omega
  have h2S : (2 : ℝ) * (S.card : ℝ) ≤ (η ^ 2 / 32) * (S.card : ℝ) ^ 2 := by
    have h64 : (64 : ℝ) ≤ (S.card : ℝ) * η ^ 2 := (div_le_iff₀ hη2).mp hS_ge64
    nlinarith
  have hsum : (3 * η ^ 2 / 32) * (S.card : ℝ) ^ 2 ≤ (Apos.card : ℝ) + (Aneg.card : ℝ) := by
    have hcovR : (A0.card : ℝ) ≤ (Av.card : ℝ) + (Ah.card : ℝ) + (Apos.card : ℝ) + (Aneg.card : ℝ) := by
      exact_mod_cast hcard_cov
    have hAvR : (Av.card : ℝ) ≤ (S.card : ℝ) := Nat.cast_le.mpr hAv
    have hAhR : (Ah.card : ℝ) ≤ (S.card : ℝ) := Nat.cast_le.mpr hAh
    linarith
  have hN1S : N₁ ≤ S.card := le_trans (le_trans (le_max_left N₁ N₂) (le_max_left _ _)) hS
  have hN2S : N₂ ≤ S.card := le_trans (le_trans (le_max_right N₁ N₂) (le_max_left _ _)) hS
  by_cases hpos_big : (3 * η ^ 2 / 64) * (S.card : ℝ) ^ 2 ≤ (Apos.card : ℝ)
  · obtain ⟨F, hF0, hFdeg, hFcnt⟩ :=
      hN₁ S W hN1S hWS h5 hW q1 q2 q3 hq1 hq2 hq3 hnc hWlines hWdeg
        hd12 hd23 hd31 hP1c hP2c hP3c h3P1 h3P2 h3P3 hW12 hW23 hW31 h2P1 h3P1W hL3 h2P2 hP1lt2
        A0 Apos (Finset.filter_subset _ _) hA0 h12A0 hA0_quad hpos_big
        (fun L hL => (Finset.mem_filter.mp hL).2) t ht
    refine ⟨F, hF0, le_trans hFdeg (le_max_left d₁ d₂), ?_⟩
    have hmin : min c₁ c₂ ≤ c₁ := min_le_left c₁ c₂
    have hS0 : (0 : ℝ) ≤ (S.card : ℝ) := Nat.cast_nonneg _
    nlinarith
  · have hneg_big : (3 * η ^ 2 / 64) * (S.card : ℝ) ^ 2 ≤ (Aneg.card : ℝ) := by linarith
    obtain ⟨F, hF0, hFdeg, hFcnt⟩ :=
      hN₂ S W hN2S hWS h5 hW q1 q2 q3 hq1 hq2 hq3 hnc hWlines hWdeg
        hd12 hd23 hd31 hP1c hP2c hP3c h3P1 h3P2 h3P3 hW12 hW23 hW31 h2P1 h3P1W hL3 h2P2 hP1lt2
        A0 Aneg (Finset.filter_subset _ _) hA0 h12A0 hA0_quad hneg_big
        (fun L hL => (Finset.mem_filter.mp hL).2) t ht
    refine ⟨F, hF0, le_trans hFdeg (le_max_right d₁ d₂), ?_⟩
    have hmin : min c₁ c₂ ≤ c₂ := min_le_right c₁ c₂
    have hS0 : (0 : ℝ) ≤ (S.card : ℝ) := Nat.cast_nonneg _
    nlinarith

end OMA.R_Erdos101_erdos_101_R1_H1_R3_H2_R2_H4_R2_H2_R2_H1_R1
