import OMAReductions.R_Erdos101_erdos_101_R1_H1_R1_H1_R3_H2_R2_H3_R1

-- Reduction Erdos101.erdos_101.R1.H1.R1.H1.R3.H2.R2.H3.R1.H2.R1 of step Erdos101.erdos_101.R1.H1.R1.H1.R3.H2.R2.H3.R1.H2
-- Credit: @scott-cmd11

namespace OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R3_H2_R2_H3_R1_H2_R1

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

private lemma card_lines_le_mul {X Y : Finset ℝ²} {A : Finset (AffineSubspace ℝ ℝ²)}
    (hdisj : Disjoint X Y)
    (hspan : ∀ L ∈ A, ∃ p₁ p₂ : ℝ², p₁ ≠ p₂ ∧ L = line[ℝ, p₁, p₂])
    (hX : ∀ L ∈ A, (X.filter (fun p => p ∈ L)).Nonempty)
    (hY : ∀ L ∈ A, (Y.filter (fun p => p ∈ L)).Nonempty) :
    A.card ≤ X.card * Y.card := by
  let f : AffineSubspace ℝ ℝ² → ℝ² × ℝ² := fun L =>
    if h : L ∈ A then ((hX L h).choose, (hY L h).choose) else (0, 0)
  have hf_mem : ∀ L ∈ A, f L ∈ X ×ˢ Y := by
    intro L hL
    dsimp [f]; rw [dif_pos hL]
    exact Finset.mem_product.mpr
      ⟨(Finset.mem_filter.mp (hX L hL).choose_spec).1,
       (Finset.mem_filter.mp (hY L hL).choose_spec).1⟩
  have hf_inj : Set.InjOn f A := by
    intro L₁ hL₁ L₂ hL₂ hfeq
    rw [Finset.mem_coe] at hL₁ hL₂
    dsimp [f] at hfeq
    rw [dif_pos hL₁, dif_pos hL₂] at hfeq
    obtain ⟨hx_eq, hy_eq⟩ := Prod.mk.inj hfeq
    set x₁ := (hX L₁ hL₁).choose
    set y₁ := (hY L₁ hL₁).choose
    have hx₁X : x₁ ∈ X := (Finset.mem_filter.mp (hX L₁ hL₁).choose_spec).1
    have hx₁L : x₁ ∈ L₁ := (Finset.mem_filter.mp (hX L₁ hL₁).choose_spec).2
    have hy₁Y : y₁ ∈ Y := (Finset.mem_filter.mp (hY L₁ hL₁).choose_spec).1
    have hy₁L : y₁ ∈ L₁ := (Finset.mem_filter.mp (hY L₁ hL₁).choose_spec).2
    have hx₁L₂ : x₁ ∈ L₂ := hx_eq ▸ (Finset.mem_filter.mp (hX L₂ hL₂).choose_spec).2
    have hy₁L₂ : y₁ ∈ L₂ := hy_eq ▸ (Finset.mem_filter.mp (hY L₂ hL₂).choose_spec).2
    have hxy : x₁ ≠ y₁ := fun h => Finset.disjoint_left.mp hdisj hx₁X (h ▸ hy₁Y)
    obtain ⟨p₁, p₂, -, hL₁eq⟩ := hspan L₁ hL₁
    obtain ⟨q₁, q₂, -, hL₂eq⟩ := hspan L₂ hL₂
    have h1 := line_eq_of_mem_pair hxy (hL₁eq ▸ hx₁L) (hL₁eq ▸ hy₁L)
    have h2 := line_eq_of_mem_pair hxy (hL₂eq ▸ hx₁L₂) (hL₂eq ▸ hy₁L₂)
    exact hL₁eq.trans (h1.symm.trans (h2.trans hL₂eq.symm))
  calc A.card ≤ (X ×ˢ Y).card := Finset.card_le_card_of_injOn f hf_mem hf_inj
    _ = X.card * Y.card := Finset.card_product X Y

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

private lemma axis_lines_card_le {W : Finset ℝ²} {A : Finset (AffineSubspace ℝ ℝ²)} (j : Fin 2)
    (hA : ∀ L ∈ A, ∃ p₁ ∈ W, ∃ p₂ ∈ W, p₁ ≠ p₂ ∧ L = line[ℝ, p₁, p₂]) :
    (A.filter (fun L => ∀ x ∈ L, ∀ y ∈ L, x j = y j)).card ≤ W.card := by
  let S := A.filter (fun L => ∀ x ∈ L, ∀ y ∈ L, x j = y j)
  let f : AffineSubspace ℝ ℝ² → ℝ := fun L =>
    if h : L ∈ A then (hA L h).choose j else 0
  have hf_mem : ∀ L ∈ S, f L ∈ W.image (fun p => p j) := by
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
  calc S.card ≤ (W.image (fun p => p j)).card := Finset.card_le_card_of_injOn f hf_mem hf_inj
    _ ≤ W.card := Finset.card_image_le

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

private def LineWitness (W B : Finset ℝ²) (L : AffineSubspace ℝ ℝ²) : Prop :=
  (∀ q ∈ B, q ∉ L) ∧
  ∃ p₁ ∈ W \ B, ∃ p₂ ∈ W \ B, ∃ p₃ ∈ W \ B,
    p₁ ≠ p₂ ∧ p₁ ≠ p₃ ∧ p₂ ≠ p₃ ∧ L = line[ℝ, p₁, p₂] ∧ p₃ ∈ L ∧
    ∃ a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ a₃ b₃ c₃ d₃ : ℝ²,
      ({a₁, b₁, c₁, d₁, a₂, b₂, c₂, d₂, a₃, b₃, c₃, d₃} : Finset ℝ²) ⊆ B ∧
      ({a₁, b₁, c₁, d₁, a₂, b₂, c₂, d₂, a₃, b₃, c₃, d₃} : Finset ℝ²).card = 12 ∧
      line[ℝ, a₁, b₁] ≠ line[ℝ, c₁, d₁] ∧ p₁ ∈ line[ℝ, a₁, b₁] ∧ p₁ ∈ line[ℝ, c₁, d₁] ∧
      line[ℝ, a₂, b₂] ≠ line[ℝ, c₂, d₂] ∧ p₂ ∈ line[ℝ, a₂, b₂] ∧ p₂ ∈ line[ℝ, c₂, d₂] ∧
      line[ℝ, a₃, b₃] ≠ line[ℝ, c₃, d₃] ∧ p₃ ∈ line[ℝ, a₃, b₃] ∧ p₃ ∈ line[ℝ, c₃, d₃]

private def DirStep (σ : ℝ) : Prop :=
  ∀ C : ℕ, 1 ≤ C → ∀ ρ : ℝ, 0 < ρ → ρ < 1 / 9 → ∃ d : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
    ∀ W B U1 U2 U3 : Finset ℝ², N ≤ W.card → NonCollinearFor 5 (W : Set ℝ²) →
    B ⊆ W → 12 ≤ B.card → (B.card : ℝ) ^ 2 ≤ (C : ℝ) * W.card →
    U1 ⊆ W \ B → U2 ⊆ W \ B → U3 ⊆ W \ B →
    Disjoint U1 U2 → Disjoint U1 U3 → Disjoint U2 U3 →
    ρ * (W.card : ℝ) ≤ U2.card → ρ * (W.card : ℝ) ≤ U3.card →
    W.card < 3 * U1.card →
    ∀ A2 Adir : Finset (AffineSubspace ℝ ℝ²), Adir ⊆ A2 →
    ρ * (W.card : ℝ) ^ 2 ≤ (A2.card : ℝ) →
    (3 * ρ / 8) * (W.card : ℝ) ^ 2 ≤ (Adir.card : ℝ) →
    (∀ L ∈ Adir, HasSlopeSign σ L) →
    A2.card ≤ U1.card * U2.card → A2.card ≤ U1.card * U3.card → A2.card ≤ U2.card * U3.card →
    (∀ L ∈ A2, (U1.filter (fun p => p ∈ L)).Nonempty ∧
      (U2.filter (fun p => p ∈ L)).Nonempty ∧ (U3.filter (fun p => p ∈ L)).Nonempty) →
    (∀ p ∈ U1 ∪ U2 ∪ U3, ρ * (W.card : ℝ) ≤ ((A2.filter (fun L => p ∈ L)).card : ℝ)) →
    (∀ L ∈ A2, LineWitness W B L) →
    ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ d ∧
      c * (W.card : ℝ) ≤ (W.filter (fun p => eval (fun i => p i) F = 0)).card

/-- Positive-slope oblique subfamily `Adir ⊆ A2` at density `3 * ρ / 8`, with pairwise cross-product upper bounds on `A2.card`. -/
def H1 : Prop := DirStep 1

/-- Negative-slope oblique subfamily `Adir ⊆ A2` at density `3 * ρ / 8`, with pairwise cross-product upper bounds on `A2.card`. -/
def H2 : Prop := DirStep (-1)

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R3_H2_R2_H3_R1.H2 := by
  intro h1 h2 C hC ρ hρ hρ9
  obtain ⟨d₁, c₁, hc₁, N₁, hN₁⟩ := h1 C hC ρ hρ hρ9
  obtain ⟨d₂, c₂, hc₂, N₂, hN₂⟩ := h2 C hC ρ hρ hρ9
  refine ⟨max d₁ d₂, min c₁ c₂, lt_min hc₁ hc₂, max (max N₁ N₂) (Nat.ceil (8 / ρ) + 1), ?_⟩
  intro W B U1 U2 U3 hW h5 hBW hB12 hB2 hU1 hU2 hU3 hd12 hd13 hd23 hU2c hU3c hU1c A2 hA2c hA2U hdeg hA2
  have hA2_W : ∀ L ∈ A2, ∃ p₁ ∈ W, ∃ p₂ ∈ W, p₁ ≠ p₂ ∧ L = line[ℝ, p₁, p₂] := by
    intro L hL
    obtain ⟨-, p₁, hp₁, p₂, hp₂, -, -, h12, -, -, hLeq, -⟩ := hA2 L hL
    exact ⟨p₁, (Finset.mem_sdiff.mp hp₁).1, p₂, (Finset.mem_sdiff.mp hp₂).1, h12, hLeq⟩
  have hspan : ∀ L ∈ A2, ∃ p₁ p₂ : ℝ², p₁ ≠ p₂ ∧ L = line[ℝ, p₁, p₂] := by
    intro L hL
    obtain ⟨p₁, -, p₂, -, h12, hLeq⟩ := hA2_W L hL
    exact ⟨p₁, p₂, h12, hLeq⟩
  have hA12 : A2.card ≤ U1.card * U2.card :=
    card_lines_le_mul hd12 hspan (fun L hL => (hA2U L hL).1) (fun L hL => (hA2U L hL).2.1)
  have hA13 : A2.card ≤ U1.card * U3.card :=
    card_lines_le_mul hd13 hspan (fun L hL => (hA2U L hL).1) (fun L hL => (hA2U L hL).2.2)
  have hA23 : A2.card ≤ U2.card * U3.card :=
    card_lines_le_mul hd23 hspan (fun L hL => (hA2U L hL).2.1) (fun L hL => (hA2U L hL).2.2)
  let Av := A2.filter (fun L => ∀ x ∈ L, ∀ y ∈ L, x 0 = y 0)
  let Ah := A2.filter (fun L => ∀ x ∈ L, ∀ y ∈ L, x 1 = y 1)
  let Apos := A2.filter (fun L => HasSlopeSign 1 L)
  let Aneg := A2.filter (fun L => HasSlopeSign (-1) L)
  have hAv : Av.card ≤ W.card := axis_lines_card_le 0 hA2_W
  have hAh : Ah.card ≤ W.card := axis_lines_card_le 1 hA2_W
  have hcov : A2 ⊆ Av ∪ Ah ∪ Apos ∪ Aneg := by
    intro L hL
    obtain ⟨p₁, -, p₂, -, -, hLeq⟩ := hA2_W L hL
    simp only [Finset.mem_union, Av, Ah, Apos, Aneg, Finset.mem_filter]
    rcases slope_trichotomy hLeq with hv | hh | hp | hn
    · left; left; left; exact ⟨hL, hv⟩
    · left; left; right; exact ⟨hL, hh⟩
    · left; right; exact ⟨hL, hp⟩
    · right; exact ⟨hL, hn⟩
  have hcard_cov : A2.card ≤ Av.card + Ah.card + Apos.card + Aneg.card := by
    calc A2.card ≤ (Av ∪ Ah ∪ Apos ∪ Aneg).card := Finset.card_le_card hcov
      _ ≤ (Av ∪ Ah ∪ Apos).card + Aneg.card := Finset.card_union_le _ _
      _ ≤ (Av ∪ Ah).card + Apos.card + Aneg.card := by
          have := Finset.card_union_le (Av ∪ Ah) Apos; omega
      _ ≤ Av.card + Ah.card + Apos.card + Aneg.card := by
          have := Finset.card_union_le Av Ah; omega
  have hW_big : 8 / ρ ≤ (W.card : ℝ) := by
    have h1' : Nat.ceil (8 / ρ) ≤ W.card := by
      have := le_trans (le_max_right (max N₁ N₂) (Nat.ceil (8 / ρ) + 1)) hW
      omega
    exact le_trans (Nat.le_ceil _) (Nat.cast_le.mpr h1')
  have hW_pos : (0 : ℝ) < (W.card : ℝ) := lt_of_lt_of_le (div_pos (by norm_num) hρ) hW_big
  have h2W : (2 : ℝ) * (W.card : ℝ) ≤ (ρ / 4) * (W.card : ℝ) ^ 2 := by
    have h8 : (8 : ℝ) ≤ (W.card : ℝ) * ρ := (div_le_iff₀ hρ).mp hW_big
    nlinarith
  have hsum : (3 * ρ / 4) * (W.card : ℝ) ^ 2 ≤ (Apos.card : ℝ) + (Aneg.card : ℝ) := by
    have hcovR : (A2.card : ℝ) ≤ (Av.card : ℝ) + (Ah.card : ℝ) + (Apos.card : ℝ) + (Aneg.card : ℝ) := by
      exact_mod_cast hcard_cov
    have hAvR : (Av.card : ℝ) ≤ (W.card : ℝ) := Nat.cast_le.mpr hAv
    have hAhR : (Ah.card : ℝ) ≤ (W.card : ℝ) := Nat.cast_le.mpr hAh
    linarith
  have hN1W : N₁ ≤ W.card := le_trans (le_trans (le_max_left N₁ N₂) (le_max_left _ _)) hW
  have hN2W : N₂ ≤ W.card := le_trans (le_trans (le_max_right N₁ N₂) (le_max_left _ _)) hW
  by_cases hpos_big : (3 * ρ / 8) * (W.card : ℝ) ^ 2 ≤ (Apos.card : ℝ)
  · obtain ⟨F, hF0, hFdeg, hFcnt⟩ :=
      hN₁ W B U1 U2 U3 hN1W h5 hBW hB12 hB2 hU1 hU2 hU3 hd12 hd13 hd23 hU2c hU3c hU1c
        A2 Apos (Finset.filter_subset _ _) hA2c hpos_big
        (fun L hL => (Finset.mem_filter.mp hL).2) hA12 hA13 hA23 hA2U hdeg hA2
    refine ⟨F, hF0, le_trans hFdeg (le_max_left d₁ d₂), ?_⟩
    have hmin : min c₁ c₂ ≤ c₁ := min_le_left c₁ c₂
    have hW0 : (0 : ℝ) ≤ (W.card : ℝ) := Nat.cast_nonneg _
    nlinarith
  · have hneg_big : (3 * ρ / 8) * (W.card : ℝ) ^ 2 ≤ (Aneg.card : ℝ) := by linarith
    obtain ⟨F, hF0, hFdeg, hFcnt⟩ :=
      hN₂ W B U1 U2 U3 hN2W h5 hBW hB12 hB2 hU1 hU2 hU3 hd12 hd13 hd23 hU2c hU3c hU1c
        A2 Aneg (Finset.filter_subset _ _) hA2c hneg_big
        (fun L hL => (Finset.mem_filter.mp hL).2) hA12 hA13 hA23 hA2U hdeg hA2
    refine ⟨F, hF0, le_trans hFdeg (le_max_right d₁ d₂), ?_⟩
    have hmin : min c₁ c₂ ≤ c₂ := min_le_right c₁ c₂
    have hW0 : (0 : ℝ) ≤ (W.card : ℝ) := Nat.cast_nonneg _
    nlinarith

end OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R3_H2_R2_H3_R1_H2_R1
