import OMAStatements.S_mo_306404

open OMA.S_mo_306404 Set Real MeasureTheory

namespace MO306404Proof

private def Lsolid : Set (Fin 3 → ℝ) :=
  { x | 0 ≤ x 0 ∧ x 0 ≤ 2 ∧ 0 ≤ x 1 ∧ x 1 ≤ 2 ∧ 0 ≤ x 2 ∧ x 2 ≤ 1 ∧ (x 0 ≤ 1 ∨ x 1 ≤ 1) }

private def B1 : Set (Fin 3 → ℝ) :=
  { x | 0 ≤ x 0 ∧ x 0 ≤ 1 ∧ 0 ≤ x 1 ∧ x 1 ≤ 2 ∧ 0 ≤ x 2 ∧ x 2 ≤ 1 }

private def B2 : Set (Fin 3 → ℝ) :=
  { x | 0 ≤ x 0 ∧ x 0 ≤ 2 ∧ 0 ≤ x 1 ∧ x 1 ≤ 1 ∧ 0 ≤ x 2 ∧ x 2 ≤ 1 }

private def Bsolid : Set (Fin 3 → ℝ) :=
  { x | 0 ≤ x 0 ∧ x 0 ≤ 2 ∧ 0 ≤ x 1 ∧ x 1 ≤ 2 ∧ 0 ≤ x 2 ∧ x 2 ≤ 1 }

private def Lopen : Set (Fin 3 → ℝ) :=
  { x | 0 < x 0 ∧ x 0 < 2 ∧ 0 < x 1 ∧ x 1 < 2 ∧ 0 < x 2 ∧ x 2 < 1 ∧ (x 0 < 1 ∨ x 1 < 1) }

private lemma Lsolid_eq_union : Lsolid = B1 ∪ B2 := by
  ext x
  simp only [Lsolid, B1, B2, mem_union, mem_ofPred_eq]
  constructor
  · rintro ⟨h00, h02, h10, h12, h20, h21, h01 | h11⟩
    · exact Or.inl ⟨h00, h01, h10, h12, h20, h21⟩
    · exact Or.inr ⟨h00, h02, h10, h11, h20, h21⟩
  · rintro (⟨h00, h01, h10, h12, h20, h21⟩ | ⟨h00, h02, h10, h11, h20, h21⟩)
    · exact ⟨h00, by linarith, h10, h12, h20, h21, Or.inl h01⟩
    · exact ⟨h00, h02, h10, by linarith, h20, h21, Or.inr h11⟩

private lemma Lsolid_subset_Bsolid : Lsolid ⊆ Bsolid := by
  intro x hx
  exact ⟨hx.1, hx.2.1, hx.2.2.1, hx.2.2.2.1, hx.2.2.2.2.1, hx.2.2.2.2.2.1⟩

private lemma isCompact_box (a b : Fin 3 → ℝ) :
    IsCompact { x : Fin 3 → ℝ | ∀ i, x i ∈ Icc (a i) (b i) } := by
  simpa [Set.pi, Set.mem_univ] using isCompact_univ_pi fun i => isCompact_Icc

private lemma isCompact_B1 : IsCompact B1 := by
  have h : B1 = { x : Fin 3 → ℝ | ∀ i, x i ∈ Icc (![0, 0, 0] i) (![1, 2, 1] i) } := by
    ext x
    simp only [B1, mem_ofPred_eq, mem_Icc]
    constructor
    · intro hx i
      fin_cases i <;> simp [hx]
    · intro hx
      have h0 := hx 0
      have h1 := hx 1
      have h2 := hx 2
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2
      exact ⟨h0.1, h0.2, h1.1, h1.2, h2.1, h2.2⟩
  rw [h]
  exact isCompact_box _ _

private lemma isCompact_B2 : IsCompact B2 := by
  have h : B2 = { x : Fin 3 → ℝ | ∀ i, x i ∈ Icc (![0, 0, 0] i) (![2, 1, 1] i) } := by
    ext x
    simp only [B2, mem_ofPred_eq, mem_Icc]
    constructor
    · intro hx i
      fin_cases i <;> simp [hx]
    · intro hx
      have h0 := hx 0
      have h1 := hx 1
      have h2 := hx 2
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2
      exact ⟨h0.1, h0.2, h1.1, h1.2, h2.1, h2.2⟩
  rw [h]
  exact isCompact_box _ _

private lemma isCompact_Lsolid : IsCompact Lsolid := by
  rw [Lsolid_eq_union]
  exact isCompact_B1.union isCompact_B2

private lemma convex_B1 : Convex ℝ B1 := by
  intro x hx y hy a b ha hb hab
  simp only [B1, mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hx hy ⊢
  refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

private lemma convex_B2 : Convex ℝ B2 := by
  intro x hx y hy a b ha hb hab
  simp only [B2, mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hx hy ⊢
  refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

private lemma isConnected_Lsolid : IsConnected Lsolid := by
  rw [Lsolid_eq_union]
  have h01 : (0 : Fin 3 → ℝ) ∈ B1 := by simp [B1]
  have h02 : (0 : Fin 3 → ℝ) ∈ B2 := by simp [B2]
  exact IsConnected.union ⟨0, h01, h02⟩ (convex_B1.isConnected ⟨0, h01⟩)
    (convex_B2.isConnected ⟨0, h02⟩)

private lemma isOpen_Lopen : IsOpen Lopen := by
  have h0 : IsOpen { x : Fin 3 → ℝ | x 0 ∈ Ioo 0 2 } := isOpen_Ioo.preimage (continuous_apply 0)
  have h1 : IsOpen { x : Fin 3 → ℝ | x 1 ∈ Ioo 0 2 } := isOpen_Ioo.preimage (continuous_apply 1)
  have h2 : IsOpen { x : Fin 3 → ℝ | x 2 ∈ Ioo 0 1 } := isOpen_Ioo.preimage (continuous_apply 2)
  have h3 : IsOpen ({ x : Fin 3 → ℝ | x 0 < 1 } ∪ { x : Fin 3 → ℝ | x 1 < 1 }) :=
    (isOpen_lt (continuous_apply 0) continuous_const).union
      (isOpen_lt (continuous_apply 1) continuous_const)
  have heq : Lopen =
      ({ x : Fin 3 → ℝ | x 0 ∈ Ioo 0 2 } ∩ { x : Fin 3 → ℝ | x 1 ∈ Ioo 0 2 } ∩
        { x : Fin 3 → ℝ | x 2 ∈ Ioo 0 1 }) ∩
      ({ x : Fin 3 → ℝ | x 0 < 1 } ∪ { x : Fin 3 → ℝ | x 1 < 1 }) := by
    ext x
    simp only [Lopen, mem_inter_iff, mem_union, mem_ofPred_eq, mem_Ioo]
    tauto
  rw [heq]
  exact ((h0.inter h1).inter h2).inter h3

private lemma interior_Lsolid_eq : interior Lsolid = Lopen := by
  apply Subset.antisymm
  · intro x hx
    rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hx
    obtain ⟨r, hr, hball⟩ := hx
    have hxL : x ∈ Lsolid := hball (Metric.mem_ball_self hr)
    have hpert : ∀ (v : Fin 3 → ℝ), (∀ i, |v i| ≤ 1) → x + (r / 2) • v ∈ Lsolid := by
      intro v hv
      apply hball
      rw [Metric.mem_ball, dist_eq_norm]
      simp only [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos (half_pos hr)]
      have hvn : ‖v‖ ≤ 1 := (pi_norm_le_iff_of_nonneg (by norm_num)).2 fun i => by
        simpa [Real.norm_eq_abs] using hv i
      calc (r / 2) * ‖v‖ ≤ (r / 2) * 1 := by gcongr
        _ < r := by linarith
    have hp0m := hpert ![-1, 0, 0] (by intro i; fin_cases i <;> norm_num)
    have hp0p := hpert ![1, 0, 0] (by intro i; fin_cases i <;> norm_num)
    have hp1m := hpert ![0, -1, 0] (by intro i; fin_cases i <;> norm_num)
    have hp1p := hpert ![0, 1, 0] (by intro i; fin_cases i <;> norm_num)
    have hp2m := hpert ![0, 0, -1] (by intro i; fin_cases i <;> norm_num)
    have hp2p := hpert ![0, 0, 1] (by intro i; fin_cases i <;> norm_num)
    have hdiag := hpert ![1, 1, 0] (by intro i; fin_cases i <;> norm_num)
    simp only [Lsolid, mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      at hp0m hp0p hp1m hp1p hp2m hp2p hdiag
    refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, ?_⟩
    rcases hdiag.2.2.2.2.2.2 with h | h
    · left; linarith
    · right; linarith
  · apply interior_maximal _ isOpen_Lopen
    intro x hx
    exact ⟨hx.1.le, hx.2.1.le, hx.2.2.1.le, hx.2.2.2.1.le, hx.2.2.2.2.1.le, hx.2.2.2.2.2.1.le,
      hx.2.2.2.2.2.2.imp le_of_lt le_of_lt⟩

private lemma Lsolid_regular : Lsolid = closure (interior Lsolid) := by
  apply Subset.antisymm
  · intro x hx
    rw [Metric.mem_closure_iff]
    intro ε hε
    set t : ℝ := min (1 / 2) (ε / 4)
    have ht_pos : 0 < t := lt_min (by norm_num) (by linarith)
    have ht_lt1 : t < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    have ht_eps : 2 * t < ε := by
      have : t ≤ ε / 4 := min_le_right _ _
      linarith
    rcases hx with ⟨hx00, hx02, hx10, hx12, hx20, hx21, hx01 | hx11⟩
    · refine ⟨![(1 - t) * x 0 + t * (1 / 2), (1 - t) * x 1 + t * 1, (1 - t) * x 2 + t * (1 / 2)],
        ?_, ?_⟩
      · rw [interior_Lsolid_eq]
        simp only [Lopen, mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith, by nlinarith, by nlinarith,
          Or.inl (by nlinarith)⟩
      · rw [dist_eq_norm]
        have hle : ‖x - ![(1 - t) * x 0 + t * (1 / 2), (1 - t) * x 1 + t * 1,
            (1 - t) * x 2 + t * (1 / 2)]‖ ≤ 2 * t := by
          rw [pi_norm_le_iff_of_nonneg (by positivity)]
          intro i
          fin_cases i <;> simp [Real.norm_eq_abs] <;> rw [abs_le] <;> constructor <;> nlinarith
        linarith
    · refine ⟨![(1 - t) * x 0 + t * 1, (1 - t) * x 1 + t * (1 / 2), (1 - t) * x 2 + t * (1 / 2)],
        ?_, ?_⟩
      · rw [interior_Lsolid_eq]
        simp only [Lopen, mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith, by nlinarith, by nlinarith,
          Or.inr (by nlinarith)⟩
      · rw [dist_eq_norm]
        have hle : ‖x - ![(1 - t) * x 0 + t * 1, (1 - t) * x 1 + t * (1 / 2),
            (1 - t) * x 2 + t * (1 / 2)]‖ ≤ 2 * t := by
          rw [pi_norm_le_iff_of_nonneg (by positivity)]
          intro i
          fin_cases i <;> simp [Real.norm_eq_abs] <;> rw [abs_le] <;> constructor <;> nlinarith
        linarith
  · exact closure_minimal interior_subset isCompact_Lsolid.isClosed

private lemma Lsolid_int_nonempty : (interior Lsolid).Nonempty := by
  rw [interior_Lsolid_eq]
  refine ⟨![1 / 2, 1 / 2, 1 / 2], ?_⟩
  simp only [Lopen, mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  norm_num

private def Lfaces : Fin 8 → FaceData
  | 0 => ⟨{ x | x 2 = 0 ∧ 0 ≤ x 0 ∧ x 0 ≤ 2 ∧ 0 ≤ x 1 ∧ x 1 ≤ 2 ∧ (x 0 ≤ 1 ∨ x 1 ≤ 1) },
      ![0, 0, -1], 0⟩
  | 1 => ⟨{ x | x 2 = 1 ∧ 0 ≤ x 0 ∧ x 0 ≤ 2 ∧ 0 ≤ x 1 ∧ x 1 ≤ 2 ∧ (x 0 ≤ 1 ∨ x 1 ≤ 1) },
      ![0, 0, 1], 1⟩
  | 2 => ⟨{ x | x 0 = 0 ∧ 0 ≤ x 1 ∧ x 1 ≤ 2 ∧ 0 ≤ x 2 ∧ x 2 ≤ 1 }, ![-1, 0, 0], 0⟩
  | 3 => ⟨{ x | x 1 = 0 ∧ 0 ≤ x 0 ∧ x 0 ≤ 2 ∧ 0 ≤ x 2 ∧ x 2 ≤ 1 }, ![0, -1, 0], 0⟩
  | 4 => ⟨{ x | x 0 = 2 ∧ 0 ≤ x 1 ∧ x 1 ≤ 1 ∧ 0 ≤ x 2 ∧ x 2 ≤ 1 }, ![1, 0, 0], 2⟩
  | 5 => ⟨{ x | x 1 = 2 ∧ 0 ≤ x 0 ∧ x 0 ≤ 1 ∧ 0 ≤ x 2 ∧ x 2 ≤ 1 }, ![0, 1, 0], 2⟩
  | 6 => ⟨{ x | x 0 = 1 ∧ 1 ≤ x 1 ∧ x 1 ≤ 2 ∧ 0 ≤ x 2 ∧ x 2 ≤ 1 }, ![1, 0, 0], 1⟩
  | 7 => ⟨{ x | x 1 = 1 ∧ 1 ≤ x 0 ∧ x 0 ≤ 2 ∧ 0 ≤ x 2 ∧ x 2 ≤ 1 }, ![0, 1, 0], 1⟩

private def Ledges (k : Fin 18) : EdgeData 8 :=
  match k.1 with
  | 0  => ⟨![0, 0, 0], ![0, 2, 0], 0, 2, ![1, 0, 0],  ![0, 0, 1]⟩
  | 1  => ⟨![0, 0, 0], ![2, 0, 0], 0, 3, ![0, 1, 0],  ![0, 0, 1]⟩
  | 2  => ⟨![2, 0, 0], ![2, 1, 0], 0, 4, ![-1, 0, 0], ![0, 0, 1]⟩
  | 3  => ⟨![0, 2, 0], ![1, 2, 0], 0, 5, ![0, -1, 0], ![0, 0, 1]⟩
  | 4  => ⟨![1, 1, 0], ![1, 2, 0], 0, 6, ![-1, 0, 0], ![0, 0, 1]⟩
  | 5  => ⟨![1, 1, 0], ![2, 1, 0], 0, 7, ![0, -1, 0], ![0, 0, 1]⟩
  | 6  => ⟨![0, 0, 1], ![0, 2, 1], 1, 2, ![1, 0, 0],  ![0, 0, -1]⟩
  | 7  => ⟨![0, 0, 1], ![2, 0, 1], 1, 3, ![0, 1, 0],  ![0, 0, -1]⟩
  | 8  => ⟨![2, 0, 1], ![2, 1, 1], 1, 4, ![-1, 0, 0], ![0, 0, -1]⟩
  | 9  => ⟨![0, 2, 1], ![1, 2, 1], 1, 5, ![0, -1, 0], ![0, 0, -1]⟩
  | 10 => ⟨![1, 1, 1], ![1, 2, 1], 1, 6, ![-1, 0, 0], ![0, 0, -1]⟩
  | 11 => ⟨![1, 1, 1], ![2, 1, 1], 1, 7, ![0, -1, 0], ![0, 0, -1]⟩
  | 12 => ⟨![0, 0, 0], ![0, 0, 1], 2, 3, ![0, 1, 0],  ![1, 0, 0]⟩
  | 13 => ⟨![0, 2, 0], ![0, 2, 1], 2, 5, ![0, -1, 0], ![1, 0, 0]⟩
  | 14 => ⟨![2, 0, 0], ![2, 0, 1], 3, 4, ![-1, 0, 0], ![0, 1, 0]⟩
  | 15 => ⟨![2, 1, 0], ![2, 1, 1], 4, 7, ![0, -1, 0], ![-1, 0, 0]⟩
  | 16 => ⟨![1, 2, 0], ![1, 2, 1], 5, 6, ![-1, 0, 0], ![0, -1, 0]⟩
  | _  => ⟨![1, 1, 0], ![1, 1, 1], 6, 7, ![0, 1, 0],  ![1, 0, 0]⟩

private lemma Lfaces_frontier : frontier Lsolid = ⋃ i : Fin 8, (Lfaces i).pts := by
  rw [isCompact_Lsolid.isClosed.frontier_eq, interior_Lsolid_eq]
  ext x
  simp only [mem_sdiff, mem_iUnion, Lsolid, Lopen, mem_ofPred_eq]
  constructor
  · rintro ⟨⟨hx00, hx02, hx10, hx12, hx20, hx21, hx_or⟩, hnot⟩
    by_cases hz0 : x 2 = 0
    · exact ⟨0, hz0, hx00, hx02, hx10, hx12, hx_or⟩
    by_cases hz1 : x 2 = 1
    · exact ⟨1, hz1, hx00, hx02, hx10, hx12, hx_or⟩
    by_cases hx0 : x 0 = 0
    · exact ⟨2, hx0, hx10, hx12, hx20, hx21⟩
    by_cases hy0 : x 1 = 0
    · exact ⟨3, hy0, hx00, hx02, hx20, hx21⟩
    by_cases hx2 : x 0 = 2
    · have hy1 : x 1 ≤ 1 := by rcases hx_or with h | h <;> linarith
      exact ⟨4, hx2, hx10, hy1, hx20, hx21⟩
    by_cases hy2 : x 1 = 2
    · have hx1 : x 0 ≤ 1 := by rcases hx_or with h | h <;> linarith
      exact ⟨5, hy2, hx00, hx1, hx20, hx21⟩
    by_cases hx1 : x 0 = 1
    · by_cases hy1 : x 1 ≥ 1
      · exact ⟨6, hx1, hy1, hx12, hx20, hx21⟩
      · exfalso; apply hnot
        exact ⟨lt_of_le_of_ne hx00 (Ne.symm hx0), lt_of_le_of_ne hx02 hx2,
          lt_of_le_of_ne hx10 (Ne.symm hy0), lt_of_le_of_ne hx12 hy2,
          lt_of_le_of_ne hx20 (Ne.symm hz0), lt_of_le_of_ne hx21 hz1, Or.inr (not_le.mp hy1)⟩
    by_cases hy1 : x 1 = 1
    · by_cases hx1ge : x 0 ≥ 1
      · exact ⟨7, hy1, hx1ge, hx02, hx20, hx21⟩
      · exfalso; apply hnot
        exact ⟨lt_of_le_of_ne hx00 (Ne.symm hx0), lt_of_le_of_ne hx02 hx2,
          lt_of_le_of_ne hx10 (Ne.symm hy0), lt_of_le_of_ne hx12 hy2,
          lt_of_le_of_ne hx20 (Ne.symm hz0), lt_of_le_of_ne hx21 hz1, Or.inl (not_le.mp hx1ge)⟩
    exfalso; apply hnot
    refine ⟨lt_of_le_of_ne hx00 (Ne.symm hx0), lt_of_le_of_ne hx02 hx2,
      lt_of_le_of_ne hx10 (Ne.symm hy0), lt_of_le_of_ne hx12 hy2,
      lt_of_le_of_ne hx20 (Ne.symm hz0), lt_of_le_of_ne hx21 hz1, ?_⟩
    rcases hx_or with h | h
    · exact Or.inl (lt_of_le_of_ne h hx1)
    · exact Or.inr (lt_of_le_of_ne h hy1)
  · rintro ⟨i, hi⟩
    fin_cases i <;> simp only [Lfaces, mem_ofPred_eq] at hi <;> constructor
    all_goals
      first
      | refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith,
          Or.inl (by linarith)⟩
      | refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith,
          Or.inr (by linarith)⟩
      | refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith,
          hi.2.2.2.2.2⟩
      | (intro h; rcases h with ⟨h0, h0', h1, h1', h2, h2', h_or⟩
         rcases h_or with hlt | hlt <;> linarith)

private lemma Lfaces_side (i : Fin 8) (x : Fin 3 → ℝ) (hx : x ∈ (Lfaces i).pts)
    (hother : ∀ j ≠ i, x ∉ (Lfaces j).pts) :
    ∃ r > 0, ∀ ε ∈ Ioo (0 : ℝ) r,
      x - ε • (Lfaces i).outNormal ∈ Lsolid ∧ x + ε • (Lfaces i).outNormal ∉ Lsolid := by
  have h2 := fun (h : x ∈ (Lfaces 2).pts) (hne : (2 : Fin 8) ≠ i) => hother 2 hne h
  have h3 := fun (h : x ∈ (Lfaces 3).pts) (hne : (3 : Fin 8) ≠ i) => hother 3 hne h
  have h4 := fun (h : x ∈ (Lfaces 4).pts) (hne : (4 : Fin 8) ≠ i) => hother 4 hne h
  have h5 := fun (h : x ∈ (Lfaces 5).pts) (hne : (5 : Fin 8) ≠ i) => hother 5 hne h
  have h6 := fun (h : x ∈ (Lfaces 6).pts) (hne : (6 : Fin 8) ≠ i) => hother 6 hne h
  have h7 := fun (h : x ∈ (Lfaces 7).pts) (hne : (7 : Fin 8) ≠ i) => hother 7 hne h
  have h0 := fun (h : x ∈ (Lfaces 0).pts) (hne : (0 : Fin 8) ≠ i) => hother 0 hne h
  have h1 := fun (h : x ∈ (Lfaces 1).pts) (hne : (1 : Fin 8) ≠ i) => hother 1 hne h
  fin_cases i
  · simp only [Lfaces, mem_ofPred_eq] at hx h2 h3 h4 h5 h6 h7
    refine ⟨1, by norm_num, fun ε hε => ?_⟩
    simp only [Lfaces, Lsolid, mem_ofPred_eq, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, mul_zero,
      mul_neg, mul_one, sub_zero, add_zero, sub_neg_eq_add]
    refine ⟨⟨by linarith, by linarith, by linarith, by linarith, by linarith [hε.1],
      by linarith [hε.2], hx.2.2.2.2.2⟩, ?_⟩
    rintro ⟨_, _, _, _, hbad, _⟩
    linarith [hε.1]
  · simp only [Lfaces, mem_ofPred_eq] at hx
    refine ⟨1, by norm_num, fun ε hε => ?_⟩
    simp only [Lfaces, Lsolid, mem_ofPred_eq, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, mul_zero,
      mul_one, sub_zero, add_zero]
    refine ⟨⟨by linarith, by linarith, by linarith, by linarith, by linarith [hε.2],
      by linarith [hε.1], hx.2.2.2.2.2⟩, ?_⟩
    rintro ⟨_, _, _, _, _, hbad, _⟩
    linarith [hε.1]
  · simp only [Lfaces, mem_ofPred_eq] at hx h0 h1 h3 h5
    have hz0 : x 2 ≠ 0 := fun e => h0 ⟨e, by linarith, by linarith, by linarith, by linarith,
      Or.inl (by linarith)⟩ (by decide)
    have hz1 : x 2 ≠ 1 := fun e => h1 ⟨e, by linarith, by linarith, by linarith, by linarith,
      Or.inl (by linarith)⟩ (by decide)
    have hy0 : x 1 ≠ 0 := fun e => h3 ⟨e, by linarith, by linarith, by linarith, by linarith⟩ (by decide)
    have hy2 : x 1 ≠ 2 := fun e => h5 ⟨e, by linarith, by linarith, by linarith, by linarith⟩ (by decide)
    refine ⟨1, by norm_num, fun ε hε => ?_⟩
    simp only [Lfaces, Lsolid, mem_ofPred_eq, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, mul_zero,
      mul_neg, mul_one, sub_zero, add_zero, sub_neg_eq_add]
    refine ⟨⟨by linarith [hε.1], by linarith [hε.2], by linarith, by linarith, by linarith,
      by linarith, Or.inl (by linarith [hε.2])⟩, ?_⟩
    rintro ⟨hbad, _⟩
    linarith [hε.1]
  · simp only [Lfaces, mem_ofPred_eq] at hx
    refine ⟨1, by norm_num, fun ε hε => ?_⟩
    simp only [Lfaces, Lsolid, mem_ofPred_eq, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, mul_zero,
      mul_neg, mul_one, sub_zero, add_zero, sub_neg_eq_add]
    refine ⟨⟨by linarith, by linarith, by linarith [hε.1], by linarith [hε.2], by linarith,
      by linarith, Or.inr (by linarith [hε.2])⟩, ?_⟩
    rintro ⟨_, _, hbad, _⟩
    linarith [hε.1]
  · simp only [Lfaces, mem_ofPred_eq] at hx
    refine ⟨1, by norm_num, fun ε hε => ?_⟩
    simp only [Lfaces, Lsolid, mem_ofPred_eq, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, mul_zero,
      mul_one, sub_zero, add_zero]
    refine ⟨⟨by linarith [hε.2], by linarith [hε.1], by linarith, by linarith, by linarith,
      by linarith, Or.inr (by linarith)⟩, ?_⟩
    rintro ⟨_, hbad, _⟩
    linarith [hε.1]
  · simp only [Lfaces, mem_ofPred_eq] at hx
    refine ⟨1, by norm_num, fun ε hε => ?_⟩
    simp only [Lfaces, Lsolid, mem_ofPred_eq, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, mul_zero,
      mul_one, sub_zero, add_zero]
    refine ⟨⟨by linarith, by linarith, by linarith [hε.2], by linarith [hε.1], by linarith,
      by linarith, Or.inl (by linarith)⟩, ?_⟩
    rintro ⟨_, _, _, hbad, _⟩
    linarith [hε.1]
  · simp only [Lfaces, mem_ofPred_eq] at hx h7
    have hy1 : x 1 ≠ 1 := fun e => h7 ⟨e, by linarith, by linarith, by linarith, by linarith⟩ (by decide)
    have hy1_gt : 1 < x 1 := lt_of_le_of_ne hx.2.1 (Ne.symm hy1)
    refine ⟨1, by norm_num, fun ε hε => ?_⟩
    simp only [Lfaces, Lsolid, mem_ofPred_eq, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, mul_zero,
      mul_one, sub_zero, add_zero]
    refine ⟨⟨by linarith [hε.2], by linarith [hε.1], by linarith, by linarith, by linarith,
      by linarith, Or.inl (by linarith [hε.1])⟩, ?_⟩
    rintro ⟨_, _, _, _, _, _, hbad | hbad⟩ <;> linarith [hε.1]
  · simp only [Lfaces, mem_ofPred_eq] at hx h6
    have hx1 : x 0 ≠ 1 := fun e => h6 ⟨e, by linarith, by linarith, by linarith, by linarith⟩ (by decide)
    have hx1_gt : 1 < x 0 := lt_of_le_of_ne hx.2.1 (Ne.symm hx1)
    refine ⟨1, by norm_num, fun ε hε => ?_⟩
    simp only [Lfaces, Lsolid, mem_ofPred_eq, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, mul_zero,
      mul_one, sub_zero, add_zero]
    refine ⟨⟨by linarith, by linarith, by linarith [hε.2], by linarith [hε.1], by linarith,
      by linarith, Or.inr (by linarith [hε.1])⟩, ?_⟩
    rintro ⟨_, _, _, _, _, _, hbad | hbad⟩ <;> linarith [hε.1]

private lemma Ledges_on_faces (k : Fin 18) :
    segment ℝ (Ledges k).p0 (Ledges k).p1 ⊆
      (Lfaces (Ledges k).f1).pts ∩ (Lfaces (Ledges k).f2).pts := by
  intro x hx
  rw [segment_eq_image] at hx
  obtain ⟨t, ht, rfl⟩ := hx
  fin_cases k <;>
    simp only [Ledges, Lfaces, mem_inter_iff, mem_ofPred_eq, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
    constructor <;>
    first
    | exact ⟨by linarith [ht.1, ht.2], by linarith [ht.1, ht.2], by linarith [ht.1, ht.2],
        by linarith [ht.1, ht.2], by linarith [ht.1, ht.2]⟩
    | exact ⟨by linarith [ht.1, ht.2], by linarith [ht.1, ht.2], by linarith [ht.1, ht.2],
        by linarith [ht.1, ht.2], by linarith [ht.1, ht.2], Or.inl (by linarith [ht.1, ht.2])⟩
    | exact ⟨by linarith [ht.1, ht.2], by linarith [ht.1, ht.2], by linarith [ht.1, ht.2],
        by linarith [ht.1, ht.2], by linarith [ht.1, ht.2], Or.inr (by linarith [ht.1, ht.2])⟩

private lemma Ledges_open_only_two_faces (k : Fin 18) (x : Fin 3 → ℝ)
    (hx : x ∈ openSegment ℝ (Ledges k).p0 (Ledges k).p1)
    (g : Fin 8) (hg1 : g ≠ (Ledges k).f1) (hg2 : g ≠ (Ledges k).f2) :
    x ∉ (Lfaces g).pts := by
  rw [openSegment_eq_image] at hx
  obtain ⟨t, ht, rfl⟩ := hx
  fin_cases k <;> fin_cases g <;>
    first
    | exact absurd rfl hg1
    | exact absurd rfl hg2
    | (intro h
       simp only [Ledges, Lfaces, mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
         Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h
       rcases h with ⟨hA, hB⟩
       try linarith [ht.1, ht.2])

private lemma Ledges_distinct_face_pairs :
    ∀ k₁ k₂ : Fin 18, k₁ ≠ k₂ →
      ¬ ((Ledges k₁).f1 = (Ledges k₂).f1 ∧ (Ledges k₁).f2 = (Ledges k₂).f2) ∧
      ¬ ((Ledges k₁).f1 = (Ledges k₂).f2 ∧ (Ledges k₁).f2 = (Ledges k₂).f1) := by
  decide

private lemma Ledges_disjoint_open (k₁ k₂ : Fin 18) (hne : k₁ ≠ k₂) :
    Disjoint (openSegment ℝ (Ledges k₁).p0 (Ledges k₁).p1)
      (openSegment ℝ (Ledges k₂).p0 (Ledges k₂).p1) := by
  rw [disjoint_left]
  intro x hx1 hx2
  have h2on := openSegment_subset_segment ℝ _ _ hx2
  have h2f := Ledges_on_faces k₂ h2on
  have hne_pair := Ledges_distinct_face_pairs k₁ k₂ hne
  by_cases hf1 : (Ledges k₂).f1 = (Ledges k₁).f1
  · have hne2 : (Ledges k₂).f2 ≠ (Ledges k₁).f2 := fun e => hne_pair.1 ⟨hf1.symm, e.symm⟩
    by_cases hf21 : (Ledges k₂).f2 = (Ledges k₁).f1
    · exact absurd (hf1.trans hf21.symm) (by fin_cases k₂ <;> decide)
    · exact Ledges_open_only_two_faces k₁ x hx1 (Ledges k₂).f2 hf21 hne2 h2f.2
  · by_cases hf12 : (Ledges k₂).f1 = (Ledges k₁).f2
    · have hne2 : (Ledges k₂).f2 ≠ (Ledges k₁).f1 := fun e => hne_pair.2 ⟨e.symm, hf12.symm⟩
      have hne22 : (Ledges k₂).f2 ≠ (Ledges k₁).f2 :=
        fun e => (by fin_cases k₂ <;> decide : (Ledges k₂).f1 ≠ (Ledges k₂).f2) (hf12.trans e.symm)
      exact Ledges_open_only_two_faces k₁ x hx1 (Ledges k₂).f2 hne2 hne22 h2f.2
    · exact Ledges_open_only_two_faces k₁ x hx1 (Ledges k₂).f1 hf1 hf12 h2f.1

private lemma Lfaces_inter_covered (i j : Fin 8) (hij : i ≠ j) :
    ∃ V : Finset (Fin 3 → ℝ),
      ((Lfaces i).pts ∩ (Lfaces j).pts) \
        (⋃ k ∈ { k : Fin 18 |
            ((Ledges k).f1 = i ∧ (Ledges k).f2 = j) ∨
            ((Ledges k).f1 = j ∧ (Ledges k).f2 = i) },
          segment ℝ (Ledges k).p0 (Ledges k).p1) ⊆ (V : Set (Fin 3 → ℝ)) := by
  refine ⟨∅, ?_⟩
  intro x ⟨hx, hnot⟩
  exfalso
  have hseg : ∀ (a b : Fin 3 → ℝ), (∃ t ∈ Icc (0 : ℝ) 1, (1 - t) • a + t • b = x) →
      x ∈ segment ℝ a b := by
    intro a b ht
    rw [segment_eq_image]
    exact ht
  fin_cases i <;> fin_cases j <;>
    simp only [Lfaces, mem_inter_iff, mem_ofPred_eq] at hx
  all_goals
    first
    | exact absurd rfl hij
    | (rcases hx with ⟨hA, hB⟩; linarith)
    | (apply hnot; refine mem_iUnion₂.mpr ?_)
  · refine ⟨0, Or.inl ⟨rfl, rfl⟩, hseg _ _ ⟨x 1 / 2, ⟨by linarith, by linarith⟩, ?_⟩⟩
    ext m; fin_cases m <;> simp [Ledges] <;> linarith
  · refine ⟨1, Or.inl ⟨rfl, rfl⟩, hseg _ _ ⟨x 0 / 2, ⟨by linarith, by linarith⟩, ?_⟩⟩
    ext m; fin_cases m <;> simp [Ledges] <;> linarith
  · refine ⟨2, Or.inl ⟨rfl, rfl⟩, hseg _ _ ⟨x 1, ⟨by linarith, by linarith⟩, ?_⟩⟩
    ext m; fin_cases m <;> simp [Ledges] <;> linarith
  · refine ⟨3, Or.inl ⟨rfl, rfl⟩, hseg _ _ ⟨x 0, ⟨by linarith, by linarith⟩, ?_⟩⟩
    ext m; fin_cases m <;> simp [Ledges] <;> linarith
  · refine ⟨4, Or.inl ⟨rfl, rfl⟩, hseg _ _ ⟨x 1 - 1, ⟨by linarith, by linarith⟩, ?_⟩⟩
    ext m; fin_cases m <;> simp [Ledges] <;> linarith
  · refine ⟨5, Or.inl ⟨rfl, rfl⟩, hseg _ _ ⟨x 0 - 1, ⟨by linarith, by linarith⟩, ?_⟩⟩
    ext m; fin_cases m <;> simp [Ledges] <;> linarith
  · refine ⟨6, Or.inl ⟨rfl, rfl⟩, hseg _ _ ⟨x 1 / 2, ⟨by linarith, by linarith⟩, ?_⟩⟩
    ext m; fin_cases m <;> simp [Ledges] <;> linarith
  · refine ⟨7, Or.inl ⟨rfl, rfl⟩, hseg _ _ ⟨x 0 / 2, ⟨by linarith, by linarith⟩, ?_⟩⟩
    ext m; fin_cases m <;> simp [Ledges] <;> linarith
  · refine ⟨8, Or.inl ⟨rfl, rfl⟩, hseg _ _ ⟨x 1, ⟨by linarith, by linarith⟩, ?_⟩⟩
    ext m; fin_cases m <;> simp [Ledges] <;> linarith
  · refine ⟨9, Or.inl ⟨rfl, rfl⟩, hseg _ _ ⟨x 0, ⟨by linarith, by linarith⟩, ?_⟩⟩
    ext m; fin_cases m <;> simp [Ledges] <;> linarith
  · refine ⟨10, Or.inl ⟨rfl, rfl⟩, hseg _ _ ⟨x 1 - 1, ⟨by linarith, by linarith⟩, ?_⟩⟩
    ext m; fin_cases m <;> simp [Ledges] <;> linarith
  · refine ⟨11, Or.inl ⟨rfl, rfl⟩, hseg _ _ ⟨x 0 - 1, ⟨by linarith, by linarith⟩, ?_⟩⟩
    ext m; fin_cases m <;> simp [Ledges] <;> linarith
  · refine ⟨0, Or.inr ⟨rfl, rfl⟩, hseg _ _ ⟨x 1 / 2, ⟨by linarith, by linarith⟩, ?_⟩⟩
    ext m; fin_cases m <;> simp [Ledges] <;> linarith
  · refine ⟨6, Or.inr ⟨rfl, rfl⟩, hseg _ _ ⟨x 1 / 2, ⟨by linarith, by linarith⟩, ?_⟩⟩
    ext m; fin_cases m <;> simp [Ledges] <;> linarith
  · refine ⟨12, Or.inl ⟨rfl, rfl⟩, hseg _ _ ⟨x 2, ⟨by linarith, by linarith⟩, ?_⟩⟩
    ext m; fin_cases m <;> simp [Ledges] <;> linarith
  · refine ⟨13, Or.inl ⟨rfl, rfl⟩, hseg _ _ ⟨x 2, ⟨by linarith, by linarith⟩, ?_⟩⟩
    ext m; fin_cases m <;> simp [Ledges] <;> linarith
  · refine ⟨1, Or.inr ⟨rfl, rfl⟩, hseg _ _ ⟨x 0 / 2, ⟨by linarith, by linarith⟩, ?_⟩⟩
    ext m; fin_cases m <;> simp [Ledges] <;> linarith
  · refine ⟨7, Or.inr ⟨rfl, rfl⟩, hseg _ _ ⟨x 0 / 2, ⟨by linarith, by linarith⟩, ?_⟩⟩
    ext m; fin_cases m <;> simp [Ledges] <;> linarith
  · refine ⟨12, Or.inr ⟨rfl, rfl⟩, hseg _ _ ⟨x 2, ⟨by linarith, by linarith⟩, ?_⟩⟩
    ext m; fin_cases m <;> simp [Ledges] <;> linarith
  · refine ⟨14, Or.inl ⟨rfl, rfl⟩, hseg _ _ ⟨x 2, ⟨by linarith, by linarith⟩, ?_⟩⟩
    ext m; fin_cases m <;> simp [Ledges] <;> linarith
  · refine ⟨2, Or.inr ⟨rfl, rfl⟩, hseg _ _ ⟨x 1, ⟨by linarith, by linarith⟩, ?_⟩⟩
    ext m; fin_cases m <;> simp [Ledges] <;> linarith
  · refine ⟨8, Or.inr ⟨rfl, rfl⟩, hseg _ _ ⟨x 1, ⟨by linarith, by linarith⟩, ?_⟩⟩
    ext m; fin_cases m <;> simp [Ledges] <;> linarith
  · refine ⟨14, Or.inr ⟨rfl, rfl⟩, hseg _ _ ⟨x 2, ⟨by linarith, by linarith⟩, ?_⟩⟩
    ext m; fin_cases m <;> simp [Ledges] <;> linarith
  · refine ⟨15, Or.inl ⟨rfl, rfl⟩, hseg _ _ ⟨x 2, ⟨by linarith, by linarith⟩, ?_⟩⟩
    ext m; fin_cases m <;> simp [Ledges] <;> linarith
  · refine ⟨3, Or.inr ⟨rfl, rfl⟩, hseg _ _ ⟨x 0, ⟨by linarith, by linarith⟩, ?_⟩⟩
    ext m; fin_cases m <;> simp [Ledges] <;> linarith
  · refine ⟨9, Or.inr ⟨rfl, rfl⟩, hseg _ _ ⟨x 0, ⟨by linarith, by linarith⟩, ?_⟩⟩
    ext m; fin_cases m <;> simp [Ledges] <;> linarith
  · refine ⟨13, Or.inr ⟨rfl, rfl⟩, hseg _ _ ⟨x 2, ⟨by linarith, by linarith⟩, ?_⟩⟩
    ext m; fin_cases m <;> simp [Ledges] <;> linarith
  · refine ⟨16, Or.inl ⟨rfl, rfl⟩, hseg _ _ ⟨x 2, ⟨by linarith, by linarith⟩, ?_⟩⟩
    ext m; fin_cases m <;> simp [Ledges] <;> linarith
  · refine ⟨4, Or.inr ⟨rfl, rfl⟩, hseg _ _ ⟨x 1 - 1, ⟨by linarith, by linarith⟩, ?_⟩⟩
    ext m; fin_cases m <;> simp [Ledges] <;> linarith
  · refine ⟨10, Or.inr ⟨rfl, rfl⟩, hseg _ _ ⟨x 1 - 1, ⟨by linarith, by linarith⟩, ?_⟩⟩
    ext m; fin_cases m <;> simp [Ledges] <;> linarith
  · refine ⟨16, Or.inr ⟨rfl, rfl⟩, hseg _ _ ⟨x 2, ⟨by linarith, by linarith⟩, ?_⟩⟩
    ext m; fin_cases m <;> simp [Ledges] <;> linarith
  · refine ⟨17, Or.inl ⟨rfl, rfl⟩, hseg _ _ ⟨x 2, ⟨by linarith, by linarith⟩, ?_⟩⟩
    ext m; fin_cases m <;> simp [Ledges] <;> linarith
  · refine ⟨5, Or.inr ⟨rfl, rfl⟩, hseg _ _ ⟨x 0 - 1, ⟨by linarith, by linarith⟩, ?_⟩⟩
    ext m; fin_cases m <;> simp [Ledges] <;> linarith
  · refine ⟨11, Or.inr ⟨rfl, rfl⟩, hseg _ _ ⟨x 0 - 1, ⟨by linarith, by linarith⟩, ?_⟩⟩
    ext m; fin_cases m <;> simp [Ledges] <;> linarith
  · refine ⟨15, Or.inr ⟨rfl, rfl⟩, hseg _ _ ⟨x 2, ⟨by linarith, by linarith⟩, ?_⟩⟩
    ext m; fin_cases m <;> simp [Ledges] <;> linarith
  · refine ⟨17, Or.inr ⟨rfl, rfl⟩, hseg _ _ ⟨x 2, ⟨by linarith, by linarith⟩, ?_⟩⟩
    ext m; fin_cases m <;> simp [Ledges] <;> linarith

def Lpoly : Polyhedron3D where
  solid := Lsolid
  h_compact := isCompact_Lsolid
  h_regular := Lsolid_regular
  h_int_nonempty := Lsolid_int_nonempty
  h_connected := isConnected_Lsolid
  numFaces := 8
  faces := Lfaces
  h_normal_unit := fun i => by fin_cases i <;> simp [Lfaces, normSq3, dot3]
  h_on_plane := fun i x hx => by
    fin_cases i <;> simp only [Lfaces, mem_ofPred_eq, dot3] at hx ⊢ <;>
      simp [hx.1]
  h_frontier := Lfaces_frontier
  h_side := Lfaces_side
  numEdges := 18
  edges := Ledges
  h_edge_ne := fun k => by
    fin_cases k <;> intro h <;> simp [Ledges] at h
  h_edge_faces_ne := fun k => by fin_cases k <;> decide
  h_edge_on_faces := Ledges_on_faces
  h_edge_disjoint_open := Ledges_disjoint_open
  h_face_inter_covered := Lfaces_inter_covered
  h_v1_unit := fun k => by fin_cases k <;> simp [Ledges, normSq3, dot3]
  h_v2_unit := fun k => by fin_cases k <;> simp [Ledges, normSq3, dot3]
  h_v1_perp_edge := fun k => by fin_cases k <;> simp [Ledges, dot3]
  h_v2_perp_edge := fun k => by fin_cases k <;> simp [Ledges, dot3]
  h_v1_perp_normal := fun k => by fin_cases k <;> simp [Ledges, Lfaces, dot3]
  h_v2_perp_normal := fun k => by fin_cases k <;> simp [Ledges, Lfaces, dot3]
  h_v1_inward := fun k => by
    refine ⟨1 / 2, by norm_num, fun ε ⟨hε0, hε1⟩ => ?_⟩
    fin_cases k <;>
      simp only [Ledges, Lfaces, mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
      first
      | refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, Or.inl (by linarith)⟩
      | refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, Or.inr (by linarith)⟩
      | refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
  h_v2_inward := fun k => by
    refine ⟨1 / 2, by norm_num, fun ε ⟨hε0, hε1⟩ => ?_⟩
    fin_cases k <;>
      simp only [Ledges, Lfaces, mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
      refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

lemma Lpoly_edgeFormula : Lpoly.edgeFormula = 5 / 2 := by
  have hterm : ∀ k : Fin 18,
      Lpoly.edgeLen k * (Real.pi - Lpoly.dihedral k) =
        if (k : ℕ) = 0 ∨ (k : ℕ) = 1 ∨ (k : ℕ) = 6 ∨ (k : ℕ) = 7 then Real.pi
        else if (k : ℕ) = 17 then -(Real.pi / 2)
        else Real.pi / 2 := by
    intro k
    fin_cases k <;>
      simp [Lpoly, Polyhedron3D.edgeLen, Polyhedron3D.dihedral, Ledges, Lfaces,
        normSq3, dot3, Real.arccos_zero] <;>
      norm_num <;>
      ring
  have hsum : (∑ k : Fin Lpoly.numEdges, Lpoly.edgeLen k * (Real.pi - Lpoly.dihedral k)) =
      10 * Real.pi := by
    change (∑ k : Fin 18, Lpoly.edgeLen k * (Real.pi - Lpoly.dihedral k)) = 10 * Real.pi
    simp_rw [hterm]
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
    norm_num
    ring
  rw [Polyhedron3D.edgeFormula, hsum]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp
  ring

lemma Lsolid_not_convex : ¬ Convex ℝ Lsolid := by
  intro hconv
  have hp1 : (![2, 1 / 2, 0] : Fin 3 → ℝ) ∈ Lsolid := by
    simp [Lsolid]; norm_num
  have hp2 : (![1 / 2, 2, 0] : Fin 3 → ℝ) ∈ Lsolid := by
    simp [Lsolid]; norm_num
  have hmid := hconv hp1 hp2 (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)
  simp only [Lsolid, mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hmid
  rcases hmid.2.2.2.2.2.2 with h | h <;> norm_num at h

private lemma caliperWidth_Bsolid (u : Fin 3 → ℝ) :
    caliperWidth Bsolid u = 2 * |u 0| + 2 * |u 1| + |u 2| := by
  have hsup : sSup { dot3 u x | x ∈ Bsolid } =
      max (2 * u 0) 0 + max (2 * u 1) 0 + max (u 2) 0 := by
    apply le_antisymm
    · apply csSup_le
      · exact ⟨0, 0, by simp [Bsolid], by simp [dot3]⟩
      · rintro _ ⟨x, hx, rfl⟩
        simp only [Bsolid, mem_ofPred_eq] at hx
        simp only [dot3]
        have h0 : u 0 * x 0 ≤ max (2 * u 0) 0 := by
          rcases le_total (u 0) 0 with h | h
          · exact (mul_nonpos_of_nonpos_of_nonneg h hx.1).trans (le_max_right _ _)
          · exact (mul_le_mul_of_nonneg_left hx.2.1 h).trans (by linarith [le_max_left (2 * u 0) 0])
        have h1 : u 1 * x 1 ≤ max (2 * u 1) 0 := by
          rcases le_total (u 1) 0 with h | h
          · exact (mul_nonpos_of_nonpos_of_nonneg h hx.2.2.1).trans (le_max_right _ _)
          · exact (mul_le_mul_of_nonneg_left hx.2.2.2.1 h).trans (by linarith [le_max_left (2 * u 1) 0])
        have h2 : u 2 * x 2 ≤ max (u 2) 0 := by
          rcases le_total (u 2) 0 with h | h
          · exact (mul_nonpos_of_nonpos_of_nonneg h hx.2.2.2.2.1).trans (le_max_right _ _)
          · exact (mul_le_mul_of_nonneg_left hx.2.2.2.2.2 h).trans (by linarith [le_max_left (u 2) 0])
        linarith
    · apply le_csSup
      · refine ⟨2 * |u 0| + 2 * |u 1| + |u 2|, ?_⟩
        rintro _ ⟨x, hx, rfl⟩
        simp only [Bsolid, mem_ofPred_eq] at hx
        simp only [dot3]
        have h0 : u 0 * x 0 ≤ 2 * |u 0| :=
          (le_abs_self _).trans (by rw [abs_mul, abs_of_nonneg hx.1]; nlinarith [abs_nonneg (u 0)])
        have h1 : u 1 * x 1 ≤ 2 * |u 1| :=
          (le_abs_self _).trans (by rw [abs_mul, abs_of_nonneg hx.2.2.1]; nlinarith [abs_nonneg (u 1)])
        have h2 : u 2 * x 2 ≤ |u 2| :=
          (le_abs_self _).trans (by rw [abs_mul, abs_of_nonneg hx.2.2.2.2.1]; nlinarith [abs_nonneg (u 2)])
        linarith
      · refine ⟨![if 0 ≤ u 0 then 2 else 0, if 0 ≤ u 1 then 2 else 0, if 0 ≤ u 2 then 1 else 0],
          ?_, ?_⟩
        · simp only [Bsolid, mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
          split_ifs <;> norm_num
        · have hm (a c : ℝ) (hc : 0 ≤ c) : a * (if 0 ≤ a then c else 0) = max (c * a) 0 := by
            split_ifs with h
            · rw [max_eq_left (mul_nonneg hc h), mul_comm]
            · rw [mul_zero, max_eq_right (mul_nonpos_of_nonneg_of_nonpos hc (le_of_not_ge h))]
          simp only [dot3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
          rw [hm _ 2 (by norm_num), hm _ 2 (by norm_num), hm _ 1 (by norm_num), one_mul]
  have hinf : sInf { dot3 u x | x ∈ Bsolid } =
      min (2 * u 0) 0 + min (2 * u 1) 0 + min (u 2) 0 := by
    apply le_antisymm
    · apply csInf_le
      · refine ⟨-(2 * |u 0| + 2 * |u 1| + |u 2|), ?_⟩
        rintro _ ⟨x, hx, rfl⟩
        simp only [Bsolid, mem_ofPred_eq] at hx
        simp only [dot3]
        have h0 : -(2 * |u 0|) ≤ u 0 * x 0 := by
          have : |u 0 * x 0| ≤ 2 * |u 0| := by
            rw [abs_mul, abs_of_nonneg hx.1]; nlinarith [abs_nonneg (u 0)]
          linarith [neg_abs_le (u 0 * x 0)]
        have h1 : -(2 * |u 1|) ≤ u 1 * x 1 := by
          have : |u 1 * x 1| ≤ 2 * |u 1| := by
            rw [abs_mul, abs_of_nonneg hx.2.2.1]; nlinarith [abs_nonneg (u 1)]
          linarith [neg_abs_le (u 1 * x 1)]
        have h2 : -|u 2| ≤ u 2 * x 2 := by
          have : |u 2 * x 2| ≤ |u 2| := by
            rw [abs_mul, abs_of_nonneg hx.2.2.2.2.1]; nlinarith [abs_nonneg (u 2)]
          linarith [neg_abs_le (u 2 * x 2)]
        linarith
      · refine ⟨![if 0 ≤ u 0 then 0 else 2, if 0 ≤ u 1 then 0 else 2, if 0 ≤ u 2 then 0 else 1],
          ?_, ?_⟩
        · simp only [Bsolid, mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
          split_ifs <;> norm_num
        · have hn (a c : ℝ) (hc : 0 ≤ c) : a * (if 0 ≤ a then 0 else c) = min (c * a) 0 := by
            split_ifs with h
            · rw [mul_zero, min_eq_right (mul_nonneg hc h)]
            · rw [min_eq_left (mul_nonpos_of_nonneg_of_nonpos hc (le_of_not_ge h)), mul_comm]
          simp only [dot3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
          rw [hn _ 2 (by norm_num), hn _ 2 (by norm_num), hn _ 1 (by norm_num), one_mul]
    · apply le_csInf
      · exact ⟨0, 0, by simp [Bsolid], by simp [dot3]⟩
      · rintro _ ⟨x, hx, rfl⟩
        simp only [Bsolid, mem_ofPred_eq] at hx
        simp only [dot3]
        have h0 : min (2 * u 0) 0 ≤ u 0 * x 0 := by
          rcases le_total (u 0) 0 with h | h
          · exact (min_le_left _ _).trans (by nlinarith)
          · exact (min_le_right _ _).trans (mul_nonneg h hx.1)
        have h1 : min (2 * u 1) 0 ≤ u 1 * x 1 := by
          rcases le_total (u 1) 0 with h | h
          · exact (min_le_left _ _).trans (by nlinarith)
          · exact (min_le_right _ _).trans (mul_nonneg h hx.2.2.1)
        have h2 : min (u 2) 0 ≤ u 2 * x 2 := by
          rcases le_total (u 2) 0 with h | h
          · exact (min_le_left _ _).trans (by nlinarith)
          · exact (min_le_right _ _).trans (mul_nonneg h hx.2.2.2.2.1)
        linarith
  rw [caliperWidth, hsup, hinf]
  have habs (t : ℝ) : max t 0 - min t 0 = |t| := by
    rcases le_total t 0 with h | h <;> simp [abs_of_nonneg, abs_of_nonpos, h]
  have := habs (2 * u 0)
  have := habs (2 * u 1)
  have := habs (u 2)
  rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at *
  linarith

private lemma caliperWidth_Lsolid_formula (u : Fin 3 → ℝ) :
    caliperWidth Lsolid u =
      (max (max (u 0) 0 + max (2 * u 1) 0) (max (2 * u 0) 0 + max (u 1) 0) + max (u 2) 0) -
      (min (min (u 0) 0 + min (2 * u 1) 0) (min (2 * u 0) 0 + min (u 1) 0) + min (u 2) 0) := by
  have hsup : sSup { dot3 u x | x ∈ Lsolid } =
      max (max (u 0) 0 + max (2 * u 1) 0) (max (2 * u 0) 0 + max (u 1) 0) + max (u 2) 0 := by
    apply le_antisymm
    · apply csSup_le
      · exact ⟨0, 0, by simp [Lsolid], by simp [dot3]⟩
      · rintro _ ⟨x, hx, rfl⟩
        simp only [Lsolid, mem_ofPred_eq] at hx
        simp only [dot3]
        have h2 : u 2 * x 2 ≤ max (u 2) 0 := by
          rcases le_total (u 2) 0 with h | h
          · exact (mul_nonpos_of_nonpos_of_nonneg h hx.2.2.2.2.1).trans (le_max_right _ _)
          · exact (mul_le_mul_of_nonneg_left hx.2.2.2.2.2.1 h).trans (by linarith [le_max_left (u 2) 0])
        rcases hx.2.2.2.2.2.2 with hx0 | hx1
        · have h0 : u 0 * x 0 ≤ max (u 0) 0 := by
            rcases le_total (u 0) 0 with h | h
            · exact (mul_nonpos_of_nonpos_of_nonneg h hx.1).trans (le_max_right _ _)
            · exact (mul_le_mul_of_nonneg_left hx0 h).trans (by linarith [le_max_left (u 0) 0])
          have h1 : u 1 * x 1 ≤ max (2 * u 1) 0 := by
            rcases le_total (u 1) 0 with h | h
            · exact (mul_nonpos_of_nonpos_of_nonneg h hx.2.2.1).trans (le_max_right _ _)
            · exact (mul_le_mul_of_nonneg_left hx.2.2.2.1 h).trans (by linarith [le_max_left (2 * u 1) 0])
          linarith [le_max_left (max (u 0) 0 + max (2 * u 1) 0) (max (2 * u 0) 0 + max (u 1) 0)]
        · have h0 : u 0 * x 0 ≤ max (2 * u 0) 0 := by
            rcases le_total (u 0) 0 with h | h
            · exact (mul_nonpos_of_nonpos_of_nonneg h hx.1).trans (le_max_right _ _)
            · exact (mul_le_mul_of_nonneg_left hx.2.1 h).trans (by linarith [le_max_left (2 * u 0) 0])
          have h1 : u 1 * x 1 ≤ max (u 1) 0 := by
            rcases le_total (u 1) 0 with h | h
            · exact (mul_nonpos_of_nonpos_of_nonneg h hx.2.2.1).trans (le_max_right _ _)
            · exact (mul_le_mul_of_nonneg_left hx1 h).trans (by linarith [le_max_left (u 1) 0])
          linarith [le_max_right (max (u 0) 0 + max (2 * u 1) 0) (max (2 * u 0) 0 + max (u 1) 0)]
    · have hbdd : BddAbove { dot3 u x | x ∈ Lsolid } := by
        refine ⟨2 * |u 0| + 2 * |u 1| + |u 2|, ?_⟩
        rintro _ ⟨x, hx, rfl⟩
        have hxb := Lsolid_subset_Bsolid hx
        simp only [Bsolid, mem_ofPred_eq] at hxb
        simp only [dot3]
        have h0 : u 0 * x 0 ≤ 2 * |u 0| :=
          (le_abs_self _).trans (by rw [abs_mul, abs_of_nonneg hxb.1]; nlinarith [abs_nonneg (u 0)])
        have h1 : u 1 * x 1 ≤ 2 * |u 1| :=
          (le_abs_self _).trans (by rw [abs_mul, abs_of_nonneg hxb.2.2.1]; nlinarith [abs_nonneg (u 1)])
        have h2 : u 2 * x 2 ≤ |u 2| :=
          (le_abs_self _).trans (by rw [abs_mul, abs_of_nonneg hxb.2.2.2.2.1]; nlinarith [abs_nonneg (u 2)])
        linarith
      have hm (a c : ℝ) (hc : 0 ≤ c) : a * (if 0 ≤ a then c else 0) = max (c * a) 0 := by
        split_ifs with h
        · rw [max_eq_left (mul_nonneg hc h), mul_comm]
        · rw [mul_zero, max_eq_right (mul_nonpos_of_nonneg_of_nonpos hc (le_of_not_ge h))]
      have hB1 : max (u 0) 0 + max (2 * u 1) 0 + max (u 2) 0 ≤ sSup { dot3 u x | x ∈ Lsolid } := by
        apply le_csSup hbdd
        refine ⟨![if 0 ≤ u 0 then 1 else 0, if 0 ≤ u 1 then 2 else 0, if 0 ≤ u 2 then 1 else 0],
          ?_, ?_⟩
        · simp only [Lsolid, mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
          split_ifs <;> norm_num
        · simp only [dot3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
          rw [hm _ 1 (by norm_num), hm _ 2 (by norm_num), hm _ 1 (by norm_num), one_mul, one_mul]
      have hB2 : max (2 * u 0) 0 + max (u 1) 0 + max (u 2) 0 ≤ sSup { dot3 u x | x ∈ Lsolid } := by
        apply le_csSup hbdd
        refine ⟨![if 0 ≤ u 0 then 2 else 0, if 0 ≤ u 1 then 1 else 0, if 0 ≤ u 2 then 1 else 0],
          ?_, ?_⟩
        · simp only [Lsolid, mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
          split_ifs <;> norm_num
        · simp only [dot3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
          rw [hm _ 2 (by norm_num), hm _ 1 (by norm_num), hm _ 1 (by norm_num), one_mul, one_mul]
      rcases le_total (max (u 0) 0 + max (2 * u 1) 0) (max (2 * u 0) 0 + max (u 1) 0) with h | h
      · rw [max_eq_right h]; exact hB2
      · rw [max_eq_left h]; exact hB1
  have hinf : sInf { dot3 u x | x ∈ Lsolid } =
      min (min (u 0) 0 + min (2 * u 1) 0) (min (2 * u 0) 0 + min (u 1) 0) + min (u 2) 0 := by
    apply le_antisymm
    · have hbdd : BddBelow { dot3 u x | x ∈ Lsolid } := by
        refine ⟨-(2 * |u 0| + 2 * |u 1| + |u 2|), ?_⟩
        rintro _ ⟨x, hx, rfl⟩
        have hxb := Lsolid_subset_Bsolid hx
        simp only [Bsolid, mem_ofPred_eq] at hxb
        simp only [dot3]
        have h0 : -(2 * |u 0|) ≤ u 0 * x 0 := by
          have : |u 0 * x 0| ≤ 2 * |u 0| := by
            rw [abs_mul, abs_of_nonneg hxb.1]; nlinarith [abs_nonneg (u 0)]
          linarith [neg_abs_le (u 0 * x 0)]
        have h1 : -(2 * |u 1|) ≤ u 1 * x 1 := by
          have : |u 1 * x 1| ≤ 2 * |u 1| := by
            rw [abs_mul, abs_of_nonneg hxb.2.2.1]; nlinarith [abs_nonneg (u 1)]
          linarith [neg_abs_le (u 1 * x 1)]
        have h2 : -|u 2| ≤ u 2 * x 2 := by
          have : |u 2 * x 2| ≤ |u 2| := by
            rw [abs_mul, abs_of_nonneg hxb.2.2.2.2.1]; nlinarith [abs_nonneg (u 2)]
          linarith [neg_abs_le (u 2 * x 2)]
        linarith
      have hn (a c : ℝ) (hc : 0 ≤ c) : a * (if 0 ≤ a then 0 else c) = min (c * a) 0 := by
        split_ifs with h
        · rw [mul_zero, min_eq_right (mul_nonneg hc h)]
        · rw [min_eq_left (mul_nonpos_of_nonneg_of_nonpos hc (le_of_not_ge h)), mul_comm]
      have hB1 : sInf { dot3 u x | x ∈ Lsolid } ≤ min (u 0) 0 + min (2 * u 1) 0 + min (u 2) 0 := by
        apply csInf_le hbdd
        refine ⟨![if 0 ≤ u 0 then 0 else 1, if 0 ≤ u 1 then 0 else 2, if 0 ≤ u 2 then 0 else 1],
          ?_, ?_⟩
        · simp only [Lsolid, mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
          split_ifs <;> norm_num
        · simp only [dot3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
          rw [hn _ 1 (by norm_num), hn _ 2 (by norm_num), hn _ 1 (by norm_num), one_mul, one_mul]
      have hB2 : sInf { dot3 u x | x ∈ Lsolid } ≤ min (2 * u 0) 0 + min (u 1) 0 + min (u 2) 0 := by
        apply csInf_le hbdd
        refine ⟨![if 0 ≤ u 0 then 0 else 2, if 0 ≤ u 1 then 0 else 1, if 0 ≤ u 2 then 0 else 1],
          ?_, ?_⟩
        · simp only [Lsolid, mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
          split_ifs <;> norm_num
        · simp only [dot3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
          rw [hn _ 2 (by norm_num), hn _ 1 (by norm_num), hn _ 1 (by norm_num), one_mul, one_mul]
      rcases le_total (min (u 0) 0 + min (2 * u 1) 0) (min (2 * u 0) 0 + min (u 1) 0) with h | h
      · rw [min_eq_left h]; exact hB1
      · rw [min_eq_right h]; exact hB2
    · apply le_csInf
      · exact ⟨0, 0, by simp [Lsolid], by simp [dot3]⟩
      · rintro _ ⟨x, hx, rfl⟩
        simp only [Lsolid, mem_ofPred_eq] at hx
        simp only [dot3]
        have h2 : min (u 2) 0 ≤ u 2 * x 2 := by
          rcases le_total (u 2) 0 with h | h
          · exact (min_le_left _ _).trans (by nlinarith)
          · exact (min_le_right _ _).trans (mul_nonneg h hx.2.2.2.2.1)
        rcases hx.2.2.2.2.2.2 with hx0 | hx1
        · have h0 : min (u 0) 0 ≤ u 0 * x 0 := by
            rcases le_total (u 0) 0 with h | h
            · exact (min_le_left _ _).trans (by nlinarith)
            · exact (min_le_right _ _).trans (mul_nonneg h hx.1)
          have h1 : min (2 * u 1) 0 ≤ u 1 * x 1 := by
            rcases le_total (u 1) 0 with h | h
            · exact (min_le_left _ _).trans (by nlinarith)
            · exact (min_le_right _ _).trans (mul_nonneg h hx.2.2.1)
          linarith [min_le_left (min (u 0) 0 + min (2 * u 1) 0) (min (2 * u 0) 0 + min (u 1) 0)]
        · have h0 : min (2 * u 0) 0 ≤ u 0 * x 0 := by
            rcases le_total (u 0) 0 with h | h
            · exact (min_le_left _ _).trans (by nlinarith)
            · exact (min_le_right _ _).trans (mul_nonneg h hx.1)
          have h1 : min (u 1) 0 ≤ u 1 * x 1 := by
            rcases le_total (u 1) 0 with h | h
            · exact (min_le_left _ _).trans (by nlinarith)
            · exact (min_le_right _ _).trans (mul_nonneg h hx.2.2.1)
          linarith [min_le_right (min (u 0) 0 + min (2 * u 1) 0) (min (2 * u 0) 0 + min (u 1) 0)]
  rw [caliperWidth, hsup, hinf]

private lemma caliperWidth_Lsolid_le_Bsolid (u : Fin 3 → ℝ) :
    caliperWidth Lsolid u ≤ caliperWidth Bsolid u := by
  rw [caliperWidth_Lsolid_formula, caliperWidth_Bsolid]
  have habs (t : ℝ) : max t 0 - min t 0 = |t| := by
    rcases le_total t 0 with h | h <;> simp [abs_of_nonneg, abs_of_nonpos, h]
  have h0 := habs (2 * u 0)
  have h1 := habs (2 * u 1)
  have h2 := habs (u 2)
  rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at h0 h1
  have hm_le (t : ℝ) : max t 0 ≤ max (2 * t) 0 := by
    rcases le_total t 0 with h | h
    · rw [max_eq_right h]; exact le_max_right _ _
    · exact max_le_max (by linarith) le_rfl
  have hn_le (t : ℝ) : min (2 * t) 0 ≤ min t 0 := by
    rcases le_total t 0 with h | h
    · exact min_le_min (by linarith) le_rfl
    · rw [min_eq_right h]; exact min_le_right _ _
  have hm0 := hm_le (u 0)
  have hm1 := hm_le (u 1)
  have hn0 := hn_le (u 0)
  have hn1 := hn_le (u 1)
  have hmax : max (max (u 0) 0 + max (2 * u 1) 0) (max (2 * u 0) 0 + max (u 1) 0) ≤
      max (2 * u 0) 0 + max (2 * u 1) 0 := max_le (by linarith) (by linarith)
  have hmin : min (2 * u 0) 0 + min (2 * u 1) 0 ≤
      min (min (u 0) 0 + min (2 * u 1) 0) (min (2 * u 0) 0 + min (u 1) 0) :=
    le_min (by linarith) (by linarith)
  linarith

lemma avgCaliperDiameter_Bsolid : avgCaliperDiameter Bsolid = 5 / 2 := by
  have hint_sin_sq : ∫ θ in (0 : ℝ)..Real.pi, Real.sin θ ^ 2 = Real.pi / 2 := by
    have hd : ∀ θ ∈ uIcc (0 : ℝ) Real.pi,
        HasDerivAt (fun t => (t - Real.sin t * Real.cos t) / 2) (Real.sin θ ^ 2) θ := by
      intro θ _
      have h1 := ((hasDerivAt_id θ).sub ((Real.hasDerivAt_sin θ).mul (Real.hasDerivAt_cos θ))).div_const 2
      refine h1.congr_deriv ?_
      have hsc := Real.sin_sq_add_cos_sq θ
      ring_nf at hsc ⊢
      linarith
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((Real.continuous_sin.pow 2).intervalIntegrable _ _)]
    simp [Real.sin_zero, Real.sin_pi]
  have hint_abs_cos_sin : ∫ θ in (0 : ℝ)..Real.pi, |Real.cos θ| * Real.sin θ = 1 := by
    have h1 : ∫ θ in (0 : ℝ)..(Real.pi / 2), |Real.cos θ| * Real.sin θ = 1 / 2 := by
      have hcon : EqOn (fun θ => |Real.cos θ| * Real.sin θ) (fun θ => Real.cos θ * Real.sin θ)
          (uIcc 0 (Real.pi / 2)) := by
        intro θ hθ
        dsimp only
        rw [uIcc_of_le (by positivity)] at hθ
        rw [abs_of_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩)]
      rw [intervalIntegral.integral_congr hcon]
      have hd : ∀ θ ∈ uIcc (0 : ℝ) (Real.pi / 2),
          HasDerivAt (fun t => (-Real.cos ^ 2) t / 2) (Real.cos θ * Real.sin θ) θ := by
        intro θ _
        exact ((((Real.hasDerivAt_cos θ).pow 2).neg).div_const 2).congr_deriv (by ring)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        (Continuous.intervalIntegrable (by fun_prop) _ _)]
      norm_num [Real.cos_pi_div_two, Real.cos_zero]
    have h2 : ∫ θ in (Real.pi / 2)..Real.pi, |Real.cos θ| * Real.sin θ = 1 / 2 := by
      have hcon : EqOn (fun θ => |Real.cos θ| * Real.sin θ) (fun θ => -(Real.cos θ * Real.sin θ))
          (uIcc (Real.pi / 2) Real.pi) := by
        intro θ hθ
        dsimp only
        rw [uIcc_of_le (by linarith [Real.pi_pos])] at hθ
        have hcos : Real.cos θ ≤ 0 := by
          have := Real.sin_nonneg_of_mem_Icc (x := θ - Real.pi / 2)
            ⟨by linarith [hθ.1], by linarith [hθ.2, Real.pi_pos]⟩
          rw [Real.sin_sub_pi_div_two] at this
          linarith
        rw [abs_of_nonpos hcos]
        ring
      rw [intervalIntegral.integral_congr hcon]
      have hd : ∀ θ ∈ uIcc (Real.pi / 2) Real.pi,
          HasDerivAt (fun t => (Real.cos ^ 2) t / 2) (-(Real.cos θ * Real.sin θ)) θ := by
        intro θ _
        exact (((Real.hasDerivAt_cos θ).pow 2).div_const 2).congr_deriv (by ring)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        (Continuous.intervalIntegrable (by fun_prop) _ _)]
      norm_num [Real.cos_pi_div_two, Real.cos_pi]
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (Continuous.intervalIntegrable (by fun_prop) 0 (Real.pi / 2))
      (Continuous.intervalIntegrable (by fun_prop) (Real.pi / 2) Real.pi),
      h1, h2]
    norm_num
  have hint_abs_cos : ∫ φ in (0 : ℝ)..(2 * Real.pi), |Real.cos φ| = 4 := by
    have ha : ∫ φ in (0 : ℝ)..(Real.pi / 2), |Real.cos φ| = 1 := by
      have hcon : EqOn (fun φ => |Real.cos φ|) Real.cos (uIcc 0 (Real.pi / 2)) := fun φ hφ => by
        rw [uIcc_of_le (by positivity)] at hφ
        exact abs_of_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith [hφ.1, Real.pi_pos], hφ.2⟩)
      rw [intervalIntegral.integral_congr hcon,
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun φ _ => Real.hasDerivAt_sin φ)
          (Real.continuous_cos.intervalIntegrable _ _)]
      simp [Real.sin_pi_div_two, Real.sin_zero]
    have hb : ∫ φ in (Real.pi / 2)..(3 * Real.pi / 2), |Real.cos φ| = 2 := by
      have hcon : EqOn (fun φ => |Real.cos φ|) (fun φ => -Real.cos φ)
          (uIcc (Real.pi / 2) (3 * Real.pi / 2)) := fun φ hφ => by
        rw [uIcc_of_le (by linarith [Real.pi_pos])] at hφ
        have hcos : Real.cos φ ≤ 0 := by
          have := Real.cos_nonneg_of_mem_Icc (x := φ - Real.pi)
            ⟨by linarith [hφ.1], by linarith [hφ.2]⟩
          rw [Real.cos_sub_pi] at this
          linarith
        exact abs_of_nonpos hcos
      rw [intervalIntegral.integral_congr hcon,
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun φ _ => (Real.hasDerivAt_sin φ).neg)
          (Real.continuous_cos.neg.intervalIntegrable _ _)]
      have h3 : Real.sin (3 * Real.pi / 2) = -1 := by
        have := Real.sin_sub_pi (3 * Real.pi / 2)
        have hpi2 : 3 * Real.pi / 2 - Real.pi = Real.pi / 2 := by ring
        rw [hpi2, Real.sin_pi_div_two] at this
        linarith
      simp only [Pi.neg_apply, h3, Real.sin_pi_div_two]
      norm_num
    have hc : ∫ φ in (3 * Real.pi / 2)..(2 * Real.pi), |Real.cos φ| = 1 := by
      have hcon : EqOn (fun φ => |Real.cos φ|) Real.cos (uIcc (3 * Real.pi / 2) (2 * Real.pi)) :=
        fun φ hφ => by
        rw [uIcc_of_le (by linarith [Real.pi_pos])] at hφ
        have hcos : 0 ≤ Real.cos φ := by
          have := Real.cos_nonneg_of_mem_Icc (x := φ - 2 * Real.pi)
            ⟨by linarith [hφ.1], by linarith [hφ.2, Real.pi_pos]⟩
          simpa [Real.cos_sub_two_pi] using this
        exact abs_of_nonneg hcos
      rw [intervalIntegral.integral_congr hcon,
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun φ _ => Real.hasDerivAt_sin φ)
          (Real.continuous_cos.intervalIntegrable _ _)]
      have h3 : Real.sin (3 * Real.pi / 2) = -1 := by
        have := Real.sin_sub_pi (3 * Real.pi / 2)
        have hpi2 : 3 * Real.pi / 2 - Real.pi = Real.pi / 2 := by ring
        rw [hpi2, Real.sin_pi_div_two] at this
        linarith
      rw [Real.sin_two_pi, h3]
      norm_num
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (Real.continuous_cos.abs.intervalIntegrable 0 (3 * Real.pi / 2))
      (Real.continuous_cos.abs.intervalIntegrable (3 * Real.pi / 2) (2 * Real.pi)),
      ← intervalIntegral.integral_add_adjacent_intervals
      (Real.continuous_cos.abs.intervalIntegrable 0 (Real.pi / 2))
      (Real.continuous_cos.abs.intervalIntegrable (Real.pi / 2) (3 * Real.pi / 2)),
      ha, hb, hc]
    norm_num
  have hint_abs_sin : ∫ φ in (0 : ℝ)..(2 * Real.pi), |Real.sin φ| = 4 := by
    have ha : ∫ φ in (0 : ℝ)..Real.pi, |Real.sin φ| = 2 := by
      have hcon : EqOn (fun φ => |Real.sin φ|) Real.sin (uIcc 0 Real.pi) := fun φ hφ => by
        rw [uIcc_of_le Real.pi_pos.le] at hφ
        exact abs_of_nonneg (Real.sin_nonneg_of_mem_Icc ⟨hφ.1, hφ.2⟩)
      rw [intervalIntegral.integral_congr hcon,
        intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun φ _ => ((Real.hasDerivAt_cos φ).neg).congr_deriv (neg_neg _))
          (Continuous.intervalIntegrable (by fun_prop) _ _)]
      simp [Real.cos_pi, Real.cos_zero]
      norm_num
    have hb : ∫ φ in Real.pi..(2 * Real.pi), |Real.sin φ| = 2 := by
      have hcon : EqOn (fun φ => |Real.sin φ|) (fun φ => -Real.sin φ) (uIcc Real.pi (2 * Real.pi)) :=
        fun φ hφ => by
        rw [uIcc_of_le (by linarith [Real.pi_pos])] at hφ
        have hsin : Real.sin φ ≤ 0 := by
          have := Real.sin_nonneg_of_mem_Icc (x := φ - Real.pi) ⟨by linarith [hφ.1], by linarith [hφ.2]⟩
          rw [Real.sin_sub_pi] at this
          linarith
        exact abs_of_nonpos hsin
      rw [intervalIntegral.integral_congr hcon,
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun φ _ => Real.hasDerivAt_cos φ)
          (Real.continuous_sin.neg.intervalIntegrable _ _)]
      simp [Real.cos_two_pi, Real.cos_pi]
      norm_num
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (Real.continuous_sin.abs.intervalIntegrable 0 Real.pi)
      (Real.continuous_sin.abs.intervalIntegrable Real.pi (2 * Real.pi)),
      ha, hb]
    norm_num
  have hinner : ∀ θ ∈ uIcc (0 : ℝ) Real.pi,
      (∫ φ in (0 : ℝ)..(2 * Real.pi),
        caliperWidth Bsolid ![Real.cos φ * Real.sin θ, Real.sin φ * Real.sin θ, Real.cos θ] *
          Real.sin θ) =
      (8 * Real.sin θ ^ 2 + 8 * Real.sin θ ^ 2 + 2 * Real.pi * (|Real.cos θ| * Real.sin θ)) := by
    intro θ hθ
    rw [uIcc_of_le Real.pi_pos.le] at hθ
    have hs_nonneg : 0 ≤ Real.sin θ := Real.sin_nonneg_of_mem_Icc hθ
    have hcon : ∀ φ : ℝ,
        caliperWidth Bsolid ![Real.cos φ * Real.sin θ, Real.sin φ * Real.sin θ, Real.cos θ] *
          Real.sin θ =
        (2 * Real.sin θ ^ 2) * |Real.cos φ| + (2 * Real.sin θ ^ 2) * |Real.sin φ| +
          |Real.cos θ| * Real.sin θ := by
      intro φ
      rw [caliperWidth_Bsolid]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, abs_mul,
        abs_of_nonneg hs_nonneg]
      ring
    simp_rw [hcon]
    have i1 : IntervalIntegrable (fun φ => (2 * Real.sin θ ^ 2) * |Real.cos φ|) volume 0 (2 * Real.pi) :=
      (continuous_const.mul Real.continuous_cos.abs).intervalIntegrable _ _
    have i2 : IntervalIntegrable (fun φ => (2 * Real.sin θ ^ 2) * |Real.sin φ|) volume 0 (2 * Real.pi) :=
      (continuous_const.mul Real.continuous_sin.abs).intervalIntegrable _ _
    have i3 : IntervalIntegrable (fun _ : ℝ => |Real.cos θ| * Real.sin θ) volume 0 (2 * Real.pi) :=
      continuous_const.intervalIntegrable _ _
    rw [intervalIntegral.integral_add (i1.add i2) i3, intervalIntegral.integral_add i1 i2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const, hint_abs_cos, hint_abs_sin]
    simp only [sub_zero, smul_eq_mul]
    ring
  rw [avgCaliperDiameter, intervalIntegral.integral_congr hinner]
  have j1 : IntervalIntegrable (fun θ => 8 * Real.sin θ ^ 2) volume 0 Real.pi :=
    (continuous_const.mul (Real.continuous_sin.pow 2)).intervalIntegrable _ _
  have j2 : IntervalIntegrable (fun θ => 2 * Real.pi * (|Real.cos θ| * Real.sin θ)) volume 0 Real.pi :=
    (continuous_const.mul (Real.continuous_cos.abs.mul Real.continuous_sin)).intervalIntegrable _ _
  rw [intervalIntegral.integral_add (j1.add j1) j2, intervalIntegral.integral_add j1 j1,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    hint_sin_sq, hint_abs_cos_sin]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp
  ring

private noncomputable def fL (θ φ : ℝ) : ℝ :=
  ((max (max (Real.cos φ * Real.sin θ) 0 + max (2 * (Real.sin φ * Real.sin θ)) 0)
      (max (2 * (Real.cos φ * Real.sin θ)) 0 + max (Real.sin φ * Real.sin θ) 0) +
      max (Real.cos θ) 0) -
    (min (min (Real.cos φ * Real.sin θ) 0 + min (2 * (Real.sin φ * Real.sin θ)) 0)
      (min (2 * (Real.cos φ * Real.sin θ)) 0 + min (Real.sin φ * Real.sin θ) 0) +
      min (Real.cos θ) 0)) * Real.sin θ

private noncomputable def fB (θ φ : ℝ) : ℝ :=
  (2 * |Real.cos φ * Real.sin θ| + 2 * |Real.sin φ * Real.sin θ| + |Real.cos θ|) * Real.sin θ

private lemma fL_cont : Continuous (Function.uncurry fL) := by
  have h0 : Continuous (fun p : ℝ × ℝ => Real.cos p.2 * Real.sin p.1) :=
    (Real.continuous_cos.comp continuous_snd).mul (Real.continuous_sin.comp continuous_fst)
  have h1 : Continuous (fun p : ℝ × ℝ => Real.sin p.2 * Real.sin p.1) :=
    (Real.continuous_sin.comp continuous_snd).mul (Real.continuous_sin.comp continuous_fst)
  have h2 : Continuous (fun p : ℝ × ℝ => Real.cos p.1) := Real.continuous_cos.comp continuous_fst
  have hc0 : Continuous (fun _ : ℝ × ℝ => (0 : ℝ)) := continuous_const
  have hc2 : Continuous (fun _ : ℝ × ℝ => (2 : ℝ)) := continuous_const
  have hsub := (((((h0.max hc0).add ((hc2.mul h1).max hc0)).max
          (((hc2.mul h0).max hc0).add (h1.max hc0))).add
        (h2.max hc0)).sub
      ((((h0.min hc0).add ((hc2.mul h1).min hc0)).min
          (((hc2.mul h0).min hc0).add (h1.min hc0))).add
        (h2.min hc0))).mul (Real.continuous_sin.comp continuous_fst)
  convert hsub using 1
  funext ⟨θ, φ⟩
  rfl

private lemma fB_cont : Continuous (Function.uncurry fB) := by
  have h0 : Continuous (fun p : ℝ × ℝ => Real.cos p.2 * Real.sin p.1) :=
    (Real.continuous_cos.comp continuous_snd).mul (Real.continuous_sin.comp continuous_fst)
  have h1 : Continuous (fun p : ℝ × ℝ => Real.sin p.2 * Real.sin p.1) :=
    (Real.continuous_sin.comp continuous_snd).mul (Real.continuous_sin.comp continuous_fst)
  have h2 : Continuous (fun p : ℝ × ℝ => Real.cos p.1) := Real.continuous_cos.comp continuous_fst
  have hc2 : Continuous (fun _ : ℝ × ℝ => (2 : ℝ)) := continuous_const
  have hsub := (((hc2.mul h0.abs).add (hc2.mul h1.abs)).add h2.abs).mul
      (Real.continuous_sin.comp continuous_fst)
  convert hsub using 1
  funext ⟨θ, φ⟩
  rfl

private lemma f_bound (θ φ : ℝ) : |fL θ φ| ≤ 5 ∧ |fB θ φ| ≤ 5 := by
  have hc1 := Real.abs_cos_le_one φ
  have hs1 := Real.abs_sin_le_one φ
  have hs2 := Real.abs_sin_le_one θ
  have hc2 := Real.abs_cos_le_one θ
  have h01 : |Real.cos φ * Real.sin θ| ≤ 1 := by
    rw [abs_mul]; exact mul_le_one₀ hc1 (abs_nonneg _) hs2
  have h11 : |Real.sin φ * Real.sin θ| ≤ 1 := by
    rw [abs_mul]; exact mul_le_one₀ hs1 (abs_nonneg _) hs2
  have hB_le : 2 * |Real.cos φ * Real.sin θ| + 2 * |Real.sin φ * Real.sin θ| + |Real.cos θ| ≤ 5 := by
    linarith
  have hB_nn : 0 ≤ 2 * |Real.cos φ * Real.sin θ| + 2 * |Real.sin φ * Real.sin θ| + |Real.cos θ| := by
    positivity
  have hL_nn : 0 ≤
      (max (max (Real.cos φ * Real.sin θ) 0 + max (2 * (Real.sin φ * Real.sin θ)) 0)
        (max (2 * (Real.cos φ * Real.sin θ)) 0 + max (Real.sin φ * Real.sin θ) 0) +
        max (Real.cos θ) 0) -
      (min (min (Real.cos φ * Real.sin θ) 0 + min (2 * (Real.sin φ * Real.sin θ)) 0)
        (min (2 * (Real.cos φ * Real.sin θ)) 0 + min (Real.sin φ * Real.sin θ) 0) +
        min (Real.cos θ) 0) := by
    have h0 : 0 ≤ max (max (Real.cos φ * Real.sin θ) 0 + max (2 * (Real.sin φ * Real.sin θ)) 0)
        (max (2 * (Real.cos φ * Real.sin θ)) 0 + max (Real.sin φ * Real.sin θ) 0) :=
      le_trans (add_nonneg (le_max_right _ _) (le_max_right _ _)) (le_max_left _ _)
    have h1 : min (min (Real.cos φ * Real.sin θ) 0 + min (2 * (Real.sin φ * Real.sin θ)) 0)
        (min (2 * (Real.cos φ * Real.sin θ)) 0 + min (Real.sin φ * Real.sin θ) 0) ≤ 0 :=
      le_trans (min_le_left _ _) (add_nonpos (min_le_right _ _) (min_le_right _ _))
    linarith [le_max_right (Real.cos θ) 0, min_le_right (Real.cos θ) 0]
  have hL_le : (max (max (Real.cos φ * Real.sin θ) 0 + max (2 * (Real.sin φ * Real.sin θ)) 0)
        (max (2 * (Real.cos φ * Real.sin θ)) 0 + max (Real.sin φ * Real.sin θ) 0) +
        max (Real.cos θ) 0) -
      (min (min (Real.cos φ * Real.sin θ) 0 + min (2 * (Real.sin φ * Real.sin θ)) 0)
        (min (2 * (Real.cos φ * Real.sin θ)) 0 + min (Real.sin φ * Real.sin θ) 0) +
        min (Real.cos θ) 0) ≤ 5 := by
    have h := caliperWidth_Lsolid_le_Bsolid ![Real.cos φ * Real.sin θ, Real.sin φ * Real.sin θ, Real.cos θ]
    rw [caliperWidth_Lsolid_formula, caliperWidth_Bsolid] at h
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h
    linarith
  simp only [fL, fB]
  rw [abs_mul, abs_mul, abs_of_nonneg hL_nn, abs_of_nonneg hB_nn]
  exact ⟨(mul_le_of_le_one_right (by positivity) hs2).trans hL_le,
    (mul_le_of_le_one_right (by positivity) hs2).trans hB_le⟩

private noncomputable def gL (θ : ℝ) : ℝ := ∫ φ in (0 : ℝ)..(2 * Real.pi), fL θ φ

private noncomputable def gB (θ : ℝ) : ℝ := ∫ φ in (0 : ℝ)..(2 * Real.pi), fB θ φ

private lemma fL_cont_theta (φ : ℝ) : Continuous (fun θ => fL θ φ) := by
  have h0 : Continuous (fun θ => Real.cos φ * Real.sin θ) :=
    continuous_const.mul Real.continuous_sin
  have h1 : Continuous (fun θ => Real.sin φ * Real.sin θ) :=
    continuous_const.mul Real.continuous_sin
  have hc0 : Continuous (fun _ : ℝ => (0 : ℝ)) := continuous_const
  have hc2 : Continuous (fun _ : ℝ => (2 : ℝ)) := continuous_const
  have hsub := (((((h0.max hc0).add ((hc2.mul h1).max hc0)).max
          (((hc2.mul h0).max hc0).add (h1.max hc0))).add
        (Real.continuous_cos.max hc0)).sub
      ((((h0.min hc0).add ((hc2.mul h1).min hc0)).min
          (((hc2.mul h0).min hc0).add (h1.min hc0))).add
        (Real.continuous_cos.min hc0))).mul Real.continuous_sin
  convert hsub using 1
  funext θ
  rfl

private lemma fB_cont_theta (φ : ℝ) : Continuous (fun θ => fB θ φ) := by
  have h0 : Continuous (fun θ => Real.cos φ * Real.sin θ) :=
    continuous_const.mul Real.continuous_sin
  have h1 : Continuous (fun θ => Real.sin φ * Real.sin θ) :=
    continuous_const.mul Real.continuous_sin
  have hc2 : Continuous (fun _ : ℝ => (2 : ℝ)) := continuous_const
  have hsub := (((hc2.mul h0.abs).add (hc2.mul h1.abs)).add Real.continuous_cos.abs).mul
      Real.continuous_sin
  convert hsub using 1
  funext θ
  rfl

private lemma fL_cont_phi (θ : ℝ) : Continuous (fun φ => fL θ φ) := by
  have h0 : Continuous (fun φ => Real.cos φ * Real.sin θ) :=
    Real.continuous_cos.mul continuous_const
  have h1 : Continuous (fun φ => Real.sin φ * Real.sin θ) :=
    Real.continuous_sin.mul continuous_const
  have hc0 : Continuous (fun _ : ℝ => (0 : ℝ)) := continuous_const
  have hc2 : Continuous (fun _ : ℝ => (2 : ℝ)) := continuous_const
  have hc_cos : Continuous (fun _ : ℝ => Real.cos θ) := continuous_const
  have hc_sin : Continuous (fun _ : ℝ => Real.sin θ) := continuous_const
  have hsub := (((((h0.max hc0).add ((hc2.mul h1).max hc0)).max
          (((hc2.mul h0).max hc0).add (h1.max hc0))).add
        (hc_cos.max hc0)).sub
      ((((h0.min hc0).add ((hc2.mul h1).min hc0)).min
          (((hc2.mul h0).min hc0).add (h1.min hc0))).add
        (hc_cos.min hc0))).mul hc_sin
  convert hsub using 1
  funext φ
  rfl

private lemma fB_cont_phi (θ : ℝ) : Continuous (fun φ => fB θ φ) := by
  have h0 : Continuous (fun φ => Real.cos φ * Real.sin θ) :=
    Real.continuous_cos.mul continuous_const
  have h1 : Continuous (fun φ => Real.sin φ * Real.sin θ) :=
    Real.continuous_sin.mul continuous_const
  have hc2 : Continuous (fun _ : ℝ => (2 : ℝ)) := continuous_const
  have hc_cos : Continuous (fun _ : ℝ => Real.cos θ) := continuous_const
  have hc_sin : Continuous (fun _ : ℝ => Real.sin θ) := continuous_const
  have hsub := (((hc2.mul h0.abs).add (hc2.mul h1.abs)).add hc_cos.abs).mul hc_sin
  convert hsub using 1
  funext φ
  rfl

private lemma gL_cont : Continuous gL := by
  change Continuous (fun θ => ∫ φ in (0 : ℝ)..(2 * Real.pi), fL θ φ)
  refine intervalIntegral.continuous_of_dominated_interval
    (F := fL) (bound := fun _ => (5 : ℝ)) (a := 0) (b := 2 * Real.pi)
    (fun θ => (fL_cont_phi θ).aestronglyMeasurable)
    (fun θ => Filter.Eventually.of_forall fun φ _ => by
      rw [Real.norm_eq_abs]; exact (f_bound θ φ).1)
    ((continuous_const : Continuous fun _ : ℝ => (5 : ℝ)).intervalIntegrable 0 (2 * Real.pi))
    (Filter.Eventually.of_forall fun φ _ => fL_cont_theta φ)

private lemma gB_cont : Continuous gB := by
  change Continuous (fun θ => ∫ φ in (0 : ℝ)..(2 * Real.pi), fB θ φ)
  refine intervalIntegral.continuous_of_dominated_interval
    (F := fB) (bound := fun _ => (5 : ℝ)) (a := 0) (b := 2 * Real.pi)
    (fun θ => (fB_cont_phi θ).aestronglyMeasurable)
    (fun θ => Filter.Eventually.of_forall fun φ _ => by
      rw [Real.norm_eq_abs]; exact (f_bound θ φ).2)
    ((continuous_const : Continuous fun _ : ℝ => (5 : ℝ)).intervalIntegrable 0 (2 * Real.pi))
    (Filter.Eventually.of_forall fun φ _ => fB_cont_theta φ)

lemma avgCaliperDiameter_Lsolid_lt :
    avgCaliperDiameter Lsolid < avgCaliperDiameter Bsolid := by
  have hfL_eq : ∀ θ φ,
      caliperWidth Lsolid ![Real.cos φ * Real.sin θ, Real.sin φ * Real.sin θ, Real.cos θ] *
        Real.sin θ = fL θ φ := by
    intro θ φ
    simp only [fL, caliperWidth_Lsolid_formula, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
  have hfB_eq : ∀ θ φ,
      caliperWidth Bsolid ![Real.cos φ * Real.sin θ, Real.sin φ * Real.sin θ, Real.cos θ] *
        Real.sin θ = fB θ φ := by
    intro θ φ
    simp only [fB, caliperWidth_Bsolid, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have hf_le : ∀ θ φ, 0 ≤ Real.sin θ → fL θ φ ≤ fB θ φ := by
    intro θ φ hs
    rw [← hfL_eq, ← hfB_eq]
    exact mul_le_mul_of_nonneg_right (caliperWidth_Lsolid_le_Bsolid _) hs
  have houter_le : ∀ θ ∈ Ioc (0 : ℝ) Real.pi, gL θ ≤ gB θ := by
    intro θ hθ
    have hs : 0 ≤ Real.sin θ := Real.sin_nonneg_of_mem_Icc ⟨hθ.1.le, hθ.2⟩
    exact intervalIntegral.integral_mono_on (by linarith [Real.pi_pos])
      ((fL_cont_phi θ).intervalIntegrable _ _)
      ((fB_cont_phi θ).intervalIntegrable _ _)
      fun φ _ => hf_le θ φ hs
  have hpi4_lt : gL (Real.pi / 4) < gB (Real.pi / 4) := by
    have hs4 : 0 < Real.sin (Real.pi / 4) := by
      rw [Real.sin_pi_div_four]; positivity
    refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
      (by linarith [Real.pi_pos])
      (fL_cont_phi (Real.pi / 4)).continuousOn
      (fB_cont_phi (Real.pi / 4)).continuousOn
      (fun φ _ => hf_le (Real.pi / 4) φ hs4.le)
      ⟨Real.pi / 4, ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, ?_⟩
    simp only [fL, fB]
    apply mul_lt_mul_of_pos_right _ hs4
    simp only [Real.cos_pi_div_four, Real.sin_pi_div_four]
    have hsq : √2 / 2 * (√2 / 2) = 1 / 2 := by
      have : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
      linarith
    have hpos : 0 < √2 / 2 := by positivity
    have h12 : (0 : ℝ) ≤ 1 / 2 := by norm_num
    have h1 : (0 : ℝ) ≤ 2 * (1 / 2) := by norm_num
    rw [hsq, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_of_pos hpos,
      max_eq_left h12, max_eq_left h1, min_eq_right h12, min_eq_right h1,
      max_eq_left hpos.le, min_eq_right hpos.le]
    norm_num
  have hint_lt : (∫ θ in (0 : ℝ)..Real.pi, gL θ) < ∫ θ in (0 : ℝ)..Real.pi, gB θ :=
    intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
      Real.pi_pos gL_cont.continuousOn gB_cont.continuousOn houter_le
      ⟨Real.pi / 4, ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, hpi4_lt⟩
  have hconL : ∀ θ, (∫ φ in (0 : ℝ)..(2 * Real.pi),
      caliperWidth Lsolid ![Real.cos φ * Real.sin θ, Real.sin φ * Real.sin θ, Real.cos θ] *
        Real.sin θ) = gL θ :=
    fun θ => intervalIntegral.integral_congr fun φ _ => hfL_eq θ φ
  have hconB : ∀ θ, (∫ φ in (0 : ℝ)..(2 * Real.pi),
      caliperWidth Bsolid ![Real.cos φ * Real.sin θ, Real.sin φ * Real.sin θ, Real.cos θ] *
        Real.sin θ) = gB θ :=
    fun θ => intervalIntegral.integral_congr fun φ _ => hfB_eq θ φ
  rw [avgCaliperDiameter, avgCaliperDiameter]
  simp_rw [hconL, hconB]
  exact mul_lt_mul_of_pos_left hint_lt (by positivity)

end MO306404Proof

theorem OMA.solution : type_of% @OMA.S_mo_306404.main := by
  refine ⟨MO306404Proof.Lpoly, MO306404Proof.Lsolid_not_convex, ?_⟩
  rw [MO306404Proof.Lpoly_edgeFormula]
  exact ne_of_lt (MO306404Proof.avgCaliperDiameter_Lsolid_lt.trans_eq
    MO306404Proof.avgCaliperDiameter_Bsolid)
