import OMAStatements.S_mo_153545

namespace MO153545Proof

open OMA.S_mo_153545 MeasureTheory Filter Finset

private lemma uniformMeasure_isProbability {a b : ℝ} (hab : a < b) :
    IsProbabilityMeasure (uniformMeasure a b) := by
  constructor
  unfold uniformMeasure
  rw [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply MeasurableSet.univ,
    Set.univ_inter, Real.volume_Icc, ← ENNReal.ofReal_mul (by positivity)]
  rw [inv_mul_cancel₀ (sub_ne_zero.mpr hab.ne'), ENNReal.ofReal_one]

private lemma uniformMeasure_Icc {a b : ℝ} (hab : a < b) :
    uniformMeasure a b (Set.Icc a b) = 1 := by
  unfold uniformMeasure
  rw [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply measurableSet_Icc,
    Set.inter_self, Real.volume_Icc, ← ENNReal.ofReal_mul (by positivity),
    inv_mul_cancel₀ (sub_ne_zero.mpr hab.ne'), ENNReal.ofReal_one]

private lemma matrixLaw_isProbability {n : ℕ} {a b : ℝ} (hab : a < b) :
    IsProbabilityMeasure (matrixLaw n a b) := by
  have := uniformMeasure_isProbability hab
  unfold matrixLaw
  infer_instance

private lemma det_continuous {n : ℕ} :
    Continuous (fun M : Fin n → Fin n → ℝ => Matrix.det (Matrix.of M)) := by
  have h : (fun M : Fin n → Fin n → ℝ => Matrix.det (Matrix.of M)) =
      fun M => ∑ σ : Equiv.Perm (Fin n),
        ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : Fin n, M (σ i) i := by
    ext M
    rw [Matrix.det_apply']
    rfl
  rw [h]
  refine continuous_finsetSum _ fun σ _ => continuous_const.mul ?_
  refine continuous_finsetProd _ fun i _ => ?_
  exact (continuous_apply i).comp (continuous_apply (σ i))

private lemma det_measurable {n : ℕ} :
    Measurable (fun M : Fin n → Fin n → ℝ => Matrix.det (Matrix.of M)) :=
  det_continuous.measurable

private lemma detLaw_isProbability {n : ℕ} {a b : ℝ} (hab : a < b) :
    IsProbabilityMeasure (detLaw n a b) := by
  have := matrixLaw_isProbability (n := n) hab
  unfold detLaw
  exact Measure.isProbabilityMeasure_map det_measurable.aemeasurable

private lemma matrixLaw_entryCube_eq_one {n : ℕ} {a b : ℝ} (hab : a < b) :
    matrixLaw n a b (entryCube n a b) = 1 := by
  have := uniformMeasure_isProbability hab
  have hcube : entryCube n a b =
      Set.pi Set.univ (fun _ : Fin n => Set.pi Set.univ (fun _ : Fin n => Set.Icc a b)) := by
    ext M
    simp only [entryCube, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_ofPred_eq]
  rw [hcube, matrixLaw, Measure.pi_pi]
  refine Finset.prod_eq_one fun _ _ => ?_
  rw [Measure.pi_pi]
  exact Finset.prod_eq_one fun _ _ => uniformMeasure_Icc hab

private lemma measurableSet_entryCube {n : ℕ} {a b : ℝ} :
    MeasurableSet (entryCube n a b) := by
  have hcube : entryCube n a b =
      Set.pi Set.univ (fun _ : Fin n => Set.pi Set.univ (fun _ : Fin n => Set.Icc a b)) := by
    ext M
    simp only [entryCube, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_ofPred_eq]
  rw [hcube]
  refine MeasurableSet.univ_pi fun _ => MeasurableSet.univ_pi fun _ => measurableSet_Icc

private lemma matrixLaw_ae_entryCube {n : ℕ} {a b : ℝ} (hab : a < b) :
    ∀ᵐ M ∂(matrixLaw n a b), M ∈ entryCube n a b := by
  have := matrixLaw_isProbability (n := n) hab
  rw [ae_iff]
  have h1 := matrixLaw_entryCube_eq_one (n := n) hab
  have hc : matrixLaw n a b (entryCube n a b)ᶜ = 0 := by
    rw [measure_compl measurableSet_entryCube (measure_ne_top _ _), h1, measure_univ, tsub_self]
  exact hc

private lemma uniformMeasure_ae_Icc {a b : ℝ} (hab : a < b) :
    ∀ᵐ x ∂(uniformMeasure a b), x ∈ Set.Icc a b := by
  have := uniformMeasure_isProbability hab
  rw [ae_iff]
  have hset : {x : ℝ | x ∉ Set.Icc a b} = (Set.Icc a b)ᶜ := rfl
  rw [hset, measure_compl measurableSet_Icc (measure_ne_top _ _), uniformMeasure_Icc hab,
    measure_univ, tsub_self]

private lemma det_entry_affine_le {n : ℕ} {a b : ℝ} (hab : a < b) (i j : Fin n)
    (M : Fin n → Fin n → ℝ) (hM : M ∈ entryCube n a b) :
    let Ma : Fin n → Fin n → ℝ := Function.update M i (Function.update (M i) j a)
    let Mb : Fin n → Fin n → ℝ := Function.update M i (Function.update (M i) j b)
    (Matrix.det (Matrix.of M) ≤ max (Matrix.det (Matrix.of Ma)) (Matrix.det (Matrix.of Mb))) ∧
    (min (Matrix.det (Matrix.of Ma)) (Matrix.det (Matrix.of Mb)) ≤ Matrix.det (Matrix.of M)) := by
  intro Ma Mb
  have hmem := hM i j
  let θ : ℝ := (M i j - a) / (b - a)
  have hθ0 : 0 ≤ θ := div_nonneg (sub_nonneg.mpr hmem.1) (sub_pos.mpr hab).le
  have hθ1 : θ ≤ 1 := by
    rw [div_le_one (sub_pos.mpr hab)]
    linarith [hmem.2]
  have hcomb : M i = (1 - θ) • Function.update (M i) j a + θ • Function.update (M i) j b := by
    ext k
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hk : k = j
    · subst hk
      simp only [Function.update_self]
      have hba : b - a ≠ 0 := (sub_pos.mpr hab).ne'
      dsimp [θ]
      field_simp
      ring
    · simp only [Function.update_of_ne hk]
      ring
  have hM_eq : Matrix.of M = (Matrix.of M).updateRow i
      ((1 - θ) • Function.update (M i) j a + θ • Function.update (M i) j b) := by
    ext r c
    by_cases hr : r = i
    · subst hr
      simp only [Matrix.of_apply, Matrix.updateRow_self]
      exact congrFun hcomb c
    · simp only [Matrix.of_apply, Matrix.updateRow_ne hr]
  have hdet : Matrix.det (Matrix.of M) =
      (1 - θ) * Matrix.det (Matrix.of Ma) + θ * Matrix.det (Matrix.of Mb) := by
    rw [hM_eq, Matrix.det_updateRow_add, Matrix.det_updateRow_smul, Matrix.det_updateRow_smul]
    rfl
  rw [hdet]
  constructor
  · calc (1 - θ) * Matrix.det (Matrix.of Ma) + θ * Matrix.det (Matrix.of Mb)
        ≤ (1 - θ) * max (Matrix.det (Matrix.of Ma)) (Matrix.det (Matrix.of Mb)) +
            θ * max (Matrix.det (Matrix.of Ma)) (Matrix.det (Matrix.of Mb)) :=
          add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) (sub_nonneg.mpr hθ1))
            (mul_le_mul_of_nonneg_left (le_max_right _ _) hθ0)
      _ = max (Matrix.det (Matrix.of Ma)) (Matrix.det (Matrix.of Mb)) := by ring
  · calc min (Matrix.det (Matrix.of Ma)) (Matrix.det (Matrix.of Mb))
        = (1 - θ) * min (Matrix.det (Matrix.of Ma)) (Matrix.det (Matrix.of Mb)) +
            θ * min (Matrix.det (Matrix.of Ma)) (Matrix.det (Matrix.of Mb)) := by ring
      _ ≤ (1 - θ) * Matrix.det (Matrix.of Ma) + θ * Matrix.det (Matrix.of Mb) :=
          add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) (sub_nonneg.mpr hθ1))
            (mul_le_mul_of_nonneg_left (min_le_right _ _) hθ0)

private lemma exists_vertex_ge_and_le {n : ℕ} {a b : ℝ} (hab : a < b) :
    (∀ M ∈ entryCube n a b, ∃ Mv ∈ vertexCube n a b,
      Matrix.det (Matrix.of M) ≤ Matrix.det (Matrix.of Mv)) ∧
    (∀ M ∈ entryCube n a b, ∃ Mv ∈ vertexCube n a b,
      Matrix.det (Matrix.of Mv) ≤ Matrix.det (Matrix.of M)) := by
  have hlist_max : ∀ (L : List (Fin n × Fin n)) (M : Fin n → Fin n → ℝ),
      M ∈ entryCube n a b →
      ∃ M' ∈ entryCube n a b,
        (∀ p ∈ L, M' p.1 p.2 = a ∨ M' p.1 p.2 = b) ∧
        (∀ q : Fin n × Fin n, q ∉ L → M' q.1 q.2 = M q.1 q.2) ∧
        Matrix.det (Matrix.of M) ≤ Matrix.det (Matrix.of M') := by
    intro L
    induction L with
    | nil =>
      intro M hM
      exact ⟨M, hM, by simp, by simp, le_rfl⟩
    | cons p rest ih =>
      intro M hM
      rcases p with ⟨i, j⟩
      have haff := (det_entry_affine_le hab i j M hM).1
      let Ma : Fin n → Fin n → ℝ := Function.update M i (Function.update (M i) j a)
      let Mb : Fin n → Fin n → ℝ := Function.update M i (Function.update (M i) j b)
      have ha_mem : Ma ∈ entryCube n a b := by
        intro r c
        by_cases hr : r = i
        · subst hr
          by_cases hc : c = j
          · subst hc; simp [Ma, hab.le]
          · simp [Ma, hc, hM r c]
        · simp [Ma, hr, hM r c]
      have hb_mem : Mb ∈ entryCube n a b := by
        intro r c
        by_cases hr : r = i
        · subst hr
          by_cases hc : c = j
          · subst hc; simp [Mb, hab.le]
          · simp [Mb, hc, hM r c]
        · simp [Mb, hr, hM r c]
      have hstep : ∃ M₁ ∈ entryCube n a b,
          (M₁ i j = a ∨ M₁ i j = b) ∧
          (∀ r c, (r, c) ≠ (i, j) → M₁ r c = M r c) ∧
          Matrix.det (Matrix.of M) ≤ Matrix.det (Matrix.of M₁) := by
        rcases le_total (Matrix.det (Matrix.of Ma)) (Matrix.det (Matrix.of Mb)) with hle | hle
        · refine ⟨Mb, hb_mem, Or.inr (by simp [Mb]), ?_, haff.trans_eq (max_eq_right hle)⟩
          intro r c hrc
          by_cases hr : r = i
          · subst hr
            have hc : c ≠ j := fun h => hrc (by subst h; rfl)
            simp [Mb, hc]
          · simp [Mb, hr]
        · refine ⟨Ma, ha_mem, Or.inl (by simp [Ma]), ?_, haff.trans_eq (max_eq_left hle)⟩
          intro r c hrc
          by_cases hr : r = i
          · subst hr
            have hc : c ≠ j := fun h => hrc (by subst h; rfl)
            simp [Ma, hc]
          · simp [Ma, hr]
      rcases hstep with ⟨M₁, hM₁, hM₁_ij, hM₁_eq, hdet₁⟩
      rcases ih M₁ hM₁ with ⟨M', hM', hM'_rest, hM'_out, hdet₂⟩
      refine ⟨M', hM', ?_, ?_, hdet₁.trans hdet₂⟩
      · intro q hq
        rw [List.mem_cons] at hq
        rcases hq with rfl | hq
        · by_cases hmem : (i, j) ∈ rest
          · exact hM'_rest (i, j) hmem
          · rw [hM'_out (i, j) hmem]
            exact hM₁_ij
        · exact hM'_rest q hq
      · intro q hq
        rw [List.mem_cons, not_or] at hq
        rw [hM'_out q hq.2, hM₁_eq q.1 q.2 hq.1]
  have hlist_min : ∀ (L : List (Fin n × Fin n)) (M : Fin n → Fin n → ℝ),
      M ∈ entryCube n a b →
      ∃ M' ∈ entryCube n a b,
        (∀ p ∈ L, M' p.1 p.2 = a ∨ M' p.1 p.2 = b) ∧
        (∀ q : Fin n × Fin n, q ∉ L → M' q.1 q.2 = M q.1 q.2) ∧
        Matrix.det (Matrix.of M') ≤ Matrix.det (Matrix.of M) := by
    intro L
    induction L with
    | nil =>
      intro M hM
      exact ⟨M, hM, by simp, by simp, le_rfl⟩
    | cons p rest ih =>
      intro M hM
      rcases p with ⟨i, j⟩
      have haff := (det_entry_affine_le hab i j M hM).2
      let Ma : Fin n → Fin n → ℝ := Function.update M i (Function.update (M i) j a)
      let Mb : Fin n → Fin n → ℝ := Function.update M i (Function.update (M i) j b)
      have ha_mem : Ma ∈ entryCube n a b := by
        intro r c
        by_cases hr : r = i
        · subst hr
          by_cases hc : c = j
          · subst hc; simp [Ma, hab.le]
          · simp [Ma, hc, hM r c]
        · simp [Ma, hr, hM r c]
      have hb_mem : Mb ∈ entryCube n a b := by
        intro r c
        by_cases hr : r = i
        · subst hr
          by_cases hc : c = j
          · subst hc; simp [Mb, hab.le]
          · simp [Mb, hc, hM r c]
        · simp [Mb, hr, hM r c]
      have hstep : ∃ M₁ ∈ entryCube n a b,
          (M₁ i j = a ∨ M₁ i j = b) ∧
          (∀ r c, (r, c) ≠ (i, j) → M₁ r c = M r c) ∧
          Matrix.det (Matrix.of M₁) ≤ Matrix.det (Matrix.of M) := by
        rcases le_total (Matrix.det (Matrix.of Ma)) (Matrix.det (Matrix.of Mb)) with hle | hle
        · refine ⟨Ma, ha_mem, Or.inl (by simp [Ma]), ?_, (min_eq_left hle).symm.trans_le haff⟩
          intro r c hrc
          by_cases hr : r = i
          · subst hr
            have hc : c ≠ j := fun h => hrc (by subst h; rfl)
            simp [Ma, hc]
          · simp [Ma, hr]
        · refine ⟨Mb, hb_mem, Or.inr (by simp [Mb]), ?_, (min_eq_right hle).symm.trans_le haff⟩
          intro r c hrc
          by_cases hr : r = i
          · subst hr
            have hc : c ≠ j := fun h => hrc (by subst h; rfl)
            simp [Mb, hc]
          · simp [Mb, hr]
      rcases hstep with ⟨M₁, hM₁, hM₁_ij, hM₁_eq, hdet₁⟩
      rcases ih M₁ hM₁ with ⟨M', hM', hM'_rest, hM'_out, hdet₂⟩
      refine ⟨M', hM', ?_, ?_, hdet₂.trans hdet₁⟩
      · intro q hq
        rw [List.mem_cons] at hq
        rcases hq with rfl | hq
        · by_cases hmem : (i, j) ∈ rest
          · exact hM'_rest (i, j) hmem
          · rw [hM'_out (i, j) hmem]
            exact hM₁_ij
        · exact hM'_rest q hq
      · intro q hq
        rw [List.mem_cons, not_or] at hq
        rw [hM'_out q hq.2, hM₁_eq q.1 q.2 hq.1]
  constructor
  · intro M hM
    rcases hlist_max (Finset.univ : Finset (Fin n × Fin n)).toList M hM with
      ⟨M', _, hM'_v, _, hdet⟩
    exact ⟨M', fun i j => hM'_v (i, j) (Finset.mem_toList.mpr (Finset.mem_univ _)), hdet⟩
  · intro M hM
    rcases hlist_min (Finset.univ : Finset (Fin n × Fin n)).toList M hM with
      ⟨M', _, hM'_v, _, hdet⟩
    exact ⟨M', fun i j => hM'_v (i, j) (Finset.mem_toList.mpr (Finset.mem_univ _)), hdet⟩

private lemma exists_vertex_extrema {n : ℕ} {a b : ℝ} (hab : a < b) :
    ∃ Mmin ∈ vertexCube n a b, ∃ Mmax ∈ vertexCube n a b,
      ∀ M ∈ entryCube n a b,
        Matrix.det (Matrix.of Mmin) ≤ Matrix.det (Matrix.of M) ∧
        Matrix.det (Matrix.of M) ≤ Matrix.det (Matrix.of Mmax) := by
  let V : Finset (Fin n → Fin n → ℝ) :=
    (Finset.univ : Finset (Fin n → Fin n → Bool)).image
      fun f i j => if f i j then a else b
  have hV_ne : V.Nonempty := ⟨fun _ _ => a, Finset.mem_image.mpr
    ⟨fun _ _ => true, Finset.mem_univ _, by ext; simp⟩⟩
  have hV_iff : ∀ M, M ∈ V ↔ M ∈ vertexCube n a b := by
    intro M
    constructor
    · intro hM i j
      rcases Finset.mem_image.mp hM with ⟨f, _, rfl⟩
      by_cases hb : f i j <;> simp [hb]
    · intro hM
      refine Finset.mem_image.mpr ⟨fun i j => decide (M i j = a), Finset.mem_univ _, ?_⟩
      ext i j
      rcases hM i j with h | h
      · simp [h]
      · simp [h, hab.ne']
  obtain ⟨Mmax, hMmax_mem, hMmax_spec⟩ :=
    V.exists_max_image (fun M => Matrix.det (Matrix.of M)) hV_ne
  obtain ⟨Mmin, hMmin_mem, hMmin_spec⟩ :=
    V.exists_min_image (fun M => Matrix.det (Matrix.of M)) hV_ne
  refine ⟨Mmin, (hV_iff Mmin).mp hMmin_mem, Mmax, (hV_iff Mmax).mp hMmax_mem, ?_⟩
  intro M hM
  obtain ⟨hmax_v, hmin_v⟩ := exists_vertex_ge_and_le (n := n) hab
  obtain ⟨Mv1, hMv1, hdet1⟩ := hmin_v M hM
  obtain ⟨Mv2, hMv2, hdet2⟩ := hmax_v M hM
  exact ⟨(hMmin_spec Mv1 ((hV_iff Mv1).mpr hMv1)).trans hdet1,
    hdet2.trans (hMmax_spec Mv2 ((hV_iff Mv2).mpr hMv2))⟩

private lemma det_swap_rows {n : ℕ} (hn : 2 ≤ n) (M : Fin n → Fin n → ℝ) :
    let i0 : Fin n := ⟨0, by omega⟩
    let i1 : Fin n := ⟨1, by omega⟩
    let σ := Equiv.swap i0 i1
    Matrix.det (Matrix.of (fun i => M (σ i))) = -Matrix.det (Matrix.of M) := by
  intro i0 i1 σ
  have hne : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  have hsub : Matrix.of (fun i => M (σ i)) = (Matrix.of M).submatrix σ id := by
    ext i j; rfl
  rw [hsub, Matrix.det_permute, Equiv.Perm.sign_swap hne]
  simp

private lemma min_eq_neg_max {n : ℕ} {a b : ℝ} (hn : 2 ≤ n) (hab : a < b) :
    ∀ Mmax ∈ entryCube n a b,
      (∀ M ∈ entryCube n a b, Matrix.det (Matrix.of M) ≤ Matrix.det (Matrix.of Mmax)) →
      ∃ Mmin ∈ vertexCube n a b,
        Matrix.det (Matrix.of Mmin) = -Matrix.det (Matrix.of Mmax) ∧
        ∀ M ∈ entryCube n a b, Matrix.det (Matrix.of Mmin) ≤ Matrix.det (Matrix.of M) := by
  intro Mmax hMmax_mem hMmax_spec
  obtain ⟨Mmin, hMmin_v, _, _, hMmin_spec⟩ := exists_vertex_extrema (n := n) hab
  refine ⟨Mmin, hMmin_v, ?_, fun M hM => (hMmin_spec M hM).1⟩
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  let σ := Equiv.swap i0 i1
  let Mmax_swap : Fin n → Fin n → ℝ := fun i => Mmax (σ i)
  have hswap_mem1 : Mmax_swap ∈ entryCube n a b := fun i j => hMmax_mem (σ i) j
  have hle1 : Matrix.det (Matrix.of Mmin) ≤ -Matrix.det (Matrix.of Mmax) := by
    rw [← det_swap_rows hn Mmax]
    exact (hMmin_spec Mmax_swap hswap_mem1).1
  let Mmin_swap : Fin n → Fin n → ℝ := fun i => Mmin (σ i)
  have hswap_mem2 : Mmin_swap ∈ entryCube n a b := fun i j => by
    rcases hMmin_v (σ i) j with h | h
    · dsimp [Mmin_swap]; rw [h]; exact ⟨le_rfl, hab.le⟩
    · dsimp [Mmin_swap]; rw [h]; exact ⟨hab.le, le_rfl⟩
  have hle2 : -Matrix.det (Matrix.of Mmin) ≤ Matrix.det (Matrix.of Mmax) := by
    rw [← det_swap_rows hn Mmin]
    exact hMmax_spec Mmin_swap hswap_mem2
  linarith

private lemma detLaw_symmetric {n : ℕ} {a b : ℝ} (hn : 2 ≤ n) (hab : a < b) :
    detLaw n a b = (detLaw n a b).map Neg.neg := by
  have := uniformMeasure_isProbability hab
  have := matrixLaw_isProbability (n := n) hab
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  let σ := Equiv.swap i0 i1
  let e := MeasurableEquiv.piCongrLeft (fun _ : Fin n => Fin n → ℝ) σ
  have hmp : MeasurePreserving e (matrixLaw n a b) (matrixLaw n a b) :=
    measurePreserving_piCongrLeft (fun _ : Fin n => Measure.pi (fun _ : Fin n => uniformMeasure a b)) σ
  have he_eq : ∀ M : Fin n → Fin n → ℝ, Matrix.det (Matrix.of (e M)) = -Matrix.det (Matrix.of M) := by
    intro M
    have hinv : σ.symm = σ := Equiv.symm_swap i0 i1
    have hfun : (e M : Fin n → Fin n → ℝ) = fun i => M (σ i) := by
      ext i j
      simp [e, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft_apply, hinv]
    rw [hfun]
    exact det_swap_rows hn M
  unfold detLaw
  rw [Measure.map_map measurable_neg det_measurable]
  calc (matrixLaw n a b).map (fun M => Matrix.det (Matrix.of M))
      = ((matrixLaw n a b).map e).map (fun M => Matrix.det (Matrix.of M)) := by
          rw [hmp.map_eq]
    _ = (matrixLaw n a b).map (fun M => Matrix.det (Matrix.of (e M))) := by
          rw [Measure.map_map det_measurable e.measurable]
          rfl
    _ = (matrixLaw n a b).map (Neg.neg ∘ fun M => Matrix.det (Matrix.of M)) := by
          congr 1; ext M; exact he_eq M

private lemma det_bound_on_entryCube {n : ℕ} {a b : ℝ} (M : Fin n → Fin n → ℝ)
    (hM : M ∈ entryCube n a b) :
    ‖Matrix.det (Matrix.of M)‖ ≤ (Nat.factorial n : ℝ) * (max |a| |b|) ^ n := by
  have hle : ∀ i j : Fin n, |M i j| ≤ max |a| |b| := fun i j => by
    have hm := hM i j
    rw [abs_le]
    constructor
    · have h1 : -max |a| |b| ≤ -|a| := neg_le_neg (le_max_left _ _)
      have h2 : -|a| ≤ a := neg_abs_le a
      linarith [hm.1]
    · have h1 : b ≤ |b| := le_abs_self b
      have h2 : |b| ≤ max |a| |b| := le_max_right _ _
      linarith [hm.2]
  rw [Real.norm_eq_abs, Matrix.det_apply']
  calc |∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : Fin n, M (σ i) i|
      ≤ ∑ σ : Equiv.Perm (Fin n), |((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : Fin n, M (σ i) i| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _σ : Equiv.Perm (Fin n), (max |a| |b|) ^ n := by
        refine Finset.sum_le_sum fun σ _ => ?_
        rw [abs_mul]
        have hsign : |((Equiv.Perm.sign σ : ℤ) : ℝ)| = 1 := by
          rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
        rw [hsign, one_mul, Finset.abs_prod]
        calc ∏ i : Fin n, |M (σ i) i|
            ≤ ∏ _i : Fin n, max |a| |b| :=
              Finset.prod_le_prod (fun i _ => abs_nonneg _) (fun i _ => hle (σ i) i)
          _ = (max |a| |b|) ^ n := by simp [Finset.prod_const]
    _ = (Nat.factorial n : ℝ) * (max |a| |b|) ^ n := by
        simp [Finset.sum_const, Fintype.card_perm]

private lemma det_integrable {n : ℕ} {a b : ℝ} (hab : a < b) :
    Integrable (fun M : Fin n → Fin n → ℝ => Matrix.det (Matrix.of M)) (matrixLaw n a b) := by
  have := matrixLaw_isProbability (n := n) hab
  refine Integrable.of_bound det_measurable.aestronglyMeasurable
    ((Nat.factorial n : ℝ) * (max |a| |b|) ^ n) ?_
  filter_upwards [matrixLaw_ae_entryCube (n := n) hab] with M hM
  exact det_bound_on_entryCube M hM

private lemma det_integral_zero {n : ℕ} {a b : ℝ} (hn : 2 ≤ n) (hab : a < b) :
    ∫ M : Fin n → Fin n → ℝ, Matrix.det (Matrix.of M) ∂(matrixLaw n a b) = 0 := by
  have := matrixLaw_isProbability (n := n) hab
  have hsym := detLaw_symmetric hn hab
  have h1 : ∫ x : ℝ, x ∂(detLaw n a b) = ∫ x : ℝ, -x ∂(detLaw n a b) := by
    conv_lhs => rw [hsym]
    change ∫ x : ℝ, id x ∂((detLaw n a b).map Neg.neg) = _
    rw [integral_map measurable_neg.aemeasurable aestronglyMeasurable_id]
    rfl
  have h2 : ∫ x : ℝ, -x ∂(detLaw n a b) = -∫ x : ℝ, x ∂(detLaw n a b) := integral_neg _
  have h0 : ∫ x : ℝ, x ∂(detLaw n a b) = 0 := by linarith
  unfold detLaw at h0
  change ∫ x : ℝ, id x ∂((matrixLaw n a b).map (fun M => Matrix.det (Matrix.of M))) = 0 at h0
  rwa [integral_map det_measurable.aemeasurable aestronglyMeasurable_id] at h0

private lemma integral_pi_prod {α : Type*} [MeasurableSpace α] :
    ∀ {m : ℕ} {μ : Fin m → Measure α} [∀ i, IsProbabilityMeasure (μ i)]
      (g : Fin m → α → ℝ), (∀ i, Integrable (g i) (μ i)) →
      ∫ x : Fin m → α, (∏ i : Fin m, g i (x i)) ∂(Measure.pi μ) =
        ∏ i : Fin m, ∫ y, g i y ∂(μ i)
  | 0, _, hprob, _, _ => by
    have := hprob
    simp [integral_const]
  | m + 1, μ, hprob, g, hg => by
    have := hprob
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => α) 0
    have hmp : MeasurePreserving e (Measure.pi μ) ((μ 0).prod (Measure.pi fun i : Fin m => μ i.succ)) :=
      measurePreserving_piFinSuccAbove μ 0
    have hfun : (fun x : Fin (m + 1) → α => ∏ i : Fin (m + 1), g i (x i)) =
        (fun p : α × (Fin m → α) => g 0 p.1 * ∏ i : Fin m, g i.succ (p.2 i)) ∘ e := by
      ext x
      rw [Fin.prod_univ_succ]
      rfl
    rw [hfun]
    dsimp only [Function.comp_def]
    rw [hmp.integral_comp' (g := fun p : α × (Fin m → α) => g 0 p.1 * ∏ i : Fin m, g i.succ (p.2 i))]
    rw [integral_prod_mul (f := g 0) (g := fun y : Fin m → α => ∏ i : Fin m, g i.succ (y i))]
    rw [integral_pi_prod (fun i : Fin m => g i.succ) (fun i => hg i.succ)]
    exact (Fin.prod_univ_succ (fun i => ∫ y, g i y ∂(μ i))).symm

private lemma uniformMeasure_integrable_pow {a b : ℝ} (hab : a < b) (k : ℕ) :
    Integrable (fun x : ℝ => x ^ k) (uniformMeasure a b) := by
  have := uniformMeasure_isProbability hab
  refine Integrable.of_bound ((continuous_pow k).measurable.aestronglyMeasurable)
    ((max |a| |b|) ^ k) ?_
  filter_upwards [uniformMeasure_ae_Icc hab] with x hx
  rw [Real.norm_eq_abs, abs_pow]
  refine pow_le_pow_left₀ (abs_nonneg _) ?_ k
  rw [abs_le]
  constructor
  · have : -max |a| |b| ≤ -|a| := neg_le_neg (le_max_left _ _)
    have : -|a| ≤ a := neg_abs_le a
    linarith [hx.1]
  · have : b ≤ |b| := le_abs_self b
    have : |b| ≤ max |a| |b| := le_max_right _ _
    linarith [hx.2]

private lemma uniformMeasure_integral_eq {a b : ℝ} (hab : a < b) (f : ℝ → ℝ) :
    ∫ x, f x ∂(uniformMeasure a b) = (b - a)⁻¹ * ∫ x in a..b, f x := by
  unfold uniformMeasure
  rw [integral_smul_measure, ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
  congr 1
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab.le]

private lemma uniformMeasure_mean {a b : ℝ} (hab : a < b) :
    ∫ x, x ∂(uniformMeasure a b) = (a + b) / 2 := by
  rw [uniformMeasure_integral_eq hab (fun x => x), integral_id]
  have hba : b - a ≠ 0 := (sub_pos.mpr hab).ne'
  field_simp
  ring

private lemma uniformMeasure_sq_mean {a b : ℝ} (hab : a < b) :
    ∫ x, x ^ 2 ∂(uniformMeasure a b) = ((a + b) / 2) ^ 2 + (b - a) ^ 2 / 12 := by
  rw [uniformMeasure_integral_eq hab (fun x => x ^ 2), integral_pow]
  have hba : b - a ≠ 0 := (sub_pos.mpr hab).ne'
  field_simp
  ring

private lemma rowLaw_entry_mul_integral {n : ℕ} {a b : ℝ} (hab : a < b) (j k : Fin n) :
    let rowLaw := Measure.pi (fun _ : Fin n => uniformMeasure a b)
    ∫ r : Fin n → ℝ, r j * r k ∂rowLaw =
      if j = k then ((a + b) / 2) ^ 2 + (b - a) ^ 2 / 12 else ((a + b) / 2) ^ 2 := by
  intro rowLaw
  have := uniformMeasure_isProbability hab
  let g : Fin n → ℝ → ℝ := fun l x =>
    (if l = j then x else 1) * (if l = k then x else 1)
  have hprod : (fun r : Fin n → ℝ => r j * r k) = fun r => ∏ l : Fin n, g l (r l) := by
    ext r
    have hj : (∏ l : Fin n, if l = j then r l else 1) = r j := by
      rw [Finset.prod_ite_eq']
      simp
    have hk : (∏ l : Fin n, if l = k then r l else 1) = r k := by
      rw [Finset.prod_ite_eq']
      simp
    rw [← hj, ← hk, ← Finset.prod_mul_distrib]
  have hg_int : ∀ l : Fin n, Integrable (g l) (uniformMeasure a b) := fun l => by
    by_cases hlj : l = j <;> by_cases hlk : l = k
    · simp only [g, if_pos hlj, if_pos hlk]
      simpa [sq] using uniformMeasure_integrable_pow hab 2
    · simp only [g, if_pos hlj, if_neg hlk, mul_one]
      simpa using uniformMeasure_integrable_pow hab 1
    · simp only [g, if_neg hlj, if_pos hlk, one_mul]
      simpa using uniformMeasure_integrable_pow hab 1
    · simp only [g, if_neg hlj, if_neg hlk, mul_one]
      exact integrable_const 1
  rw [hprod, integral_pi_prod g hg_int]
  by_cases hjk : j = k
  · subst hjk
    rw [if_pos rfl]
    have hval : ∀ l : Fin n, ∫ y, g l y ∂(uniformMeasure a b) =
        if l = j then ((a + b) / 2) ^ 2 + (b - a) ^ 2 / 12 else 1 := fun l => by
      by_cases hl : l = j
      · subst hl
        simp only [g, ↓reduceIte]
        simpa [sq] using uniformMeasure_sq_mean hab
      · simp only [g, if_neg hl, mul_one, integral_const, Measure.real, measure_univ,
          ENNReal.toReal_one, one_smul]
    simp_rw [hval, Finset.prod_ite_eq', Finset.mem_univ]
    simp only [↓reduceIte]
  · rw [if_neg hjk]
    have hval : ∀ l : Fin n, ∫ y, g l y ∂(uniformMeasure a b) =
        if l = j then (a + b) / 2 else if l = k then (a + b) / 2 else 1 := fun l => by
      by_cases hlj : l = j
      · subst hlj
        simp only [g, ↓reduceIte, if_neg hjk, mul_one]
        exact uniformMeasure_mean hab
      · by_cases hlk : l = k
        · subst hlk
          simp only [g, if_neg hlj, ↓reduceIte, one_mul]
          exact uniformMeasure_mean hab
        · simp only [g, if_neg hlj, if_neg hlk, mul_one, integral_const, Measure.real,
            measure_univ, ENNReal.toReal_one, one_smul]
    simp_rw [hval]
    have hsplit : (∏ l : Fin n, if l = j then (a + b) / 2 else if l = k then (a + b) / 2 else 1) =
        ((a + b) / 2) * ((a + b) / 2) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
      simp only [↓reduceIte]
      congr 1
      have hkj : k ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨Ne.symm hjk, Finset.mem_univ k⟩
      rw [← Finset.mul_prod_erase (Finset.univ.erase j) _ hkj]
      simp only [if_neg (Ne.symm hjk), ↓reduceIte]
      have hrest : ∏ l ∈ (Finset.univ.erase j).erase k,
          (if l = j then (a + b) / 2 else if l = k then (a + b) / 2 else 1) = 1 := by
        refine Finset.prod_eq_one fun l hl => ?_
        rw [Finset.mem_erase, Finset.mem_erase] at hl
        simp [hl.1, hl.2.1]
      rw [hrest, mul_one]
    rw [hsplit]
    ring

private lemma det_const_add_diag {n : ℕ} (hn : 1 ≤ n) (c s : ℝ) :
    (Matrix.of fun i j : Fin n => c + if i = j then s else 0).det =
      s ^ (n - 1) * (s + (n : ℝ) * c) := by
  let A : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => c + if i = j then s else 0
  let i0 : Fin n := ⟨0, by omega⟩
  -- Step 1: subtract row 0 from rows i ≠ 0
  let fRow : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.of fun i j => if i = i0 then A i0 j else A i j - A i0 j
  have hfRow_det : fRow.det = A.det := by
    have step : ∀ (S : Finset (Fin n)), i0 ∉ S →
        (Matrix.of fun i j => if i ∈ S then A i j - A i0 j else A i j).det = A.det := by
      intro S hS
      induction S using Finset.induction_on with
      | empty => simp [A]
      | @insert k S' hkS ih =>
        have hk0 : k ≠ i0 := fun h => hS (h ▸ Finset.mem_insert_self k S')
        have hi0S' : i0 ∉ S' := fun h => hS (Finset.mem_insert_of_mem h)
        let B : Matrix (Fin n) (Fin n) ℝ :=
          Matrix.of fun i j => if i ∈ S' then A i j - A i0 j else A i j
        have hB_row : ∀ j, B i0 j = A i0 j := fun j => by simp [B, hi0S']
        have hB_k : ∀ j, B k j = A k j := fun j => by simp [B, hkS]
        have hupd : (Matrix.of fun i j => if i ∈ insert k S' then A i j - A i0 j else A i j) =
            B.updateRow k (B k + (-1 : ℝ) • B i0) := by
          ext i j
          simp only [Matrix.of_apply, Finset.mem_insert]
          by_cases hik : i = k
          · subst hik
            simp only [Matrix.updateRow_self, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
              hB_k j, hB_row j, true_or, ↓reduceIte]
            ring
          · simp only [Matrix.updateRow_ne hik, B, Matrix.of_apply]
            simp [hik]
        rw [hupd]
        have hdet_eq : (B.updateRow k (B k + (-1 : ℝ) • B i0)).det = B.det := by
          let coeff : Fin n → ℝ := fun r => if r = k then 1 else if r = i0 then -1 else 0
          have hsum : B k + (-1 : ℝ) • B i0 = ∑ r : Fin n, coeff r • B r := by
            ext j
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, coeff]
            rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k), if_pos rfl]
            have hi0k : i0 ∈ Finset.univ.erase k := Finset.mem_erase.mpr ⟨hk0.symm, Finset.mem_univ _⟩
            rw [← Finset.add_sum_erase (Finset.univ.erase k) _ hi0k]
            simp only [if_neg hk0.symm, ↓reduceIte]
            have hrest : ∑ r ∈ (Finset.univ.erase k).erase i0,
                (if r = k then (1 : ℝ) else if r = i0 then -1 else 0) * B r j = 0 := by
              refine Finset.sum_eq_zero fun r hr => ?_
              rw [Finset.mem_erase, Finset.mem_erase] at hr
              simp [hr.1, hr.2.1]
            rw [hrest, add_zero, one_mul]
          rw [hsum, Matrix.det_updateRow_sum]
          simp [coeff]
        rw [hdet_eq, ih hi0S']
    have hcompl : (Finset.univ.erase i0 : Finset (Fin n)) =
        (Finset.univ.erase i0) := rfl
    have hnot : i0 ∉ Finset.univ.erase i0 := Finset.notMem_erase i0 _
    have hs := step (Finset.univ.erase i0) hnot
    convert hs using 2
    ext i j
    by_cases hi : i = i0 <;> simp [fRow, hi]
  -- Step 2: add columns j ≠ 0 to column 0 (via transpose!)
  let fCol : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.of fun i j => if j = i0 then ∑ l : Fin n, fRow i l else fRow i j
  have hfCol_det : fCol.det = fRow.det := by
    rw [← Matrix.det_transpose fCol, ← Matrix.det_transpose fRow]
    let C := fRow.transpose
    have hupd : fCol.transpose = C.updateRow i0 (∑ l : Fin n, (1 : ℝ) • C l) := by
      ext j i
      simp only [Matrix.transpose_apply, fCol, C, Matrix.of_apply]
      by_cases hj : j = i0
      · subst hj
        simp only [Matrix.updateRow_self, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, one_mul,
          ↓reduceIte, Matrix.transpose_apply]
      · simp [hj]
    rw [hupd, Matrix.det_updateRow_sum]
    simp [C]
  have htri : fCol.IsUpperTriangular := by
    intro i j hij
    have hi0 : i ≠ i0 := by
      intro h
      subst h
      exact absurd hij (not_lt_of_ge (Nat.zero_le (j : ℕ)))
    by_cases hj0 : j = i0
    · subst hj0
      simp only [fCol, Matrix.of_apply, ↓reduceIte, fRow, if_neg hi0]
      have hsum : ∑ l : Fin n, (A i l - A i0 l) = 0 := by
        rw [Finset.sum_sub_distrib]
        have hi_sum : ∑ l : Fin n, A i l = (n : ℝ) * c + s := by
          simp only [A, Matrix.of_apply, Finset.sum_add_distrib, Finset.sum_const,
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Finset.sum_ite_eq,
            Finset.mem_univ, ↓reduceIte]
        have hi0_sum : ∑ l : Fin n, A i0 l = (n : ℝ) * c + s := by
          simp only [A, Matrix.of_apply, Finset.sum_add_distrib, Finset.sum_const,
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Finset.sum_ite_eq,
            Finset.mem_univ, ↓reduceIte]
        linarith
      exact hsum
    · simp only [fCol, Matrix.of_apply, if_neg hj0, fRow, if_neg hi0, A]
      have hne : i ≠ j := hij.ne'
      have hne0 : i0 ≠ j := Ne.symm hj0
      simp [hne, hne0]
  rw [← hfRow_det, ← hfCol_det, Matrix.det_of_isUpperTriangular htri]
  have hdiag0 : fCol i0 i0 = s + (n : ℝ) * c := by
    simp only [fCol, Matrix.of_apply, ↓reduceIte, fRow, A, Finset.sum_add_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Finset.sum_ite_eq, Finset.mem_univ]
    ring
  have hdiagi : ∀ i : Fin n, i ≠ i0 → fCol i i = s := fun i hi => by
    simp [fCol, hi, fRow, A, hi.symm]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i0), hdiag0]
  have hprod_rest : ∏ i ∈ Finset.univ.erase i0, fCol i i = s ^ (n - 1) := by
    calc ∏ i ∈ Finset.univ.erase i0, fCol i i
        = ∏ _i ∈ Finset.univ.erase i0, s :=
          Finset.prod_congr rfl fun i hi => hdiagi i (Finset.ne_of_mem_erase hi)
      _ = s ^ (Finset.univ.erase i0).card := Finset.prod_const _
      _ = s ^ (n - 1) := by rw [Finset.card_erase_of_mem (Finset.mem_univ i0), Finset.card_fin]
  rw [hprod_rest]
  ring

private lemma det_sq_integral {n : ℕ} {a b : ℝ} (hn : 1 ≤ n) (hab : a < b) :
    ∫ M : Fin n → Fin n → ℝ, (Matrix.det (Matrix.of M)) ^ 2 ∂(matrixLaw n a b) =
      (Nat.factorial n : ℝ) * ((b - a) ^ 2 / 12) ^ (n - 1) *
        ((b - a) ^ 2 / 12 + (n : ℝ) * ((a + b) / 2) ^ 2) := by
  have := uniformMeasure_isProbability hab
  have := matrixLaw_isProbability (n := n) hab
  let rowLaw := Measure.pi (fun _ : Fin n => uniformMeasure a b)
  have : IsProbabilityMeasure rowLaw := by dsimp [rowLaw]; infer_instance
  let μ := (a + b) / 2
  let σ2 := (b - a) ^ 2 / 12
  have hdet_eq : ∀ M : Fin n → Fin n → ℝ,
      Matrix.det (Matrix.of M) =
        ∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : Fin n, M i (σ i) := by
    intro M
    rw [← Matrix.det_transpose (Matrix.of M), Matrix.det_apply']
    rfl
  have hsq_eq : ∀ M : Fin n → Fin n → ℝ,
      (Matrix.det (Matrix.of M)) ^ 2 =
        ∑ π : Equiv.Perm (Fin n), ∑ τ : Equiv.Perm (Fin n),
          ((Equiv.Perm.sign π : ℤ) : ℝ) * ((Equiv.Perm.sign τ : ℤ) : ℝ) *
            ∏ i : Fin n, (M i (π i) * M i (τ i)) := by
    intro M
    rw [hdet_eq M, sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun π _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [mul_mul_mul_comm, ← Finset.prod_mul_distrib]
  have hterm_int : ∀ π τ : Equiv.Perm (Fin n),
      Integrable (fun M : Fin n → Fin n → ℝ =>
        ((Equiv.Perm.sign π : ℤ) : ℝ) * ((Equiv.Perm.sign τ : ℤ) : ℝ) *
          ∏ i : Fin n, (M i (π i) * M i (τ i))) (matrixLaw n a b) := by
    intro π τ
    refine Integrable.of_bound ?_ ((max |a| |b|) ^ (2 * n)) ?_
    · refine (Measurable.aestronglyMeasurable ?_)
      refine Measurable.const_mul ?_ _
      refine Finset.measurable_prod _ fun i _ => ?_
      exact (by measurability : Measurable fun M : Fin n → Fin n → ℝ => M i (π i) * M i (τ i))
    · filter_upwards [matrixLaw_ae_entryCube (n := n) hab] with M hM
      have hle : ∀ i j : Fin n, |M i j| ≤ max |a| |b| := fun i j => by
        have hm := hM i j
        rw [abs_le]
        constructor
        · have : -max |a| |b| ≤ -|a| := neg_le_neg (le_max_left _ _)
          have : -|a| ≤ a := neg_abs_le a
          linarith [hm.1]
        · have : b ≤ |b| := le_abs_self b
          have : |b| ≤ max |a| |b| := le_max_right _ _
          linarith [hm.2]
      rw [Real.norm_eq_abs, abs_mul, abs_mul]
      have hs1 : |((Equiv.Perm.sign π : ℤ) : ℝ)| = 1 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;> simp [h]
      have hs2 : |((Equiv.Perm.sign τ : ℤ) : ℝ)| = 1 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h | h <;> simp [h]
      rw [hs1, hs2, one_mul, one_mul, Finset.abs_prod]
      calc ∏ i : Fin n, |M i (π i) * M i (τ i)|
          = ∏ i : Fin n, |M i (π i)| * |M i (τ i)| := by
            refine Finset.prod_congr rfl fun i _ => abs_mul _ _
        _ ≤ ∏ _i : Fin n, (max |a| |b|) ^ 2 := by
            refine Finset.prod_le_prod (fun i _ => by positivity) fun i _ => ?_
            rw [sq]
            exact mul_le_mul (hle i (π i)) (hle i (τ i)) (abs_nonneg _) (by positivity)
        _ = (max |a| |b|) ^ (2 * n) := by
            simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul]
  have hrow_int : ∀ j k : Fin n, Integrable (fun r : Fin n → ℝ => r j * r k) rowLaw := by
    intro j k
    refine Integrable.of_bound ?_ ((max |a| |b|) ^ 2) ?_
    · exact ((measurable_pi_apply j).mul (measurable_pi_apply k)).aestronglyMeasurable
    · have hae : ∀ᵐ r ∂rowLaw, ∀ l, r l ∈ Set.Icc a b := by
        rw [ae_iff]
        have hset : {r : Fin n → ℝ | ¬∀ l, r l ∈ Set.Icc a b} =
            (Set.pi Set.univ fun _ : Fin n => Set.Icc a b)ᶜ := by
          ext r
          simp only [Set.mem_compl_iff, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_ofPred_eq]
        rw [hset, measure_compl (MeasurableSet.univ_pi fun _ => measurableSet_Icc) (measure_ne_top _ _)]
        have hpi : rowLaw (Set.pi Set.univ fun _ : Fin n => Set.Icc a b) = 1 := by
          dsimp [rowLaw]
          rw [Measure.pi_pi]
          exact Finset.prod_eq_one fun _ _ => uniformMeasure_Icc hab
        rw [hpi, measure_univ, tsub_self]
      filter_upwards [hae] with r hr
      have hle : ∀ l : Fin n, |r l| ≤ max |a| |b| := fun l => by
        have hm := hr l
        rw [abs_le]
        constructor
        · have : -max |a| |b| ≤ -|a| := neg_le_neg (le_max_left _ _)
          have : -|a| ≤ a := neg_abs_le a
          linarith [hm.1]
        · have : b ≤ |b| := le_abs_self b
          have : |b| ≤ max |a| |b| := le_max_right _ _
          linarith [hm.2]
      rw [Real.norm_eq_abs, abs_mul, sq]
      exact mul_le_mul (hle j) (hle k) (abs_nonneg _) (by positivity)
  have hterm_eval : ∀ π τ : Equiv.Perm (Fin n),
      ∫ M : Fin n → Fin n → ℝ,
        ((Equiv.Perm.sign π : ℤ) : ℝ) * ((Equiv.Perm.sign τ : ℤ) : ℝ) *
          ∏ i : Fin n, (M i (π i) * M i (τ i)) ∂(matrixLaw n a b) =
        ((Equiv.Perm.sign π : ℤ) : ℝ) * ((Equiv.Perm.sign τ : ℤ) : ℝ) *
          ∏ i : Fin n, (if π i = τ i then μ ^ 2 + σ2 else μ ^ 2) := by
    intro π τ
    rw [integral_const_mul]
    congr 1
    unfold matrixLaw
    change ∫ M : Fin n → (Fin n → ℝ), (∏ i : Fin n, (fun r : Fin n → ℝ => r (π i) * r (τ i)) (M i))
        ∂(Measure.pi fun _ : Fin n => rowLaw) = _
    rw [integral_pi_prod (fun (i : Fin n) (r : Fin n → ℝ) => r (π i) * r (τ i))
      (fun i => hrow_int (π i) (τ i))]
    refine Finset.prod_congr rfl fun i _ => ?_
    exact rowLaw_entry_mul_integral hab (π i) (τ i)
  simp_rw [hsq_eq]
  rw [integral_finsetSum _ fun π _ =>
    integrable_finsetSum _ fun τ _ => hterm_int π τ]
  have hinner : ∀ π : Equiv.Perm (Fin n),
      (∫ M : Fin n → Fin n → ℝ, ∑ τ : Equiv.Perm (Fin n),
        ((Equiv.Perm.sign π : ℤ) : ℝ) * ((Equiv.Perm.sign τ : ℤ) : ℝ) *
          ∏ i : Fin n, (M i (π i) * M i (τ i)) ∂(matrixLaw n a b)) =
        ∑ ρ : Equiv.Perm (Fin n), ((Equiv.Perm.sign ρ : ℤ) : ℝ) *
          ∏ i : Fin n, (if i = ρ i then μ ^ 2 + σ2 else μ ^ 2) := by
    intro π
    rw [integral_finsetSum _ fun τ _ => hterm_int π τ]
    simp_rw [hterm_eval π]
    refine Fintype.sum_equiv (Equiv.mulLeft π).symm _ _ fun τ => ?_
    simp only [Equiv.mulLeft_symm_apply]
    have hsign : ((Equiv.Perm.sign π : ℤ) : ℝ) * ((Equiv.Perm.sign τ : ℤ) : ℝ) =
        ((Equiv.Perm.sign (π⁻¹ * τ) : ℤ) : ℝ) := by
      rw [map_mul, map_inv, Units.val_mul, Int.cast_mul]
      have hinv : ((Equiv.Perm.sign π)⁻¹ : ℤˣ) = Equiv.Perm.sign π := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;> simp [h]
      rw [hinv]
    rw [hsign]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    have heq : (π i = τ i) ↔ (i = (π⁻¹ * τ) i) := by
      rw [Equiv.Perm.mul_apply, Equiv.Perm.inv_def, π.eq_symm_apply]
    simp only [heq]
    rfl
  simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul]
  have hdet_mat :
      (∑ ρ : Equiv.Perm (Fin n), ((Equiv.Perm.sign ρ : ℤ) : ℝ) *
          ∏ i : Fin n, (if i = ρ i then μ ^ 2 + σ2 else μ ^ 2)) =
        (Matrix.of fun i j : Fin n => μ ^ 2 + if i = j then σ2 else 0).det := by
    rw [← Matrix.det_transpose (Matrix.of fun i j : Fin n => μ ^ 2 + if i = j then σ2 else 0),
      Matrix.det_apply']
    refine Finset.sum_congr rfl fun ρ _ => ?_
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    simp only [Matrix.transpose_apply, Matrix.of_apply]
    split_ifs <;> ring
  rw [hdet_mat, det_const_add_diag hn (μ ^ 2) σ2]
  dsimp [μ, σ2]
  ring

private lemma two_by_two_bounds {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    (∀ M ∈ entryCube 2 a b,
      -(b ^ 2 - a ^ 2) ≤ Matrix.det (Matrix.of M) ∧ Matrix.det (Matrix.of M) ≤ b ^ 2 - a ^ 2) ∧
    (∃ Mmin ∈ vertexCube 2 a b, Matrix.det (Matrix.of Mmin) = -(b ^ 2 - a ^ 2)) ∧
    (∃ Mmax ∈ vertexCube 2 a b, Matrix.det (Matrix.of Mmax) = b ^ 2 - a ^ 2) := by
  refine ⟨fun M hM => ?_, ?_, ?_⟩
  · rw [Matrix.det_fin_two]
    have h00 := hM 0 0
    have h11 := hM 1 1
    have h01 := hM 0 1
    have h10 := hM 1 0
    have h1 : a ^ 2 ≤ M 0 0 * M 1 1 ∧ M 0 0 * M 1 1 ≤ b ^ 2 := by
      rw [sq, sq]
      exact ⟨mul_le_mul h00.1 h11.1 ha.le (by linarith [h00.1]),
        mul_le_mul h00.2 h11.2 (by linarith [h11.1]) (by linarith [hab])⟩
    have h2 : a ^ 2 ≤ M 0 1 * M 1 0 ∧ M 0 1 * M 1 0 ≤ b ^ 2 := by
      rw [sq, sq]
      exact ⟨mul_le_mul h01.1 h10.1 ha.le (by linarith [h01.1]),
        mul_le_mul h01.2 h10.2 (by linarith [h10.1]) (by linarith [hab])⟩
    simp only [Matrix.of_apply]
    exact ⟨by linarith, by linarith⟩
  · refine ⟨!![a, b; b, a], fun i j => by fin_cases i <;> fin_cases j <;> simp, ?_⟩
    change !![a, b; b, a].det = -(b ^ 2 - a ^ 2)
    rw [Matrix.det_fin_two_of]
    ring
  · refine ⟨!![b, a; a, b], fun i j => by fin_cases i <;> fin_cases j <;> simp, ?_⟩
    change !![b, a; a, b].det = b ^ 2 - a ^ 2
    rw [Matrix.det_fin_two_of]
    ring

private lemma prodPdf_nonneg {a b p : ℝ} (ha : 0 < a) (_hab : a < b) : 0 ≤ prodPdf a b p := by
  unfold prodPdf
  split_ifs with hp
  · apply div_nonneg _ (sq_nonneg _)
    apply Real.log_nonneg
    refine le_min ?_ ?_
    · rw [le_div_iff₀ (sq_pos_of_pos ha), one_mul]
      exact hp.1
    · have hp_pos : 0 < p := by linarith [sq_pos_of_pos ha, hp.1]
      rw [le_div_iff₀ hp_pos, one_mul]
      exact hp.2
  · exact le_rfl

private lemma prodPdf_measurable {a b : ℝ} : Measurable (prodPdf a b) := by
  unfold prodPdf
  refine Measurable.ite measurableSet_Icc ?_ measurable_const
  refine Measurable.div_const ?_ _
  refine Real.measurable_log.comp ?_
  exact (measurable_id.div_const _).min (measurable_const.div measurable_id)

private lemma prodPdf_integrable {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    Integrable (prodPdf a b) volume := by
  have hb : 0 < b := ha.trans hab
  have hlog : ∀ p ∈ Set.Icc (a ^ 2) (b ^ 2),
      Real.log (min (p / a ^ 2) (b ^ 2 / p)) ≤ Real.log (b / a) := by
    intro p hp
    apply Real.log_le_log
    · exact lt_min (div_pos (by linarith [sq_pos_of_pos ha, hp.1]) (sq_pos_of_pos ha))
        (div_pos (sq_pos_of_pos hb) (by linarith [sq_pos_of_pos ha, hp.1]))
    · by_cases hle : p ≤ a * b
      · refine (min_le_left _ _).trans ?_
        rw [div_le_div_iff₀ (sq_pos_of_pos ha) ha]
        nlinarith [ha]
      · refine (min_le_right _ _).trans ?_
        have hge : a * b ≤ p := le_of_not_ge hle
        rw [div_le_div_iff₀ (by linarith [sq_pos_of_pos ha, hp.1]) ha]
        nlinarith [hb]
  have hbound : ∀ p : ℝ, ‖prodPdf a b p‖ ≤
      (Set.Icc (a ^ 2) (b ^ 2)).indicator (fun _ => Real.log (b / a) / (b - a) ^ 2) p := by
    intro p
    rw [Real.norm_eq_abs, abs_of_nonneg (prodPdf_nonneg ha hab)]
    unfold prodPdf
    split_ifs with hp
    · rw [Set.indicator_of_mem hp]
      exact div_le_div_of_nonneg_right (hlog p hp) (sq_nonneg _)
    · rw [Set.indicator_of_notMem hp]
  have hint_ind : Integrable
      ((Set.Icc (a ^ 2) (b ^ 2)).indicator (fun _ => Real.log (b / a) / (b - a) ^ 2)) volume :=
    (integrable_indicator_iff measurableSet_Icc).mpr
      (integrableOn_const (hs := measure_Icc_lt_top.ne))
  exact hint_ind.mono' prodPdf_measurable.aestronglyMeasurable (Eventually.of_forall hbound)

private lemma det2Pdf_nonneg {a b t : ℝ} (ha : 0 < a) (hab : a < b) : 0 ≤ det2Pdf a b t := by
  unfold det2Pdf
  refine setIntegral_nonneg measurableSet_Icc fun p _ => ?_
  exact mul_nonneg (prodPdf_nonneg ha hab) (prodPdf_nonneg ha hab)

private lemma det2Pdf_even {a b t : ℝ} : det2Pdf a b (-t) = det2Pdf a b t := by
  unfold det2Pdf
  have h1 : ∀ t' : ℝ,
      ∫ p in Set.Icc (a ^ 2) (b ^ 2), prodPdf a b p * prodPdf a b (p - t') =
        ∫ p : ℝ, prodPdf a b p * prodPdf a b (p - t') := fun t' => by
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun p hp => ?_
    unfold prodPdf
    rw [if_neg hp, zero_mul]
  rw [h1 (-t), h1 t]
  simp_rw [sub_neg_eq_add]
  have htrans := integral_add_right_eq_self (μ := volume)
    (fun p => prodPdf a b (p - t) * prodPdf a b p) t
  simp only [add_sub_cancel_right] at htrans
  rw [htrans]
  congr 1
  ext p
  ring

private lemma prodPdf_eq_zero_at_endpoints {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    prodPdf a b (a ^ 2) = 0 ∧ prodPdf a b (b ^ 2) = 0 := by
  have hb : 0 < b := ha.trans hab
  have ha2 : a ^ 2 ≤ b ^ 2 := by nlinarith
  have hle1 : 1 ≤ b ^ 2 / a ^ 2 := (one_le_div (sq_pos_of_pos ha)).mpr ha2
  have hle2 : 1 ≤ b ^ 2 / a ^ 2 := hle1
  constructor
  · unfold prodPdf
    rw [if_pos ⟨le_rfl, ha2⟩, div_self (sq_pos_of_pos ha).ne', min_eq_left hle1, Real.log_one, zero_div]
  · unfold prodPdf
    rw [if_pos ⟨ha2, le_rfl⟩, div_self (sq_pos_of_pos hb).ne', min_eq_right hle2, Real.log_one, zero_div]

private lemma det2Pdf_support {a b t : ℝ} (ha : 0 < a) (hab : a < b)
    (ht : b ^ 2 - a ^ 2 ≤ |t|) : det2Pdf a b t = 0 := by
  unfold det2Pdf
  have hzero : ∀ p ∈ Set.Icc (a ^ 2) (b ^ 2), prodPdf a b p * prodPdf a b (p - t) = 0 := by
    intro p hp
    rcases le_total 0 t with ht0 | ht0
    · rw [abs_of_nonneg ht0] at ht
      by_cases hlt : p - t < a ^ 2
      · have hnot : p - t ∉ Set.Icc (a ^ 2) (b ^ 2) := fun h => by linarith [h.1]
        unfold prodPdf; rw [if_neg hnot, mul_zero]
      · have heq : p - t = a ^ 2 := by linarith [hp.2]
        rw [heq, (prodPdf_eq_zero_at_endpoints ha hab).1, mul_zero]
    · rw [abs_of_nonpos ht0] at ht
      by_cases hgt : b ^ 2 < p - t
      · have hnot : p - t ∉ Set.Icc (a ^ 2) (b ^ 2) := fun h => by linarith [h.2]
        unfold prodPdf; rw [if_neg hnot, mul_zero]
      · have heq : p - t = b ^ 2 := by linarith [hp.1]
        rw [heq, (prodPdf_eq_zero_at_endpoints ha hab).2, mul_zero]
  exact setIntegral_eq_zero_of_forall_eq_zero hzero

private lemma prodLaw_eq_withDensity {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ((uniformMeasure a b).prod (uniformMeasure a b)).map (fun p : ℝ × ℝ => p.1 * p.2) =
      volume.withDensity (fun p => ENNReal.ofReal (prodPdf a b p)) := by
  have hb : 0 < b := ha.trans hab
  have := uniformMeasure_isProbability hab
  ext s hs
  rw [withDensity_apply _ hs, ← setLIntegral_one s,
    ← lintegral_indicator hs (fun _ => (1 : ENNReal)),
    lintegral_map (measurable_const.indicator hs) (by measurability), lintegral_prod]
  swap
  · exact ((measurable_const.indicator hs).comp (by measurability)).aemeasurable
  let g : ℝ → ENNReal := s.indicator (fun _ => (1 : ENNReal))
  have hg_meas : Measurable g := measurable_const.indicator hs
  have hinner : ∀ x ∈ Set.Icc a b,
      (∫⁻ y : ℝ, g (x * y) ∂(uniformMeasure a b)) =
        ENNReal.ofReal (b - a)⁻¹ * ENNReal.ofReal x⁻¹ *
          ∫⁻ p : ℝ, (Set.Icc (x * a) (x * b)).indicator g p ∂volume := by
    intro x hx
    have hx0 : 0 < x := lt_of_lt_of_le ha hx.1
    unfold uniformMeasure
    rw [lintegral_smul_measure, smul_eq_mul, mul_assoc]
    congr 1
    rw [← lintegral_indicator measurableSet_Icc]
    have hind : (fun y : ℝ => (Set.Icc a b).indicator (fun y => g (x * y)) y) =
        fun y => (Set.Icc (x * a) (x * b)).indicator g (x * y) := by
      ext y
      by_cases hy : y ∈ Set.Icc a b
      · have hxy : x * y ∈ Set.Icc (x * a) (x * b) :=
          ⟨mul_le_mul_of_nonneg_left hy.1 hx0.le, mul_le_mul_of_nonneg_left hy.2 hx0.le⟩
        simp [Set.indicator_of_mem hy, Set.indicator_of_mem hxy]
      · have hxy : x * y ∉ Set.Icc (x * a) (x * b) := fun h => hy
          ⟨(mul_le_mul_iff_right₀ hx0).mp h.1, (mul_le_mul_iff_right₀ hx0).mp h.2⟩
        simp [Set.indicator_of_notMem hy, Set.indicator_of_notMem hxy]
    rw [hind, ← lintegral_map (hg_meas.indicator measurableSet_Icc) (measurable_const_mul x)]
    rw [Real.map_volume_mul_left hx0.ne', lintegral_smul_measure, smul_eq_mul,
      abs_of_pos (inv_pos.mpr hx0)]
  have hlhs :
      (∫⁻ x : ℝ, ∫⁻ y : ℝ, g (x * y) ∂(uniformMeasure a b) ∂(uniformMeasure a b)) =
        ENNReal.ofReal ((b - a) ^ 2)⁻¹ *
          ∫⁻ x : ℝ, ∫⁻ p : ℝ,
            (if x ∈ Set.Icc a b ∧ p ∈ Set.Icc (x * a) (x * b)
              then ENNReal.ofReal x⁻¹ * g p else 0) ∂volume ∂volume := by
    change (∫⁻ x : ℝ, (∫⁻ y : ℝ, g (x * y) ∂(uniformMeasure a b))
        ∂(ENNReal.ofReal (b - a)⁻¹ • volume.restrict (Set.Icc a b))) = _
    rw [lintegral_smul_measure, smul_eq_mul, ← lintegral_indicator measurableSet_Icc]
    have hcongr :
        (fun x : ℝ => (Set.Icc a b).indicator
          (fun x => ∫⁻ y : ℝ, g (x * y) ∂(uniformMeasure a b)) x) =
          fun x => ENNReal.ofReal (b - a)⁻¹ *
            ∫⁻ p : ℝ, (if x ∈ Set.Icc a b ∧ p ∈ Set.Icc (x * a) (x * b)
              then ENNReal.ofReal x⁻¹ * g p else 0) ∂volume := by
      ext x
      by_cases hx : x ∈ Set.Icc a b
      · rw [Set.indicator_of_mem hx, hinner x hx, mul_assoc, ← lintegral_const_mul]
        · congr 1
          refine lintegral_congr fun p => ?_
          by_cases hp : p ∈ Set.Icc (x * a) (x * b)
          · simp [hx, hp]
          · simp [hx, hp]
        · exact hg_meas.indicator measurableSet_Icc
      · simp [hx]
    rw [hcongr, lintegral_const_mul, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    · congr 1
      rw [← sq, inv_pow]
    · refine Measurable.lintegral_prod_right ?_
      refine Measurable.ite ?_ ((ENNReal.measurable_ofReal.comp (measurable_fst.inv)).mul
        (hg_meas.comp measurable_snd)) measurable_const
      refine (measurableSet_Icc.preimage measurable_fst).inter ?_
      exact (measurableSet_le (measurable_fst.mul measurable_const) measurable_snd).inter
        (measurableSet_le measurable_snd (measurable_fst.mul measurable_const))
  rw [hlhs, lintegral_lintegral_swap]
  swap
  · refine Measurable.aemeasurable ?_
    refine Measurable.ite ?_ ((ENNReal.measurable_ofReal.comp (measurable_fst.inv)).mul
      (hg_meas.comp measurable_snd)) measurable_const
    refine (measurableSet_Icc.preimage measurable_fst).inter ?_
    exact (measurableSet_le (measurable_fst.mul measurable_const) measurable_snd).inter
      (measurableSet_le measurable_snd (measurable_fst.mul measurable_const))
  rw [← lintegral_const_mul _ (by
    refine Measurable.lintegral_prod_left ?_
    refine Measurable.ite ?_ ((ENNReal.measurable_ofReal.comp (measurable_fst.inv)).mul
      (hg_meas.comp measurable_snd)) measurable_const
    refine (measurableSet_Icc.preimage measurable_fst).inter ?_
    exact (measurableSet_le (measurable_fst.mul measurable_const) measurable_snd).inter
      (measurableSet_le measurable_snd (measurable_fst.mul measurable_const)))]
  rw [← lintegral_indicator hs]
  refine lintegral_congr fun p => ?_
  have hrhs_ind : s.indicator (fun p => ENNReal.ofReal (prodPdf a b p)) p =
      ENNReal.ofReal (prodPdf a b p) * g p := by
    by_cases hps : p ∈ s
    · simp [g, hps]
    · simp [g, hps]
  rw [hrhs_ind]
  by_cases hp : p ∈ Set.Icc (a ^ 2) (b ^ 2)
  · let lo : ℝ := max a (p / b)
    let hi : ℝ := min b (p / a)
    have hlo_pos : 0 < lo := lt_of_lt_of_le ha (le_max_left _ _)
    have hlo_le_hi : lo ≤ hi := by
      refine max_le (le_min hab.le ?_) (le_min ?_ ?_)
      · rw [le_div_iff₀ ha, ← sq]; exact hp.1
      · rw [div_le_iff₀ hb, ← sq]; exact hp.2
      · exact div_le_div_of_nonneg_left (by linarith [sq_pos_of_pos ha, hp.1]) ha hab.le
    have hhi_pos : 0 < hi := lt_of_lt_of_le hlo_pos hlo_le_hi
    have hiff : ∀ x : ℝ, (x ∈ Set.Icc a b ∧ p ∈ Set.Icc (x * a) (x * b)) ↔ x ∈ Set.Icc lo hi := by
      intro x
      constructor
      · rintro ⟨⟨hxa, hxb⟩, ⟨hpxa, hpxb⟩⟩
        refine ⟨max_le hxa ((div_le_iff₀ hb).mpr hpxb),
          le_min hxb ((le_div_iff₀ ha).mpr (by linarith))⟩
      · rintro ⟨h1, h2⟩
        have hxa : a ≤ x := (le_max_left _ _).trans h1
        have hxb : x ≤ b := h2.trans (min_le_left _ _)
        have hpxb : p ≤ x * b := (div_le_iff₀ hb).mp ((le_max_right _ _).trans h1)
        have hpxa : x * a ≤ p := (le_div_iff₀ ha).mp (h2.trans (min_le_right _ _))
        exact ⟨⟨hxa, hxb⟩, ⟨hpxa, hpxb⟩⟩
    have hcongr_x :
        (fun x : ℝ => if x ∈ Set.Icc a b ∧ p ∈ Set.Icc (x * a) (x * b)
          then ENNReal.ofReal x⁻¹ * g p else 0) =
          fun x => (Set.Icc lo hi).indicator (fun x => ENNReal.ofReal x⁻¹) x * g p := by
      ext x
      by_cases hx : x ∈ Set.Icc lo hi
      · rw [if_pos ((hiff x).mpr hx), Set.indicator_of_mem hx]
      · rw [if_neg (fun h => hx ((hiff x).mp h)), Set.indicator_of_notMem hx, zero_mul]
    rw [hcongr_x, lintegral_mul_const _ (show Measurable
      (fun x : ℝ => (Set.Icc lo hi).indicator (fun x => ENNReal.ofReal x⁻¹) x)
      from (by measurability))]
    rw [lintegral_indicator measurableSet_Icc]
    have hint_inv : IntegrableOn (fun x : ℝ => x⁻¹) (Set.Icc lo hi) volume := by
      refine ContinuousOn.integrableOn_Icc ?_
      exact continuousOn_inv₀.mono fun x hx => (lt_of_lt_of_le hlo_pos hx.1).ne'
    have hofReal :
        (∫⁻ x : ℝ in Set.Icc lo hi, ENNReal.ofReal x⁻¹ ∂volume) =
          ENNReal.ofReal (∫ x : ℝ in Set.Icc lo hi, x⁻¹ ∂volume) := by
      rw [← ofReal_integral_eq_lintegral_ofReal hint_inv]
      refine ae_restrict_of_forall_mem measurableSet_Icc fun x hx => ?_
      exact (inv_pos.mpr (lt_of_lt_of_le hlo_pos hx.1)).le
    rw [hofReal, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hlo_le_hi,
      integral_inv_of_pos hlo_pos hhi_pos]
    have hlog_eq : hi / lo = min (p / a ^ 2) (b ^ 2 / p) := by
      have hp_pos : 0 < p := by linarith [sq_pos_of_pos ha, hp.1]
      by_cases hmid : p ≤ a * b
      · have h1 : p / b ≤ a := (div_le_iff₀ hb).mpr (by linarith)
        have h2 : p / a ≤ b := (div_le_iff₀ ha).mpr (by linarith)
        have h3 : p / a ^ 2 ≤ b ^ 2 / p := by
          rw [div_le_div_iff₀ (sq_pos_of_pos ha) hp_pos]
          nlinarith [sq_nonneg a, sq_nonneg b]
        simp only [lo, hi, max_eq_left h1, min_eq_right h2, min_eq_left h3]
        field_simp
      · have hmid' : a * b ≤ p := le_of_not_ge hmid
        have h1 : a ≤ p / b := (le_div_iff₀ hb).mpr (by linarith)
        have h2 : b ≤ p / a := (le_div_iff₀ ha).mpr (by linarith)
        have h3 : b ^ 2 / p ≤ p / a ^ 2 := by
          rw [div_le_div_iff₀ hp_pos (sq_pos_of_pos ha)]
          nlinarith [mul_le_mul hmid' hmid' (by positivity) hp_pos.le]
        simp only [lo, hi, max_eq_right h1, min_eq_left h2, min_eq_right h3]
        field_simp
    rw [hlog_eq]
    have hmul_ofReal :
        ENNReal.ofReal ((b - a) ^ 2)⁻¹ * (ENNReal.ofReal (Real.log (min (p / a ^ 2) (b ^ 2 / p))) * g p) =
          ENNReal.ofReal (prodPdf a b p) * g p := by
      rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
      congr 2
      simp only [prodPdf, if_pos hp]
      ring
    exact hmul_ofReal
  · have hzero : ∀ x : ℝ, ¬(x ∈ Set.Icc a b ∧ p ∈ Set.Icc (x * a) (x * b)) := by
      rintro x ⟨⟨hxa, hxb⟩, ⟨hpxa, hpxb⟩⟩
      apply hp
      exact ⟨by nlinarith, by nlinarith⟩
    have hfun0 : (fun x : ℝ => if x ∈ Set.Icc a b ∧ p ∈ Set.Icc (x * a) (x * b)
        then ENNReal.ofReal x⁻¹ * g p else 0) = fun _ => 0 := by
      ext x; exact if_neg (hzero x)
    rw [hfun0, lintegral_zero, mul_zero]
    unfold prodPdf
    rw [if_neg hp, ENNReal.ofReal_zero, zero_mul]

private lemma detLaw_two_eq_withDensity {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    detLaw 2 a b = volume.withDensity (fun t => ENNReal.ofReal (det2Pdf a b t)) := by
  have := uniformMeasure_isProbability hab
  have := matrixLaw_isProbability (n := 2) hab
  let u := uniformMeasure a b
  let prodLaw : Measure ℝ := (u.prod u).map (fun p : ℝ × ℝ => p.1 * p.2)
  have hprodLaw : prodLaw = volume.withDensity (fun p => ENNReal.ofReal (prodPdf a b p)) :=
    prodLaw_eq_withDensity ha hab
  -- Identify matrixLaw 2 a b mapped by (M ↦ (M 0 0 * M 1 1, M 0 1 * M 1 0)) with prodLaw.prod prodLaw
  have hpair_law :
      (matrixLaw 2 a b).map (fun M : Fin 2 → Fin 2 → ℝ => (M 0 0 * M 1 1, M 0 1 * M 1 0)) =
        prodLaw.prod prodLaw := by
    let e0 : (Fin 2 → Fin 2 → ℝ) ≃ᵐ (Fin 2 → ℝ) × (Fin 2 → ℝ) :=
      MeasurableEquiv.piFinTwo (fun _ => Fin 2 → ℝ)
    let e1 : (Fin 2 → ℝ) ≃ᵐ ℝ × ℝ := MeasurableEquiv.piFinTwo (fun _ => ℝ)
    have hmp0 : MeasurePreserving e0 (matrixLaw 2 a b)
        ((Measure.pi fun _ : Fin 2 => u).prod (Measure.pi fun _ : Fin 2 => u)) :=
      measurePreserving_piFinTwo (fun _ : Fin 2 => Measure.pi fun _ : Fin 2 => u)
    have hmp1 : MeasurePreserving e1 (Measure.pi fun _ : Fin 2 => u) (u.prod u) :=
      measurePreserving_piFinTwo (fun _ : Fin 2 => u)
    have hmp : MeasurePreserving (fun M : Fin 2 → Fin 2 → ℝ => (e1 (e0 M).1, e1 (e0 M).2))
        (matrixLaw 2 a b) ((u.prod u).prod (u.prod u)) :=
      (hmp1.prod hmp1).comp hmp0
    have hmap_quad :
        ((u.prod u).prod (u.prod u)).map
            (fun p : (ℝ × ℝ) × (ℝ × ℝ) => (p.1.1 * p.2.2, p.1.2 * p.2.1)) =
          prodLaw.prod prodLaw := by
      have hcomm :
          ((u.prod u).prod (u.prod u)).map
              (fun p : (ℝ × ℝ) × (ℝ × ℝ) => ((p.1.1, p.2.2), (p.1.2, p.2.1))) =
            (u.prod u).prod (u.prod u) := by
        ext S hS
        let F := S.indicator (fun _ => (1 : ENNReal))
        have hF : Measurable F := measurable_const.indicator hS
        have hLHS :
            (∫⁻ p : (ℝ × ℝ) × (ℝ × ℝ), F ((p.1.1, p.2.2), (p.1.2, p.2.1)) ∂((u.prod u).prod (u.prod u))) =
              ∫⁻ x1 : ℝ, ∫⁻ y1 : ℝ, ∫⁻ x2 : ℝ, ∫⁻ y2 : ℝ, F ((x1, y2), (y1, x2)) ∂u ∂u ∂u ∂u := by
          rw [lintegral_prod (f := fun p : (ℝ × ℝ) × (ℝ × ℝ) => F ((p.1.1, p.2.2), (p.1.2, p.2.1)))]
          · rw [lintegral_prod]
            · refine lintegral_congr fun x1 => lintegral_congr fun y1 => ?_
              rw [lintegral_prod (f := fun p2 : ℝ × ℝ => F ((x1, p2.2), (y1, p2.1)))]
              exact (hF.comp (by measurability)).aemeasurable
            · exact (Measurable.lintegral_prod_right (show Measurable
                (fun r : (ℝ × ℝ) × (ℝ × ℝ) => F ((r.1.1, r.2.2), (r.1.2, r.2.1)))
                from hF.comp (by measurability))).aemeasurable
          · exact (hF.comp (by measurability)).aemeasurable
        have hLHS' :
            (∫⁻ x1 : ℝ, ∫⁻ y1 : ℝ, ∫⁻ x2 : ℝ, ∫⁻ y2 : ℝ, F ((x1, y2), (y1, x2)) ∂u ∂u ∂u ∂u) =
              ∫⁻ x1 : ℝ, ∫⁻ y2 : ℝ, ∫⁻ y1 : ℝ, ∫⁻ x2 : ℝ, F ((x1, y2), (y1, x2)) ∂u ∂u ∂u ∂u := by
          refine lintegral_congr fun x1 => ?_
          have h1 : ∀ y1 : ℝ,
              (∫⁻ x2 : ℝ, ∫⁻ y2 : ℝ, F ((x1, y2), (y1, x2)) ∂u ∂u) =
                ∫⁻ y2 : ℝ, ∫⁻ x2 : ℝ, F ((x1, y2), (y1, x2)) ∂u ∂u := fun y1 => by
            refine lintegral_lintegral_swap ?_
            exact (hF.comp (by measurability)).aemeasurable
          simp_rw [h1]
          refine lintegral_lintegral_swap ?_
          exact (Measurable.lintegral_prod_right (show Measurable
            (fun r : (ℝ × ℝ) × ℝ => F ((x1, r.1.2), (r.1.1, r.2)))
            from hF.comp (by measurability))).aemeasurable
        have hRHS :
            ((u.prod u).prod (u.prod u)) S =
              ∫⁻ x1 : ℝ, ∫⁻ y2 : ℝ, ∫⁻ y1 : ℝ, ∫⁻ x2 : ℝ, F ((x1, y2), (y1, x2)) ∂u ∂u ∂u ∂u := by
          rw [← setLIntegral_one S, ← lintegral_indicator hS (fun _ => (1 : ENNReal)),
            lintegral_prod _ hF.aemeasurable]
          rw [lintegral_prod]
          · refine lintegral_congr fun x1 => lintegral_congr fun y2 => ?_
            rw [lintegral_prod (f := fun p2 : ℝ × ℝ => F ((x1, y2), p2))]
            exact (hF.comp (by measurability)).aemeasurable
          · exact (Measurable.lintegral_prod_right (show Measurable
              (fun r : (ℝ × ℝ) × (ℝ × ℝ) => F (r.1, r.2))
              from hF)).aemeasurable
        rw [← setLIntegral_one S, ← lintegral_indicator hS (fun _ => (1 : ENNReal)),
          lintegral_map hF (by measurability)]
        rw [hLHS, hLHS', ← hRHS]
      have hprod_map :
          ((u.prod u).prod (u.prod u)).map
              (Prod.map (fun p : ℝ × ℝ => p.1 * p.2) (fun p : ℝ × ℝ => p.1 * p.2)) =
            prodLaw.prod prodLaw := by
        refine (Measure.prod_eq fun s t hs ht => ?_).symm
        rw [Measure.map_apply (by measurability) (hs.prod ht)]
        have hpre :
            (Prod.map (fun p : ℝ × ℝ => p.1 * p.2) (fun p : ℝ × ℝ => p.1 * p.2)) ⁻¹' (s ×ˢ t) =
              ((fun p : ℝ × ℝ => p.1 * p.2) ⁻¹' s) ×ˢ ((fun p : ℝ × ℝ => p.1 * p.2) ⁻¹' t) := by
          ext ⟨p1, p2⟩; simp
        rw [hpre, Measure.prod_prod, Measure.map_apply (by measurability) hs,
          Measure.map_apply (by measurability) ht]
      have hcomp_q :
          (fun p : (ℝ × ℝ) × (ℝ × ℝ) => (p.1.1 * p.2.2, p.1.2 * p.2.1)) =
            (Prod.map (fun p : ℝ × ℝ => p.1 * p.2) (fun p : ℝ × ℝ => p.1 * p.2)) ∘
              (fun p : (ℝ × ℝ) × (ℝ × ℝ) => ((p.1.1, p.2.2), (p.1.2, p.2.1))) := by
        ext p <;> rfl
      rw [hcomp_q, ← Measure.map_map (by measurability) (by measurability), hcomm, hprod_map]
    have hcomp :
        (fun M : Fin 2 → Fin 2 → ℝ => (M 0 0 * M 1 1, M 0 1 * M 1 0)) =
          (fun p : (ℝ × ℝ) × (ℝ × ℝ) => (p.1.1 * p.2.2, p.1.2 * p.2.1)) ∘
            (fun M : Fin 2 → Fin 2 → ℝ => (e1 (e0 M).1, e1 (e0 M).2)) := by
      ext M <;> rfl
    rw [hcomp, ← Measure.map_map (by measurability) (by measurability), hmp.map_eq, hmap_quad]
  have hsub :
      (prodLaw.prod prodLaw).map (fun p : ℝ × ℝ => p.1 - p.2) =
        volume.withDensity (fun t => ENNReal.ofReal (det2Pdf a b t)) := by
    ext s hs
    rw [withDensity_apply _ hs, ← setLIntegral_one s,
      ← lintegral_indicator hs (fun _ => (1 : ENNReal)),
      lintegral_map (measurable_const.indicator hs) (by measurability), lintegral_prod]
    swap
    · exact ((measurable_const.indicator hs).comp (by measurability)).aemeasurable
    let g : ℝ → ENNReal := s.indicator (fun _ => (1 : ENNReal))
    have hg_meas : Measurable g := measurable_const.indicator hs
    have hpdf_meas : Measurable (fun p => ENNReal.ofReal (prodPdf a b p)) :=
      ENNReal.measurable_ofReal.comp prodPdf_measurable
    rw [hprodLaw, lintegral_withDensity_eq_lintegral_mul _ hpdf_meas]
    swap
    · exact Measurable.lintegral_prod_right (show Measurable (fun p : ℝ × ℝ => g (p.1 - p.2))
        from hg_meas.comp (by measurability))
    have hstep1 :
        (∫⁻ p1 : ℝ, ENNReal.ofReal (prodPdf a b p1) *
            ∫⁻ p2 : ℝ, g (p1 - p2) ∂(volume.withDensity (fun p => ENNReal.ofReal (prodPdf a b p))) ∂volume) =
          ∫⁻ p1 : ℝ, ∫⁻ t : ℝ,
            ENNReal.ofReal (prodPdf a b p1) * ENNReal.ofReal (prodPdf a b (p1 - t)) * g t ∂volume ∂volume := by
      refine lintegral_congr fun p1 => ?_
      rw [lintegral_withDensity_eq_lintegral_mul _ hpdf_meas
        (show Measurable (fun p2 : ℝ => g (p1 - p2)) from hg_meas.comp (by measurability))]
      dsimp only [Pi.mul_apply]
      rw [← lintegral_const_mul _ (show Measurable (fun p2 : ℝ => ENNReal.ofReal (prodPdf a b p2) * g (p1 - p2))
        from hpdf_meas.mul (hg_meas.comp (by measurability)))]
      have htrans := lintegral_sub_left_eq_self (μ := volume)
        (fun t => ENNReal.ofReal (prodPdf a b p1) * (ENNReal.ofReal (prodPdf a b (p1 - t)) * g t)) p1
      simp only [sub_sub_cancel] at htrans
      rw [htrans]
      refine lintegral_congr fun t => ?_
      ring
    dsimp only [Pi.mul_apply]
    rw [hstep1, lintegral_lintegral_swap]
    swap
    · exact ((hpdf_meas.comp measurable_fst).mul
        (hpdf_meas.comp (measurable_fst.sub measurable_snd)) |>.mul
        (hg_meas.comp measurable_snd)).aemeasurable
    rw [← lintegral_indicator hs]
    refine lintegral_congr fun t => ?_
    rw [lintegral_mul_const _ (show Measurable
      (fun x : ℝ => ENNReal.ofReal (prodPdf a b x) * ENNReal.ofReal (prodPdf a b (x - t)))
      from hpdf_meas.mul (hpdf_meas.comp (by measurability)))]
    have hinner_eq :
        (∫⁻ p1 : ℝ, ENNReal.ofReal (prodPdf a b p1) * ENNReal.ofReal (prodPdf a b (p1 - t)) ∂volume) =
          ENNReal.ofReal (det2Pdf a b t) := by
      have hmul_eq :
          (fun p1 : ℝ => ENNReal.ofReal (prodPdf a b p1) * ENNReal.ofReal (prodPdf a b (p1 - t))) =
            fun p1 => (Set.Icc (a ^ 2) (b ^ 2)).indicator
              (fun p => ENNReal.ofReal (prodPdf a b p * prodPdf a b (p - t))) p1 := by
        ext p1
        by_cases hp1 : p1 ∈ Set.Icc (a ^ 2) (b ^ 2)
        · rw [Set.indicator_of_mem hp1, ENNReal.ofReal_mul (prodPdf_nonneg ha hab)]
        · have h0 : prodPdf a b p1 = 0 := by unfold prodPdf; rw [if_neg hp1]
          rw [Set.indicator_of_notMem hp1, h0, ENNReal.ofReal_zero, zero_mul]
      rw [hmul_eq, lintegral_indicator measurableSet_Icc]
      have hint_on : IntegrableOn (fun p => prodPdf a b p * prodPdf a b (p - t))
          (Set.Icc (a ^ 2) (b ^ 2)) volume := by
        have hb : 0 < b := ha.trans hab
        have hbd : ∃ C : ℝ, ∀ p : ℝ, ‖prodPdf a b p‖ ≤ C := by
          refine ⟨Real.log (b / a) / (b - a) ^ 2, fun p => ?_⟩
          rw [Real.norm_eq_abs, abs_of_nonneg (prodPdf_nonneg ha hab)]
          unfold prodPdf
          split_ifs with hp
          · refine div_le_div_of_nonneg_right (Real.log_le_log ?_ ?_) (sq_nonneg _)
            · exact lt_min (div_pos (by linarith [sq_pos_of_pos ha, hp.1]) (sq_pos_of_pos ha))
                (div_pos (sq_pos_of_pos hb) (by linarith [sq_pos_of_pos ha, hp.1]))
            · by_cases hle : p ≤ a * b
              · refine (min_le_left _ _).trans ?_
                rw [div_le_div_iff₀ (sq_pos_of_pos ha) ha]; nlinarith
              · refine (min_le_right _ _).trans ?_
                have := le_of_not_ge hle
                rw [div_le_div_iff₀ (by linarith [sq_pos_of_pos ha, hp.1]) ha]; nlinarith
          · exact div_nonneg (Real.log_nonneg (by rw [le_div_iff₀ ha, one_mul]; exact hab.le))
              (sq_nonneg _)
        rcases hbd with ⟨C, hC⟩
        have hint1 := (prodPdf_integrable ha hab).integrableOn (s := Set.Icc (a ^ 2) (b ^ 2))
        refine (hint1.const_mul C).mono'
          ((prodPdf_measurable.mul (prodPdf_measurable.comp (measurable_id.sub measurable_const))).aestronglyMeasurable.restrict)
          (Eventually.of_forall fun p => ?_)
        rw [Real.norm_eq_abs, abs_mul]
        calc |prodPdf a b p| * |prodPdf a b (p - t)|
            ≤ |prodPdf a b p| * C := mul_le_mul_of_nonneg_left (hC (p - t)) (abs_nonneg _)
          _ = C * prodPdf a b p := by
            rw [abs_of_nonneg (prodPdf_nonneg ha hab), mul_comm]
      rw [← ofReal_integral_eq_lintegral_ofReal hint_on]
      · rfl
      · exact ae_restrict_of_forall_mem measurableSet_Icc fun p _ =>
          mul_nonneg (prodPdf_nonneg ha hab) (prodPdf_nonneg ha hab)
    rw [hinner_eq]
    by_cases hts : t ∈ s
    · simp [g, hts]
    · simp [g, hts]
  have hdet_comp :
      (fun M : Fin 2 → Fin 2 → ℝ => Matrix.det (Matrix.of M)) =
        (fun p : ℝ × ℝ => p.1 - p.2) ∘
          (fun M : Fin 2 → Fin 2 → ℝ => (M 0 0 * M 1 1, M 0 1 * M 1 0)) := by
    ext M
    exact Matrix.det_fin_two (Matrix.of M)
  unfold detLaw
  rw [hdet_comp, ← Measure.map_map (by measurability) (by measurability),
    hpair_law, hsub]

theorem main_proof :
    ∀ a b : ℝ, 0 < a → a < b →
      (∀ n : ℕ, 1 ≤ n →
        IsProbabilityMeasure (matrixLaw n a b) ∧
        IsProbabilityMeasure (detLaw n a b) ∧
        matrixLaw n a b (entryCube n a b) = 1 ∧
        (∃ Mmin ∈ vertexCube n a b, ∃ Mmax ∈ vertexCube n a b,
          ∀ M ∈ entryCube n a b,
            Matrix.det (Matrix.of Mmin) ≤ Matrix.det (Matrix.of M) ∧
            Matrix.det (Matrix.of M) ≤ Matrix.det (Matrix.of Mmax)) ∧
        (∫ M : Fin n → Fin n → ℝ, (Matrix.det (Matrix.of M)) ^ 2 ∂(matrixLaw n a b) =
          (Nat.factorial n : ℝ) * ((b - a) ^ 2 / 12) ^ (n - 1) *
            ((b - a) ^ 2 / 12 + (n : ℝ) * ((a + b) / 2) ^ 2))) ∧
      (∀ n : ℕ, 2 ≤ n →
        detLaw n a b = (detLaw n a b).map Neg.neg ∧
        (∫ M : Fin n → Fin n → ℝ, Matrix.det (Matrix.of M) ∂(matrixLaw n a b) = 0) ∧
        (∀ Mmax ∈ entryCube n a b,
          (∀ M ∈ entryCube n a b, Matrix.det (Matrix.of M) ≤ Matrix.det (Matrix.of Mmax)) →
          ∃ Mmin ∈ vertexCube n a b,
            Matrix.det (Matrix.of Mmin) = -Matrix.det (Matrix.of Mmax) ∧
            ∀ M ∈ entryCube n a b, Matrix.det (Matrix.of Mmin) ≤ Matrix.det (Matrix.of M))) ∧
      ((∀ M ∈ entryCube 2 a b,
          -(b ^ 2 - a ^ 2) ≤ Matrix.det (Matrix.of M) ∧
          Matrix.det (Matrix.of M) ≤ b ^ 2 - a ^ 2) ∧
        (∃ Mmin ∈ vertexCube 2 a b, Matrix.det (Matrix.of Mmin) = -(b ^ 2 - a ^ 2)) ∧
        (∃ Mmax ∈ vertexCube 2 a b, Matrix.det (Matrix.of Mmax) = b ^ 2 - a ^ 2) ∧
        (∀ t : ℝ, 0 ≤ det2Pdf a b t) ∧
        (∀ t : ℝ, det2Pdf a b (-t) = det2Pdf a b t) ∧
        (∀ t : ℝ, b ^ 2 - a ^ 2 ≤ |t| → det2Pdf a b t = 0) ∧
        detLaw 2 a b = volume.withDensity (fun t => ENNReal.ofReal (det2Pdf a b t))) := by
  intro a b ha hab
  refine ⟨fun n hn => ?_, fun n hn => ?_, ?_⟩
  · exact ⟨matrixLaw_isProbability hab, detLaw_isProbability hab, matrixLaw_entryCube_eq_one hab,
      exists_vertex_extrema hab, det_sq_integral hn hab⟩
  · exact ⟨detLaw_symmetric hn hab, det_integral_zero hn hab, min_eq_neg_max hn hab⟩
  · obtain ⟨h1, h2, h3⟩ := two_by_two_bounds ha hab
    exact ⟨h1, h2, h3, fun t => det2Pdf_nonneg ha hab, fun t => det2Pdf_even,
      fun t ht => det2Pdf_support ha hab ht, detLaw_two_eq_withDensity ha hab⟩

end MO153545Proof

theorem OMA.solution : type_of% @OMA.S_mo_153545.main := MO153545Proof.main_proof
