import OMAStatements.S_mo_492751

namespace OMAProof_mo_492751

open MeasureTheory ProbabilityTheory OMA.S_mo_492751
open scoped ENNReal NNReal RealInnerProductSpace Matrix

/-! ### Section 1: Basic Gram identities and measurability -/

private lemma gram_apply {n N : ℕ} (A : Mat n N) (S : Finset (Fin N)) (i j : Fin n) :
    OMA.S_mo_492751.gram A S i j = ∑ k ∈ S, A i k * A j k := by
  simp only [OMA.S_mo_492751.gram, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply]
  have h1 : ∀ k : Fin N,
      (∑ l : Fin N, (if k = l then (if k ∈ S then (1 : ℝ) else 0) else 0) * A j l) =
        (if k ∈ S then 1 else 0) * A j k := by
    intro k
    rw [Finset.sum_eq_single k]
    · simp
    · intro b _ hb; simp [Ne.symm hb]
    · intro hk; exact absurd (Finset.mem_univ k) hk
  simp_rw [h1]
  have h2 : ∀ k : Fin N, A i k * ((if k ∈ S then (1 : ℝ) else 0) * A j k) =
      if k ∈ S then A i k * A j k else 0 := by
    intro k; split_ifs <;> ring
  simp_rw [h2, ← Finset.sum_filter]
  congr 1
  ext k
  simp

private lemma gram_univ {n N : ℕ} (A : Mat n N) :
    OMA.S_mo_492751.gram A Finset.univ = A * Aᵀ := by
  ext i j
  rw [gram_apply, Matrix.mul_apply]
  simp [Matrix.transpose_apply]

private lemma gram_symm {n N : ℕ} (A : Mat n N) (S : Finset (Fin N)) :
    (OMA.S_mo_492751.gram A S)ᵀ = OMA.S_mo_492751.gram A S := by
  ext i j
  simp [gram_apply, mul_comm]

private lemma quad_gram {n N : ℕ} (A : Mat n N) (S : Finset (Fin N)) (v : Vec n) :
    v ⬝ᵥ (OMA.S_mo_492751.gram A S *ᵥ v) = ∑ k ∈ S, ((Aᵀ *ᵥ v) k) ^ 2 := by
  simp only [dotProduct, Matrix.mulVec, gram_apply, Matrix.transpose_apply]
  calc
    ∑ i : Fin n, v i * ∑ j : Fin n, (∑ k ∈ S, A i k * A j k) * v j
      = ∑ i : Fin n, ∑ j : Fin n, ∑ k ∈ S, (v i * A i k) * (v j * A j k) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => by ring
    _ = ∑ k ∈ S, ∑ i : Fin n, ∑ j : Fin n, (v i * A i k) * (v j * A j k) := by
          trans ∑ i : Fin n, ∑ k ∈ S, ∑ j : Fin n, (v i * A i k) * (v j * A j k)
          · refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
          · exact Finset.sum_comm
    _ = ∑ k ∈ S, (∑ i : Fin n, A i k * v i) ^ 2 := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [sq, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring

private lemma continuous_raw {n N : ℕ} : Continuous (raw (n := n) (N := N)) := by
  refine continuous_matrix fun i j => ?_
  exact (EuclideanSpace.proj j).continuous.comp (continuous_apply i)

private lemma continuous_gram_raw {n N : ℕ} (S : Finset (Fin N)) :
    Continuous (fun rows : Fin n → E N => OMA.S_mo_492751.gram (raw rows) S) := by
  unfold OMA.S_mo_492751.gram
  have h1 : Continuous (fun rows : Fin n → E N => (raw rows)ᵀ) := continuous_raw.matrix_transpose
  exact continuous_raw.matrix_mul (continuous_const.matrix_mul h1)

private lemma measurable_subsetCost_raw {n N : ℕ} (u : Vec n) (S : Finset (Fin N)) :
    Measurable (fun rows : Fin n → E N => subsetCost (raw rows) u S) := by
  unfold subsetCost
  have hdet_c : Continuous (fun rows : Fin n → E N => (OMA.S_mo_492751.gram (raw rows) S).det) :=
    (continuous_gram_raw S).matrix_det
  have hdet : Measurable (fun rows : Fin n → E N => (OMA.S_mo_492751.gram (raw rows) S).det) :=
    hdet_c.measurable
  refine Measurable.ite (measurableSet_eq_fun hdet measurable_const) measurable_const ?_
  have hinv_entry : ∀ i j : Fin n,
      Measurable (fun rows : Fin n → E N => (OMA.S_mo_492751.gram (raw rows) S)⁻¹ i j) := by
    intro i j
    have heq : (fun rows : Fin n → E N => (OMA.S_mo_492751.gram (raw rows) S)⁻¹ i j) =
        fun rows => ((OMA.S_mo_492751.gram (raw rows) S).det)⁻¹ *
          (OMA.S_mo_492751.gram (raw rows) S).adjugate i j := by
      ext rows
      simp [Matrix.inv_def, smul_eq_mul]
    rw [heq]
    have hadj_c : Continuous (fun rows : Fin n → E N =>
        (OMA.S_mo_492751.gram (raw rows) S).adjugate i j) := by
      simp only [Matrix.adjugate_apply]
      have hupd : Continuous (fun rows : Fin n → E N =>
          (OMA.S_mo_492751.gram (raw rows) S).updateRow j (Pi.single i 1)) := by
        refine continuous_matrix fun r c => ?_
        by_cases hr : r = j
        · subst hr; simp [Matrix.updateRow_self]; exact continuous_const
        · simp [Matrix.updateRow_ne hr]
          exact (continuous_gram_raw S).matrix_elem r c
      exact hupd.matrix_det
    exact (measurable_inv.comp hdet).mul hadj_c.measurable
  have hquad : Measurable (fun rows : Fin n → E N =>
      u ⬝ᵥ ((OMA.S_mo_492751.gram (raw rows) S)⁻¹ *ᵥ u)) := by
    simp only [dotProduct, Matrix.mulVec]
    refine Finset.measurable_sum _ fun i _ => measurable_const.mul ?_
    refine Finset.measurable_sum _ fun j _ => (hinv_entry i j).mul measurable_const
  exact ENNReal.measurable_ofReal.comp (measurable_const.mul hquad)

private lemma measurable_bestCost_raw {n N : ℕ} (u : Vec n) :
    Measurable (fun rows : Fin n → E N => bestCost (raw rows) u) := by
  unfold bestCost
  exact Measurable.iInf fun S => measurable_subsetCost_raw u S.val

/-! ### Section 2: Orthogonal invariance (`expected N u = expected N v`) -/

private lemma exists_orthogonal_map_vec {n : ℕ} (u v : Vec n)
    (hu : (∑ i, (u i) ^ 2) = 1) (hv : (∑ i, (v i) ^ 2) = 1) :
    ∃ Q : Mat n n, Q * Qᵀ = 1 ∧ Qᵀ * Q = 1 ∧ Qᵀ *ᵥ u = v := by
  by_cases huv : u = v
  · subst huv
    exact ⟨1, by simp, by simp, by simp⟩
  · let w : Vec n := fun i => u i - v i
    let c : ℝ := ∑ i, (w i) ^ 2
    have hc_pos : 0 < c := by
      have hne : ∃ i, w i ≠ 0 := by
        by_contra h
        push Not at h
        apply huv
        ext i
        linarith [h i]
      rcases hne with ⟨i₀, hi₀⟩
      exact Finset.sum_pos' (fun i _ => sq_nonneg _) ⟨i₀, Finset.mem_univ i₀, sq_pos_of_ne_zero hi₀⟩
    have hc_ne : c ≠ 0 := hc_pos.ne'
    let Q : Mat n n := 1 - (2 / c) • Matrix.vecMulVec w w
    have hQ_symm : Qᵀ = Q := by
      ext i j
      simp [Q, Matrix.vecMulVec_apply, Matrix.one_apply, eq_comm, mul_comm]
    have hwu : w ⬝ᵥ u = c / 2 := by
      have hc_eq : c = 2 - 2 * (u ⬝ᵥ v) := by
        calc
          c = ∑ i, (u i - v i) ^ 2 := rfl
          _ = ∑ i, ((u i) ^ 2 + (v i) ^ 2 - 2 * (u i * v i)) :=
                Finset.sum_congr rfl fun i _ => by ring
          _ = (∑ i, (u i) ^ 2) + (∑ i, (v i) ^ 2) - 2 * (∑ i, u i * v i) := by
                simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum]
          _ = 2 - 2 * (u ⬝ᵥ v) := by rw [hu, hv, dotProduct]; ring
      have hwu_eq : w ⬝ᵥ u = 1 - u ⬝ᵥ v := by
        calc
          w ⬝ᵥ u = ∑ i, (u i - v i) * u i := rfl
          _ = ∑ i, ((u i) ^ 2 - u i * v i) := Finset.sum_congr rfl fun i _ => by ring
          _ = (∑ i, (u i) ^ 2) - (u ⬝ᵥ v) := by rw [Finset.sum_sub_distrib, dotProduct]
          _ = 1 - u ⬝ᵥ v := by rw [hu]
      linarith
    have hQQ : Q * Q = 1 := by
      ext i j
      have hww : ∑ k : Fin n, w k * w k = c := by
        refine Finset.sum_congr rfl fun k _ => by ring
      simp only [Q, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
        Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
        smul_eq_mul]
      have hM : (Matrix.vecMulVec w w * Matrix.vecMulVec w w) i j = c * (w i * w j) := by
        simp only [Matrix.mul_apply, Matrix.vecMulVec_apply]
        calc
          ∑ k : Fin n, w i * w k * (w k * w j)
            = (∑ k : Fin n, w k * w k) * (w i * w j) := by
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun k _ => by ring
          _ = c * (w i * w j) := by rw [hww]
      rw [hM, Matrix.vecMulVec_apply]
      field_simp [hc_ne]
      ring
    refine ⟨Q, ?_, ?_, ?_⟩
    · rw [hQ_symm]; exact hQQ
    · rw [hQ_symm]; exact hQQ
    · rw [hQ_symm]
      ext i
      simp only [Q, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Pi.sub_apply,
        Pi.smul_apply, smul_eq_mul]
      have hmv : (Matrix.vecMulVec w w *ᵥ u) i = (w ⬝ᵥ u) * w i := by
        simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => by ring
      rw [hmv, hwu]
      have h2 : (2 / c) * (c / 2) = 1 := by field_simp [hc_ne]
      rw [← mul_assoc, h2, one_mul]
      simp [w]

private noncomputable def flattenEquiv (n N : ℕ) :
    (Fin n → E N) ≃ᵐ EuclideanSpace ℝ (Fin n × Fin N) where
  toFun rows := WithLp.toLp 2 (fun p : Fin n × Fin N => rows p.1 p.2)
  invFun x := fun i => WithLp.toLp 2 (fun j => x (i, j))
  left_inv rows := by ext i j; rfl
  right_inv x := by ext ⟨i, j⟩; rfl
  measurable_toFun := by
    have hcont : Continuous (fun rows : Fin n → E N =>
        WithLp.toLp 2 (fun p : Fin n × Fin N => rows p.1 p.2)) :=
      (PiLp.continuous_toLp 2 _).comp (continuous_pi fun p =>
        (EuclideanSpace.proj p.2).continuous.comp (continuous_apply p.1))
    exact hcont.measurable
  measurable_invFun := by
    have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin n × Fin N) =>
        fun i : Fin n => WithLp.toLp 2 (fun j : Fin N => x (i, j))) :=
      continuous_pi fun i =>
        (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j =>
          (EuclideanSpace.proj (i, j)).continuous)
    exact hcont.measurable

private lemma map_flatten_rowLaw (n N : ℕ) :
    (rowLaw n N).map (flattenEquiv n N) = stdGaussian (EuclideanSpace ℝ (Fin n × Fin N)) := by
  apply Measure.ext_of_charFun
  ext t
  rw [charFun_apply, charFun_stdGaussian,
    integral_map (flattenEquiv n N).measurable.aemeasurable
      (Continuous.aestronglyMeasurable (by fun_prop))]
  simp only [rowLaw]
  have hinner : ∀ rows : Fin n → E N,
      ⟪flattenEquiv n N rows, t⟫ =
        ∑ i : Fin n, ⟪rows i, WithLp.toLp 2 (fun j => t (i, j))⟫ := by
    intro rows
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, flattenEquiv,
      MeasurableEquiv.coe_mk, Equiv.coe_fn_mk, Fintype.sum_prod_type]
  have hfun : (fun rows : Fin n → E N => Complex.exp (↑⟪flattenEquiv n N rows, t⟫ * Complex.I)) =
      fun rows => ∏ i : Fin n,
        Complex.exp (↑⟪rows i, WithLp.toLp 2 (fun j => t (i, j))⟫ * Complex.I) := by
    ext rows
    rw [hinner, Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum]
  rw [hfun, integral_fin_nat_prod_eq_prod
    (f := fun (i : Fin n) (x : E N) =>
      Complex.exp (↑⟪x, WithLp.toLp 2 (fun j => t (i, j))⟫ * Complex.I))]
  have hfac : ∀ i : Fin n,
      (∫ x : E N, Complex.exp (↑⟪x, WithLp.toLp 2 (fun j => t (i, j))⟫ * Complex.I)
        ∂ stdGaussian (E N)) =
      Complex.exp (-((∑ j : Fin N, (t (i, j)) ^ 2 : ℝ) : ℂ) / 2) := by
    intro i
    rw [← charFun_apply, charFun_stdGaussian, ← Complex.ofReal_pow,
      EuclideanSpace.real_norm_sq_eq]
  simp_rw [hfac, ← Complex.exp_sum]
  congr 1
  rw [← Complex.ofReal_pow, EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type]
  simp only [Finset.sum_div, Finset.sum_neg_distrib, Complex.ofReal_sum, neg_div]

private noncomputable def orthoRowIso {n N : ℕ} (Q : Mat n n)
    (hQTQ : Qᵀ * Q = 1) (hQQT : Q * Qᵀ = 1) :
    EuclideanSpace ℝ (Fin n × Fin N) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n × Fin N) := by
  let f : EuclideanSpace ℝ (Fin n × Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin n × Fin N) :=
    { toFun := fun x => WithLp.toLp 2 (fun p : Fin n × Fin N => ∑ k : Fin n, Q p.1 k * x (k, p.2))
      map_add' := fun x y => by
        ext ⟨i, j⟩
        simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun r x => by
        ext ⟨i, j⟩
        simp [Finset.mul_sum, mul_left_comm] }
  let g : EuclideanSpace ℝ (Fin n × Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin n × Fin N) :=
    { toFun := fun x => WithLp.toLp 2 (fun p : Fin n × Fin N => ∑ k : Fin n, Qᵀ p.1 k * x (k, p.2))
      map_add' := fun x y => by
        ext ⟨i, j⟩
        simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun r x => by
        ext ⟨i, j⟩
        simp [Finset.mul_sum, mul_left_comm] }
  have hgf : ∀ x, g (f x) = x := by
    intro x
    ext ⟨i, j⟩
    simp only [f, g, LinearMap.coe_mk, AddHom.coe_mk, PiLp.toLp_apply]
    calc
      ∑ k : Fin n, Qᵀ i k * ∑ l : Fin n, Q k l * x (l, j)
        = ∑ l : Fin n, (∑ k : Fin n, Qᵀ i k * Q k l) * x (l, j) := by
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun l _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun k _ => by ring
      _ = ∑ l : Fin n, ((Qᵀ * Q) i l) * x (l, j) := by
            refine Finset.sum_congr rfl fun l _ => by rw [Matrix.mul_apply]
      _ = x (i, j) := by
            rw [hQTQ]
            simp [Matrix.one_apply]
  have hfg : ∀ x, f (g x) = x := by
    intro x
    ext ⟨i, j⟩
    simp only [f, g, LinearMap.coe_mk, AddHom.coe_mk, PiLp.toLp_apply]
    calc
      ∑ k : Fin n, Q i k * ∑ l : Fin n, Qᵀ k l * x (l, j)
        = ∑ l : Fin n, (∑ k : Fin n, Q i k * Qᵀ k l) * x (l, j) := by
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun l _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun k _ => by ring
      _ = ∑ l : Fin n, ((Q * Qᵀ) i l) * x (l, j) := by
            refine Finset.sum_congr rfl fun l _ => by rw [Matrix.mul_apply]
      _ = x (i, j) := by
            rw [hQQT]
            simp [Matrix.one_apply]
  refine ⟨LinearEquiv.ofLinearMap f g (LinearMap.ext hfg) (LinearMap.ext hgf), ?_⟩
  intro x
  have hsq : ‖f x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
      Fintype.sum_prod_type_right, Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [f, LinearMap.coe_mk, AddHom.coe_mk, PiLp.toLp_apply, sq]
    calc
      ∑ i : Fin n, (∑ k : Fin n, Q i k * x (k, j)) * (∑ l : Fin n, Q i l * x (l, j))
        = ∑ k : Fin n, ∑ l : Fin n, (∑ i : Fin n, Qᵀ k i * Q i l) * (x (k, j) * x (l, j)) := by
            trans ∑ i : Fin n, ∑ k : Fin n, ∑ l : Fin n, (Q i k * x (k, j)) * (Q i l * x (l, j))
            · refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun k _ => Finset.mul_sum _ _ _
            · rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun l _ => ?_
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun i _ => by simp [Matrix.transpose_apply]; ring
      _ = ∑ k : Fin n, ∑ l : Fin n, (1 : Mat n n) k l * (x (k, j) * x (l, j)) := by
            refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
            rw [← Matrix.mul_apply, hQTQ]
      _ = ∑ k : Fin n, x (k, j) * x (k, j) := by
            refine Finset.sum_congr rfl fun k _ => by simp [Matrix.one_apply]
  have hnn1 : 0 ≤ ‖f x‖ := norm_nonneg _
  have hnn2 : 0 ≤ ‖x‖ := norm_nonneg _
  change ‖f x‖ = ‖x‖
  nlinarith

private noncomputable def rowAct {n N : ℕ} (Q : Mat n n) (rows : Fin n → E N) : Fin n → E N :=
  fun i => WithLp.toLp 2 (fun j => ∑ k : Fin n, Q i k * rows k j)

private lemma measurePreserving_rowAct {n N : ℕ} (Q : Mat n n)
    (hQTQ : Qᵀ * Q = 1) (hQQT : Q * Qᵀ = 1) :
    MeasurePreserving (rowAct Q) (rowLaw n N) (rowLaw n N) := by
  let Φ := orthoRowIso (N := N) Q hQTQ hQQT
  have hcomp : rowAct Q = (flattenEquiv n N).symm ∘ Φ ∘ flattenEquiv n N := by
    ext rows i j
    simp [rowAct, flattenEquiv, Φ, orthoRowIso]
  have hmeas : Measurable (rowAct (N := N) Q) := by
    rw [hcomp]
    exact (flattenEquiv n N).symm.measurable.comp
      (Φ.continuous.measurable.comp (flattenEquiv n N).measurable)
  refine ⟨hmeas, ?_⟩
  rw [hcomp, ← Measure.map_map (flattenEquiv n N).symm.measurable
      (Φ.continuous.measurable.comp (flattenEquiv n N).measurable),
    ← Measure.map_map Φ.continuous.measurable (flattenEquiv n N).measurable,
    map_flatten_rowLaw, stdGaussian_map Φ, ← map_flatten_rowLaw,
    Measure.map_map (flattenEquiv n N).symm.measurable (flattenEquiv n N).measurable]
  simp

private lemma raw_rowAct {n N : ℕ} (Q : Mat n n) (rows : Fin n → E N) :
    raw (rowAct Q rows) = Q * raw rows := by
  ext i j
  simp [raw, rowAct, Matrix.mul_apply]

private lemma bestCost_ortho_mul {n N : ℕ} (Q : Mat n n)
    (hQQT : Q * Qᵀ = 1) (hQTQ : Qᵀ * Q = 1) (A : Mat n N) (u v : Vec n)
    (hQu : Qᵀ *ᵥ u = v) :
    bestCost (Q * A) u = bestCost A v := by
  unfold bestCost
  refine iInf_congr fun S => ?_
  unfold subsetCost
  have hgram : OMA.S_mo_492751.gram (Q * A) S.val = Q * OMA.S_mo_492751.gram A S.val * Qᵀ := by
    simp only [OMA.S_mo_492751.gram, Matrix.transpose_mul, Matrix.mul_assoc]
  have hdetQ_sq : Q.det * Q.det = 1 := by
    have h1 : (Q * Qᵀ).det = 1 := by rw [hQQT, Matrix.det_one]
    rw [Matrix.det_mul, Matrix.det_transpose] at h1
    exact h1
  have hdet : (OMA.S_mo_492751.gram (Q * A) S.val).det = (OMA.S_mo_492751.gram A S.val).det := by
    rw [hgram, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
    calc
      Q.det * (OMA.S_mo_492751.gram A S.val).det * Q.det
        = (Q.det * Q.det) * (OMA.S_mo_492751.gram A S.val).det := by ring
      _ = (OMA.S_mo_492751.gram A S.val).det := by rw [hdetQ_sq, one_mul]
  rw [hdet]
  split_ifs with h0
  · rfl
  · congr 2
    have hinv : (OMA.S_mo_492751.gram (Q * A) S.val)⁻¹ =
        Q * (OMA.S_mo_492751.gram A S.val)⁻¹ * Qᵀ := by
      rw [hgram]
      refine Matrix.inv_eq_right_inv ?_
      have hM : OMA.S_mo_492751.gram A S.val * (OMA.S_mo_492751.gram A S.val)⁻¹ = 1 :=
        Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h0)
      calc
        Q * OMA.S_mo_492751.gram A S.val * Qᵀ * (Q * (OMA.S_mo_492751.gram A S.val)⁻¹ * Qᵀ)
          = Q * OMA.S_mo_492751.gram A S.val * (Qᵀ * Q) *
              (OMA.S_mo_492751.gram A S.val)⁻¹ * Qᵀ := by simp only [Matrix.mul_assoc]
        _ = Q * (OMA.S_mo_492751.gram A S.val * (OMA.S_mo_492751.gram A S.val)⁻¹) * Qᵀ := by
              rw [hQTQ, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = Q * Qᵀ := by rw [hM, Matrix.mul_one]
        _ = 1 := hQQT
    rw [hinv]
    calc
      u ⬝ᵥ ((Q * (OMA.S_mo_492751.gram A S.val)⁻¹ * Qᵀ) *ᵥ u)
        = u ⬝ᵥ (Q *ᵥ ((OMA.S_mo_492751.gram A S.val)⁻¹ *ᵥ (Qᵀ *ᵥ u))) := by
            rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      _ = (Qᵀ *ᵥ u) ⬝ᵥ ((OMA.S_mo_492751.gram A S.val)⁻¹ *ᵥ (Qᵀ *ᵥ u)) := by
            rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
      _ = v ⬝ᵥ ((OMA.S_mo_492751.gram A S.val)⁻¹ *ᵥ v) := by rw [hQu]

private lemma expected_eq_of_unit {n N : ℕ} (u v : Vec n)
    (hu : (∑ i, (u i) ^ 2) = 1) (hv : (∑ i, (v i) ^ 2) = 1) :
    expected N u = expected N v := by
  rcases exists_orthogonal_map_vec u v hu hv with ⟨Q, hQQT, hQTQ, hQu⟩
  unfold expected
  have hmp := measurePreserving_rowAct (N := N) Q hQTQ hQQT
  have h1 := hmp.lintegral_comp (measurable_bestCost_raw u)
  rw [← h1]
  refine lintegral_congr fun rows => ?_
  rw [raw_rowAct]
  exact bestCost_ortho_mul Q hQQT hQTQ (raw rows) u v hQu

/-! ### Section 3: Cauchy–Binet formula and double counting -/

private noncomputable def gramOn {m : ℕ} {ι : Type*} [DecidableEq ι]
    (A : Matrix (Fin m) ι ℝ) (S : Finset ι) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j => ∑ k ∈ S, A i k * A j k

private lemma gramOn_eq_gram {m N : ℕ} (A : Mat m N) (S : Finset (Fin N)) :
    gramOn A S = OMA.S_mo_492751.gram A S := by
  ext i j
  simp [gramOn, gram_apply]

private lemma det_gramOn_eq_sq {m : ℕ} {ι : Type*} [DecidableEq ι]
    (A : Matrix (Fin m) ι ℝ) (S : Finset ι) (e : Fin m ≃ S) :
    (gramOn A S).det = ((A.submatrix id (fun j => (e j).val)).det) ^ 2 := by
  have hM : gramOn A S =
      (A.submatrix id (fun j => (e j).val)) * (A.submatrix id (fun j => (e j).val))ᵀ := by
    ext i j
    simp only [gramOn, Matrix.of_apply, Matrix.mul_apply, Matrix.submatrix_apply, id_eq,
      Matrix.transpose_apply]
    rw [← Finset.sum_coe_sort S (fun k => A i k * A j k)]
    exact (Equiv.sum_comp e (fun k : S => A i k.val * A j k.val)).symm
  rw [hM, Matrix.det_mul, Matrix.det_transpose, sq]

private lemma det_gramOn_nonneg {m : ℕ} {ι : Type*} [DecidableEq ι]
    (A : Matrix (Fin m) ι ℝ) (S : Finset ι) (hS : S.card = m) :
    0 ≤ (gramOn A S).det := by
  let e : Fin m ≃ S := Fintype.equivOfCardEq (by simp [hS])
  rw [det_gramOn_eq_sq A S e]
  exact sq_nonneg _

private lemma cauchy_binet {m : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix (Fin m) ι ℝ) :
    (A * Aᵀ).det = ∑ S ∈ Finset.powersetCard m Finset.univ, (gramOn A S).det := by
  have hexp : (A * Aᵀ).det =
      ∑ f : Fin m → ι, (∏ i : Fin m, A i (f i)) * (Matrix.of (fun i j => A i (f j))).det := by
    rw [Matrix.det_apply]
    simp_rw [Matrix.mul_apply, Matrix.transpose_apply]
    have hprod : ∀ σ : Equiv.Perm (Fin m),
        (∏ i : Fin m, ∑ k : ι, A (σ i) k * A i k) =
          ∑ f : Fin m → ι, ∏ i : Fin m, (A (σ i) (f i) * A i (f i)) := by
      intro σ
      exact Fintype.prod_sum (fun i k => A (σ i) k * A i k)
    simp_rw [Units.smul_def, zsmul_eq_mul, hprod, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun f _ => ?_
    have hdet_eq : (Matrix.of (fun i j => A i (f j))).det =
        ∑ σ : Equiv.Perm (Fin m), (Equiv.Perm.sign σ : ℝ) * ∏ i : Fin m, A (σ i) (f i) := by
      rw [Matrix.det_apply]
      refine Finset.sum_congr rfl fun σ _ => by
        rw [Units.smul_def, zsmul_eq_mul]
        rfl
    rw [hdet_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Finset.prod_mul_distrib]
    ring
  rw [hexp]
  have hzero : ∀ f : Fin m → ι, ¬ Function.Injective f →
      (∏ i : Fin m, A i (f i)) * (Matrix.of (fun i j => A i (f j))).det = 0 := by
    intro f hf
    rw [Function.Injective] at hf
    push Not at hf
    rcases hf with ⟨i₁, i₂, hfeq, hne⟩
    have hdet0 : (Matrix.of (fun i j => A i (f j))).det = 0 := by
      refine Matrix.det_zero_of_column_eq hne (fun i => ?_)
      simp [hfeq]
    rw [hdet0, mul_zero]
  rw [← Finset.sum_filter_of_ne (p := fun f : Fin m → ι => Function.Injective f) (by
    intro f _ hne
    by_contra hni
    exact hne (hzero f hni))]
  rw [← Finset.sum_fiberwise_of_maps_to
    (g := fun f : Fin m → ι => Finset.univ.image f)
    (t := Finset.powersetCard m Finset.univ)
    (by
      intro f hf
      rw [Finset.mem_filter] at hf
      rw [Finset.mem_powersetCard]
      exact ⟨Finset.subset_univ _, by rw [Finset.card_image_of_injective _ hf.2, Finset.card_fin]⟩)]
  refine Finset.sum_congr rfl fun S hS => ?_
  rw [Finset.mem_powersetCard] at hS
  let e : Fin m ≃ S := Fintype.equivOfCardEq (by simp [hS.2])
  let B : Matrix (Fin m) (Fin m) ℝ := A.submatrix id (fun j => (e j).val)
  rw [det_gramOn_eq_sq A S e]
  have hbij_sum :
      (∑ f ∈ (Finset.univ.filter (fun f : Fin m → ι => Function.Injective f)).filter
          (fun f => Finset.univ.image f = S),
        (∏ i : Fin m, A i (f i)) * (Matrix.of (fun i j => A i (f j))).det) =
      ∑ τ : Equiv.Perm (Fin m),
        (∏ i : Fin m, A i (e (τ i)).val) * ((Equiv.Perm.sign τ : ℤ) • B.det) := by
    refine (Finset.sum_bij (fun (τ : Equiv.Perm (Fin m)) _ => fun i => (e (τ i)).val)
      (by
        intro τ _
        rw [Finset.mem_filter, Finset.mem_filter]
        refine ⟨⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · exact Subtype.val_injective.comp (e.injective.comp τ.injective)
        · ext x
          simp only [Finset.mem_image, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨i, rfl⟩; exact (e (τ i)).2
          · intro hx
            refine ⟨τ.symm (e.symm ⟨x, hx⟩), ?_⟩
            simp)
      (by
        intro τ₁ _ τ₂ _ h
        ext i
        have hi := congr_fun h i
        exact congr_arg Fin.val (e.injective (Subtype.ext hi)))
      (by
        intro f hf
        rw [Finset.mem_filter, Finset.mem_filter] at hf
        rcases hf with ⟨⟨_, hinj⟩, himg⟩
        have hmem : ∀ i : Fin m, f i ∈ S := by
          intro i; rw [← himg]; exact Finset.mem_image_of_mem f (Finset.mem_univ i)
        let g : Fin m → Fin m := fun i => e.symm ⟨f i, hmem i⟩
        have hginj : Function.Injective g := by
          intro i₁ i₂ h
          have h1 : (⟨f i₁, hmem i₁⟩ : S) = ⟨f i₂, hmem i₂⟩ := e.symm.injective h
          exact hinj (congr_arg Subtype.val h1)
        refine ⟨Equiv.ofBijective g (Finite.injective_iff_bijective.mp hginj), Finset.mem_univ _, ?_⟩
        ext i
        simp [g])
      (by
        intro τ _
        congr 1
        have hmat : Matrix.of (fun i j => A i (e (τ j)).val) = B.submatrix id τ := by
          ext i j; simp [B]
        rw [hmat, Matrix.det_permute']
        simp [zsmul_eq_mul])).symm
  rw [hbij_sum]
  calc
    ∑ τ : Equiv.Perm (Fin m),
        (∏ i : Fin m, A i (e (τ i)).val) * ((Equiv.Perm.sign τ : ℤ) • B.det)
      = (∑ τ : Equiv.Perm (Fin m),
          (Equiv.Perm.sign τ : ℝ) * ∏ i : Fin m, Bᵀ (τ i) i) * B.det := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun τ _ => ?_
          simp only [B, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq, zsmul_eq_mul]
          ring
    _ = Bᵀ.det * B.det := by
          congr 1
          rw [Matrix.det_apply]
          refine Finset.sum_congr rfl fun τ _ => by
            rw [Units.smul_def, zsmul_eq_mul]
    _ = B.det ^ 2 := by rw [Matrix.det_transpose, sq]

private lemma sum_det_gram_succ {m N : ℕ} (A' : Mat m N) :
    ∑ S ∈ Finset.powersetCard (m + 1) Finset.univ, (OMA.S_mo_492751.gram A' S).det =
      ((N - m : ℕ) : ℝ) * (A' * A'ᵀ).det := by
  have hstep : ∀ S ∈ Finset.powersetCard (m + 1) Finset.univ,
      (OMA.S_mo_492751.gram A' S).det =
        ∑ T ∈ Finset.powersetCard m S, (OMA.S_mo_492751.gram A' T).det := by
    intro S _
    let AS : Matrix (Fin m) S ℝ := A'.submatrix id Subtype.val
    have hG : OMA.S_mo_492751.gram A' S = AS * ASᵀ := by
      ext i j
      rw [gram_apply, Matrix.mul_apply]
      simp only [AS, Matrix.submatrix_apply, id_eq, Matrix.transpose_apply]
      exact (Finset.sum_coe_sort S (fun k => A' i k * A' j k)).symm
    rw [hG, cauchy_binet AS]
    refine Finset.sum_bij (fun (T' : Finset S) _ => T'.map ⟨Subtype.val, Subtype.val_injective⟩)
      (by
        intro T' hT'
        rw [Finset.mem_powersetCard] at hT' ⊢
        refine ⟨?_, by simp [hT'.2]⟩
        intro x hx
        rcases Finset.mem_map.mp hx with ⟨y, _, rfl⟩
        exact y.2)
      (by
        intro T₁ _ T₂ _ h
        ext x
        have hx : x.val ∈ T₁.map ⟨Subtype.val, Subtype.val_injective⟩ ↔
            x.val ∈ T₂.map ⟨Subtype.val, Subtype.val_injective⟩ := by rw [h]
        simpa using hx)
      (by
        intro T hT
        rw [Finset.mem_powersetCard] at hT
        let emb : {x // x ∈ T} ↪ S :=
          ⟨fun x => ⟨x.1, hT.1 x.2⟩,
            fun a b (h : (⟨a.1, hT.1 a.2⟩ : S) = ⟨b.1, hT.1 b.2⟩) =>
              Subtype.ext (congr_arg (Subtype.val : S → Fin N) h)⟩
        let T' : Finset S := T.attach.map emb
        refine ⟨T', ?_, ?_⟩
        · rw [Finset.mem_powersetCard]
          exact ⟨Finset.subset_univ _, by simp [T', hT.2]⟩
        · ext x
          constructor
          · intro hx
            rcases Finset.mem_map.mp hx with ⟨y, hy, rfl⟩
            rcases Finset.mem_map.mp hy with ⟨z, _, rfl⟩
            exact z.2
          · intro hx
            refine Finset.mem_map.mpr ⟨⟨x, hT.1 hx⟩, ?_, rfl⟩
            exact Finset.mem_map.mpr ⟨⟨x, hx⟩, Finset.mem_attach _ _, rfl⟩)
      (by
        intro T' _
        congr 1
        ext i j
        rw [gram_apply]
        simp only [gramOn, AS, Matrix.of_apply, Matrix.submatrix_apply, id_eq, Finset.sum_map,
          Function.Embedding.coeFn_mk])
  rw [Finset.sum_congr rfl hstep]
  have hswap :
      (∑ S ∈ Finset.powersetCard (m + 1) (Finset.univ : Finset (Fin N)),
          ∑ T ∈ Finset.powersetCard m S, (OMA.S_mo_492751.gram A' T).det) =
      ∑ T ∈ Finset.powersetCard m (Finset.univ : Finset (Fin N)),
        (((Finset.powersetCard (m + 1) (Finset.univ : Finset (Fin N))).filter (fun S => T ⊆ S)).card : ℝ) *
          (OMA.S_mo_492751.gram A' T).det := by
    have hinner : ∀ S ∈ Finset.powersetCard (m + 1) (Finset.univ : Finset (Fin N)),
        (∑ T ∈ Finset.powersetCard m S, (OMA.S_mo_492751.gram A' T).det) =
        ∑ T ∈ Finset.powersetCard m (Finset.univ : Finset (Fin N)),
          if T ⊆ S then (OMA.S_mo_492751.gram A' T).det else 0 := by
      intro S _
      rw [← Finset.sum_filter]
      congr 1
      ext T
      simp [Finset.mem_powersetCard, and_comm]
    rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
    refine Finset.sum_congr rfl fun T _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  rw [hswap]
  have hcard' : ∀ T ∈ Finset.powersetCard m (Finset.univ : Finset (Fin N)),
      ((Finset.powersetCard (m + 1) (Finset.univ : Finset (Fin N))).filter (fun S => T ⊆ S)).card =
        N - m := by
    intro T hT
    rw [Finset.mem_powersetCard] at hT
    have hbij : (Finset.univ \ T).card =
        ((Finset.powersetCard (m + 1) (Finset.univ : Finset (Fin N))).filter (fun S => T ⊆ S)).card := by
      refine Finset.card_bij (fun j _ => insert j T)
        (by
          intro j hj
          rw [Finset.mem_sdiff] at hj
          rw [Finset.mem_filter, Finset.mem_powersetCard]
          exact ⟨⟨Finset.subset_univ _, by rw [Finset.card_insert_of_notMem hj.2, hT.2]⟩,
            Finset.subset_insert j T⟩)
        (by
          intro j₁ hj₁ j₂ hj₂ h
          rw [Finset.mem_sdiff] at hj₁ hj₂
          have hmem : j₁ ∈ insert j₂ T := by rw [← h]; exact Finset.mem_insert_self j₁ T
          rcases Finset.mem_insert.mp hmem with rfl | hT1
          · rfl
          · exact absurd hT1 hj₁.2)
        (by
          intro S hS
          rw [Finset.mem_filter, Finset.mem_powersetCard] at hS
          have hpos : 0 < (S \ T).card := by
            rw [Finset.card_sdiff_of_subset hS.2, hS.1.2, hT.2]
            omega
          rcases Finset.card_pos.mp hpos with ⟨j, hj⟩
          rw [Finset.mem_sdiff] at hj
          refine ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj.2⟩, ?_⟩
          refine Finset.eq_of_subset_of_card_le (Finset.insert_subset hj.1 hS.2) ?_
          rw [Finset.card_insert_of_notMem hj.2, hT.2, hS.1.2])
    rw [← hbij, Finset.card_sdiff_of_subset (Finset.subset_univ T), Finset.card_fin, hT.2]
  calc
    ∑ T ∈ Finset.powersetCard m (Finset.univ : Finset (Fin N)),
        (((Finset.powersetCard (m + 1) (Finset.univ : Finset (Fin N))).filter (fun S => T ⊆ S)).card : ℝ) *
          (OMA.S_mo_492751.gram A' T).det
      = ∑ T ∈ Finset.powersetCard m (Finset.univ : Finset (Fin N)),
          ((N - m : ℕ) : ℝ) * (OMA.S_mo_492751.gram A' T).det :=
        Finset.sum_congr rfl fun T hT => by rw [hcard' T hT]
    _ = ((N - m : ℕ) : ℝ) * (A' * A'ᵀ).det := by
        rw [← Finset.mul_sum, cauchy_binet A']
        congr 1
        exact Finset.sum_congr rfl fun T _ => congr_arg Matrix.det (gramOn_eq_gram A' T).symm

/-! ### Section 4: Deterministic upper & lower bounds at `u = e₀` -/

private lemma det_gram_pos_of_linearIndependent {m N : ℕ} (r' : Fin m → E N)
    (h_indep : LinearIndependent ℝ r') :
    0 < (raw r' * (raw r')ᵀ).det := by
  have hpd : (raw r' * (raw r')ᵀ).PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨by simp [Matrix.IsHermitian], fun v hv => ?_⟩
    have hq : v ⬝ᵥ ((raw r' * (raw r')ᵀ) *ᵥ v) = ‖∑ i : Fin m, v i • r' i‖ ^ 2 := by
      rw [← gram_univ, quad_gram, EuclideanSpace.real_norm_sq_eq]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [Matrix.mulVec, dotProduct, Matrix.transpose_apply, raw, mul_comm]
    rw [star_trivial, hq]
    refine sq_pos_of_ne_zero (norm_ne_zero_iff.mpr ?_)
    intro h0
    have hv0 : ∀ i : Fin m, v i = 0 := by
      intro i
      exact Fintype.linearIndependent_iff.mp h_indep v h0 i
    exact hv (funext hv0)
  exact hpd.det_pos

private lemma deterministic_sandwich {m N : ℕ} (rows : Fin (m + 1) → E N)
    (h_indep : LinearIndependent ℝ (fun i : Fin m => rows i.succ))
    (hz : (((Submodule.span ℝ (Set.range (fun i : Fin m => rows i.succ)))ᗮ.orthogonalProjectionOnto
      (rows 0) : E N)) ≠ 0) :
    let z : E N :=
      ((Submodule.span ℝ (Set.range (fun i : Fin m => rows i.succ)))ᗮ.orthogonalProjectionOnto
        (rows 0) : E N)
    ((m + 1 : ℕ) : ℝ≥0∞) * (ENNReal.ofReal (‖z‖ ^ 2))⁻¹ ≤
        bestCost (raw rows) (Pi.single 0 1) ∧
      bestCost (raw rows) (Pi.single 0 1) ≤
        ((m + 1 : ℕ) : ℝ≥0∞) * ((N - m : ℕ) : ℝ≥0∞) * (ENNReal.ofReal (‖z‖ ^ 2))⁻¹ := by
  intro z
  let r' : Fin m → E N := fun i => rows i.succ
  let W : Submodule ℝ (E N) := Submodule.span ℝ (Set.range r')
  let A : Mat (m + 1) N := raw rows
  let A' : Mat m N := raw r'
  let e₀ : Vec (m + 1) := Pi.single 0 1
  have hz_norm_pos : 0 < ‖z‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hz)
  have hsub_mem : rows 0 - z ∈ W := by
    have h1 : rows 0 - z = (W.orthogonalProjectionOnto (rows 0) : E N) := by
      have horth := congr_arg (fun f : E N →L[ℝ] E N => f (rows 0)) (Submodule.starProjection_orthogonal' W)
      simp only [sub_apply, one_apply_eq_self, Submodule.starProjection_apply] at horth
      change z = rows 0 - (W.orthogonalProjectionOnto (rows 0) : E N) at horth
      rw [horth]
      abel
    rw [h1]
    exact Submodule.coe_mem (W.orthogonalProjectionOnto (rows 0))
  rcases (Submodule.mem_span_range_iff_exists_fun ℝ).mp hsub_mem with ⟨c, hc⟩
  have hz_eq : z = rows 0 - ∑ i : Fin m, c i • r' i := by
    rw [hc]; abel
  have hz_orth : ∀ i : Fin m, ⟪z, r' i⟫ = 0 := by
    intro i
    have hzW : z ∈ Wᗮ := (Wᗮ.orthogonalProjectionOnto (rows 0)).2
    have hriW : r' i ∈ W := Submodule.subset_span ⟨i, rfl⟩
    rw [real_inner_comm]
    exact (Submodule.mem_orthogonal W z).mp hzW (r' i) hriW
  let xstar : Vec (m + 1) := Fin.cons 1 (fun i => -c i)
  have hATx : ∀ j : Fin N, (Aᵀ *ᵥ xstar) j = z j := by
    intro j
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, A, raw, Matrix.of_apply,
      Fin.sum_univ_succ, xstar, Fin.cons_zero, Fin.cons_succ]
    have hzj : z j = rows 0 j - ∑ i : Fin m, c i * r' i j := by
      rw [hz_eq]
      simp [r']
    rw [hzj]
    simp only [r', mul_one, mul_neg, Finset.sum_neg_distrib]
    have hcomm : ∑ x : Fin m, (rows x.succ).ofLp j * c x = ∑ x : Fin m, c x * (rows x.succ).ofLp j :=
      Finset.sum_congr rfl fun x _ => mul_comm _ _
    rw [hcomm]
    ring
  have hA'_sub : ∀ S : Finset (Fin N),
      (OMA.S_mo_492751.gram A S).submatrix Fin.succ Fin.succ = OMA.S_mo_492751.gram A' S := by
    intro S; ext i j; simp [gram_apply, A, A', raw, r']
  -- Part A: Lower bound
  have hlower : ((m + 1 : ℕ) : ℝ≥0∞) * (ENNReal.ofReal (‖z‖ ^ 2))⁻¹ ≤ bestCost A e₀ := by
    unfold bestCost
    refine le_iInf fun S => ?_
    unfold subsetCost
    split_ifs with hdet0
    · exact le_top
    · set M := OMA.S_mo_492751.gram A S.val
      have hMsymm : Mᵀ = M := gram_symm A S.val
      have hMinv : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.mpr hdet0)
      let y : Vec (m + 1) := M⁻¹ *ᵥ e₀
      have hMy : M *ᵥ y = e₀ := by
        simp only [y, Matrix.mulVec_mulVec, hMinv, Matrix.one_mulVec]
      set q : ℝ := e₀ ⬝ᵥ y
      have hq_eq : q = y ⬝ᵥ (M *ᵥ y) := by
        rw [hMy, dotProduct_comm]
      have hq_nonneg : 0 ≤ q := by
        rw [hq_eq, quad_gram]
        exact Finset.sum_nonneg fun k _ => sq_nonneg _
      have hq_pos : 0 < q := by
        refine lt_of_le_of_ne hq_nonneg ?_
        intro hq0
        have hsum0 : ∑ k ∈ S.val, ((Aᵀ *ᵥ y) k) ^ 2 = 0 := by
          rw [← quad_gram, ← hq_eq, ← hq0]
        have hzero_k : ∀ k ∈ S.val, (Aᵀ *ᵥ y) k = 0 := by
          intro k hk
          have hsq0 : ((Aᵀ *ᵥ y) k) ^ 2 = 0 :=
            (Finset.sum_eq_zero_iff_of_nonneg (fun l _ => sq_nonneg _)).mp hsum0 k hk
          exact sq_eq_zero_iff.mp hsq0
        have hMy0 : M *ᵥ y = 0 := by
          ext i
          simp only [Matrix.mulVec, dotProduct, M, gram_apply, Pi.zero_apply]
          calc
            ∑ j : Fin (m + 1), (∑ k ∈ S.val, A i k * A j k) * y j
              = ∑ k ∈ S.val, A i k * (Aᵀ *ᵥ y) k := by
                  simp_rw [Finset.sum_mul]
                  rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl fun k _ => ?_
                  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.mul_sum]
                  refine Finset.sum_congr rfl fun j _ => by ring
            _ = 0 := Finset.sum_eq_zero fun k hk => by rw [hzero_k k hk, mul_zero]
        have he0 : e₀ 0 = 0 := by
          have := congr_fun (hMy.symm.trans hMy0) 0
          exact this
        simp [e₀] at he0
      have hquad_nonneg : 0 ≤ (xstar - q⁻¹ • y) ⬝ᵥ (M *ᵥ (xstar - q⁻¹ • y)) := by
        rw [quad_gram]; exact Finset.sum_nonneg fun k _ => sq_nonneg _
      have hxe0 : xstar ⬝ᵥ e₀ = 1 := by
        simp only [dotProduct, e₀, xstar, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
          Pi.single_eq_same, Pi.single_eq_of_ne (Fin.succ_ne_zero _), mul_one, mul_zero,
          Finset.sum_const_zero, add_zero]
      have hye0 : y ⬝ᵥ e₀ = q := by rw [dotProduct_comm]
      have hcross : y ⬝ᵥ (M *ᵥ xstar) = 1 := by
        calc
          y ⬝ᵥ (M *ᵥ xstar) = (Mᵀ *ᵥ y) ⬝ᵥ xstar := by
            rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
          _ = e₀ ⬝ᵥ xstar := by rw [hMsymm, hMy]
          _ = 1 := by rw [dotProduct_comm, hxe0]
      have hexpand : (xstar - q⁻¹ • y) ⬝ᵥ (M *ᵥ (xstar - q⁻¹ • y)) =
          xstar ⬝ᵥ (M *ᵥ xstar) - q⁻¹ := by
        simp only [Matrix.mulVec_sub, Matrix.mulVec_smul, sub_dotProduct, dotProduct_sub,
          smul_dotProduct, dotProduct_smul, smul_eq_mul, hMy, hxe0, hye0, hcross]
        field_simp [hq_pos.ne']
        ring
      have hquad_le : xstar ⬝ᵥ (M *ᵥ xstar) ≤ ‖z‖ ^ 2 := by
        rw [quad_gram, EuclideanSpace.real_norm_sq_eq]
        simp_rw [hATx]
        exact Finset.sum_le_univ_sum_of_nonneg fun k => sq_nonneg _
      have hinv_le : q⁻¹ ≤ ‖z‖ ^ 2 := by linarith
      have hle_q : (‖z‖ ^ 2)⁻¹ ≤ q := by
        rw [← inv_inv q]
        exact inv_anti₀ (inv_pos.mpr hq_pos) hinv_le
      have hreal : ((m + 1 : ℕ) : ℝ) * (‖z‖ ^ 2)⁻¹ ≤ ((m + 1 : ℕ) : ℝ) * q :=
        mul_le_mul_of_nonneg_left hle_q (Nat.cast_nonneg _)
      rw [← ENNReal.ofReal_inv_of_pos hz_norm_pos, ← ENNReal.ofReal_natCast (m + 1),
        ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      exact ENNReal.ofReal_le_ofReal hreal
  -- Part B: Determinant identity `(A * Aᵀ).det = ‖z‖^2 * (A' * A'ᵀ).det`
  have hdetA'_pos : 0 < (A' * A'ᵀ).det := det_gram_pos_of_linearIndependent r' h_indep
  have hdetA_eq : (A * Aᵀ).det = ‖z‖ ^ 2 * (A' * A'ᵀ).det := by
    let L : Mat (m + 1) (m + 1) := Matrix.of fun i j =>
      if i = 0 then xstar j else if i = j then 1 else 0
    have hLdet : L.det = 1 := by
      rw [Matrix.det_succ_column_zero]
      rw [Finset.sum_eq_single (0 : Fin (m + 1))]
      · have hsub1 : L.submatrix Fin.succ Fin.succ = 1 := by
          ext i j
          simp [L, Matrix.one_apply, Fin.succ_ne_zero]
        simp [L, xstar, hsub1]
      · intro i _ hi0
        simp [L, hi0]
      · intro h0; exact absurd (Finset.mem_univ _) h0
    have hLA0 : ∀ j : Fin N, (L * A) 0 j = z j := by
      intro j
      rw [← hATx j]
      simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply, L,
        Matrix.of_apply, ↓reduceIte]
      refine Finset.sum_congr rfl fun k _ => mul_comm _ _
    have hLAs : ∀ (i : Fin m) (j : Fin N), (L * A) i.succ j = A' i j := by
      intro i j
      simp only [Matrix.mul_apply, L, Matrix.of_apply, Fin.succ_ne_zero, ↓reduceIte]
      rw [Finset.sum_eq_single i.succ]
      · simp [A, A', raw, r']
      · intro k _ hk; simp [Ne.symm hk]
      · intro h; exact absurd (Finset.mem_univ _) h
    let B : Mat (m + 1) (m + 1) := (L * A) * (L * A)ᵀ
    have hBdet : B.det = (A * Aᵀ).det := by
      have hBeq : B = L * (A * Aᵀ) * Lᵀ := by
        simp only [B, Matrix.transpose_mul, Matrix.mul_assoc]
      rw [hBeq, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hLdet, one_mul, mul_one]
    have hB00 : B 0 0 = ‖z‖ ^ 2 := by
      simp only [B, Matrix.mul_apply, Matrix.transpose_apply, hLA0]
      rw [EuclideanSpace.real_norm_sq_eq]
      refine Finset.sum_congr rfl fun j _ => by ring
    have hB0s : ∀ j : Fin m, B 0 j.succ = 0 := by
      intro j
      simp only [B, Matrix.mul_apply, Matrix.transpose_apply, hLA0, hLAs]
      have hinner : ∑ k : Fin N, z k * A' j k = ⟪z, r' j⟫ := by
        rw [EuclideanSpace.inner_eq_star_dotProduct]
        simp [dotProduct, A', raw, mul_comm]
      rw [hinner, hz_orth j]
    have hBsub : B.submatrix Fin.succ Fin.succ = A' * A'ᵀ := by
      ext i j
      simp only [B, Matrix.submatrix_apply, Matrix.mul_apply, Matrix.transpose_apply, hLAs]
    rw [← hBdet, Matrix.det_succ_row_zero]
    rw [Finset.sum_eq_single (0 : Fin (m + 1))]
    · simp [hB00, hBsub]
    · intro j _ hj0
      obtain ⟨j', rfl⟩ := Fin.exists_succ_eq.mpr hj0
      simp [hB0s j']
    · intro h0; exact absurd (Finset.mem_univ _) h0
  -- Part C: Upper bound via volume sampling on `goodS`
  have hupper : bestCost A e₀ ≤
      ((m + 1 : ℕ) : ℝ≥0∞) * ((N - m : ℕ) : ℝ≥0∞) * (ENNReal.ofReal (‖z‖ ^ 2))⁻¹ := by
    let goodS := (Finset.powersetCard (m + 1) (Finset.univ : Finset (Fin N))).filter
      (fun S => (OMA.S_mo_492751.gram A S).det ≠ 0)
    have hsum_good : ∑ S ∈ goodS, (OMA.S_mo_492751.gram A S).det = ‖z‖ ^ 2 * (A' * A'ᵀ).det := by
      rw [← hdetA_eq, cauchy_binet A]
      simp_rw [gramOn_eq_gram]
      exact Finset.sum_filter_ne_zero (s := Finset.powersetCard (m + 1) Finset.univ)
    have hsum_pos : 0 < ∑ S ∈ goodS, (OMA.S_mo_492751.gram A S).det := by
      rw [hsum_good]
      exact mul_pos hz_norm_pos hdetA'_pos
    have hgood_nonempty : goodS.Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      rw [h, Finset.sum_empty] at hsum_pos
      exact lt_irrefl _ hsum_pos
    have hcof : ∀ S ∈ goodS,
        (OMA.S_mo_492751.gram A S).det * (e₀ ⬝ᵥ ((OMA.S_mo_492751.gram A S)⁻¹ *ᵥ e₀)) =
          (OMA.S_mo_492751.gram A' S).det := by
      intro S hS
      rw [Finset.mem_filter] at hS
      have hdet_ne : (OMA.S_mo_492751.gram A S).det ≠ 0 := hS.2
      have hquad_e0 : e₀ ⬝ᵥ ((OMA.S_mo_492751.gram A S)⁻¹ *ᵥ e₀) =
          (OMA.S_mo_492751.gram A S)⁻¹ 0 0 := by
        simp only [dotProduct, Matrix.mulVec, e₀, Fin.sum_univ_succ, Pi.single_eq_same,
          Pi.single_eq_of_ne (Fin.succ_ne_zero _), one_mul, mul_one, zero_mul, mul_zero,
          Finset.sum_const_zero, add_zero]
      rw [hquad_e0, Matrix.inv_def]
      simp only [Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']
      rw [← mul_assoc, mul_inv_cancel₀ hdet_ne, one_mul,
        Matrix.adjugate_fin_succ_eq_det_submatrix]
      simp [hA'_sub S]
    have hsum_cof_le : ∑ S ∈ goodS, (OMA.S_mo_492751.gram A' S).det ≤
        ((N - m : ℕ) : ℝ) * (A' * A'ᵀ).det := by
      rw [← sum_det_gram_succ A']
      refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) ?_
      intro S hS _
      -- Wait: `(gram A' S).det ≥ 0` because `gram A' S = AS * ASᵀ`, and by `cauchy_binet` it's a sum of squares!
      let AS : Matrix (Fin m) S ℝ := A'.submatrix id Subtype.val
      have hG : OMA.S_mo_492751.gram A' S = AS * ASᵀ := by
        ext i j
        rw [gram_apply, Matrix.mul_apply]
        simp only [AS, Matrix.submatrix_apply, id_eq, Matrix.transpose_apply]
        exact (Finset.sum_coe_sort S (fun k => A' i k * A' j k)).symm
      rw [hG, cauchy_binet AS]
      refine Finset.sum_nonneg fun T hT => ?_
      exact det_gramOn_nonneg AS T (Finset.mem_powersetCard.mp hT).2
    have hexists : ∃ S ∈ goodS,
        e₀ ⬝ᵥ ((OMA.S_mo_492751.gram A S)⁻¹ *ᵥ e₀) ≤ ((N - m : ℕ) : ℝ) * (‖z‖ ^ 2)⁻¹ := by
      by_contra h
      push Not at h
      have hstrict :
          ∑ S ∈ goodS, (OMA.S_mo_492751.gram A S).det * (((N - m : ℕ) : ℝ) * (‖z‖ ^ 2)⁻¹) <
          ∑ S ∈ goodS, (OMA.S_mo_492751.gram A S).det *
            (e₀ ⬝ᵥ ((OMA.S_mo_492751.gram A S)⁻¹ *ᵥ e₀)) := by
        refine Finset.sum_lt_sum_of_nonempty hgood_nonempty fun S hS => ?_
        have hSmem := Finset.mem_filter.mp hS
        have hdet_nn : 0 ≤ (OMA.S_mo_492751.gram A S).det := by
          rw [← gramOn_eq_gram]
          exact det_gramOn_nonneg A S (Finset.mem_powersetCard.mp hSmem.1).2
        have hdet_pos : 0 < (OMA.S_mo_492751.gram A S).det :=
          lt_of_le_of_ne hdet_nn (Ne.symm hSmem.2)
        exact mul_lt_mul_of_pos_left (h S hS) hdet_pos
      have hlhs :
          (∑ S ∈ goodS, (OMA.S_mo_492751.gram A S).det * (((N - m : ℕ) : ℝ) * (‖z‖ ^ 2)⁻¹)) =
            ((N - m : ℕ) : ℝ) * (A' * A'ᵀ).det := by
        rw [← Finset.sum_mul, hsum_good]
        have hz_ne : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
        field_simp [hz_ne]
      have hrhs :
          (∑ S ∈ goodS, (OMA.S_mo_492751.gram A S).det *
              (e₀ ⬝ᵥ ((OMA.S_mo_492751.gram A S)⁻¹ *ᵥ e₀))) =
            ∑ S ∈ goodS, (OMA.S_mo_492751.gram A' S).det :=
        Finset.sum_congr rfl hcof
      rw [hlhs, hrhs] at hstrict
      linarith
    rcases hexists with ⟨S, hS, hSle⟩
    have hSmem := Finset.mem_filter.mp hS
    have hScard : S.card = m + 1 := (Finset.mem_powersetCard.mp hSmem.1).2
    have hbest_le : bestCost A e₀ ≤ subsetCost A e₀ S :=
      iInf_le (fun T : {T : Finset (Fin N) // T.card = m + 1} => subsetCost A e₀ T.val) ⟨S, hScard⟩
    refine hbest_le.trans ?_
    unfold subsetCost
    rw [if_neg hSmem.2]
    have hreal : ((m + 1 : ℕ) : ℝ) * (e₀ ⬝ᵥ ((OMA.S_mo_492751.gram A S)⁻¹ *ᵥ e₀)) ≤
        ((m + 1 : ℕ) : ℝ) * ((N - m : ℕ) : ℝ) * (‖z‖ ^ 2)⁻¹ := by
      have := mul_le_mul_of_nonneg_left hSle (Nat.cast_nonneg (m + 1))
      linarith
    rw [← ENNReal.ofReal_inv_of_pos hz_norm_pos, ← ENNReal.ofReal_natCast (m + 1),
      ← ENNReal.ofReal_natCast (N - m), ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ← ENNReal.ofReal_mul (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))]
    exact ENNReal.ofReal_le_ofReal hreal
  exact ⟨hlower, hupper⟩

/-! ### Section 5: Schwinger / Tonelli calculation of `∫⁻ z, (ENNReal.ofReal ‖z‖²)⁻¹ ∂stdGaussian (E k)` -/

private lemma lintegral_exp_neg_mul (r : ℝ) (hr : 0 ≤ r) :
    ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-t * r)) = (ENNReal.ofReal r)⁻¹ := by
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · simp [Real.volume_Ioi]
  · have hderiv : ∀ t ∈ Set.Ioi (0 : ℝ),
        HasDerivAt (fun x : ℝ => -(r⁻¹ * Real.exp (-x * r))) (Real.exp (-t * r)) t := by
      intro t _
      have h1 : HasDerivAt (fun x : ℝ => -x * r) (-r) t := by
        simpa using (hasDerivAt_id t).neg.mul_const r
      have h2 := (Real.hasDerivAt_exp (-t * r)).comp t h1
      have h3 : HasDerivAt (fun x : ℝ => -(r⁻¹ * Real.exp (-x * r)))
          (-(r⁻¹ * (Real.exp (-t * r) * -r))) t := (h2.const_mul r⁻¹).neg
      have hval_d : -(r⁻¹ * (Real.exp (-t * r) * -r)) = Real.exp (-t * r) := by
        field_simp [hr_pos.ne']
      rw [hval_d] at h3
      exact h3
    have htend : Filter.Tendsto (fun x : ℝ => -(r⁻¹ * Real.exp (-x * r))) Filter.atTop (nhds 0) := by
      have hlin : Filter.Tendsto (fun x : ℝ => -x * r) Filter.atTop Filter.atBot := by
        have h1 : Filter.Tendsto (fun x : ℝ => r * x) Filter.atTop Filter.atTop :=
          Filter.Tendsto.const_mul_atTop hr_pos Filter.tendsto_id
        have h2 : Filter.Tendsto (fun x : ℝ => -(r * x)) Filter.atTop Filter.atBot :=
          Filter.tendsto_neg_atTop_atBot.comp h1
        exact h2.congr fun x => by ring
      have hexp : Filter.Tendsto (fun x : ℝ => Real.exp (-x * r)) Filter.atTop (nhds 0) :=
        Real.tendsto_exp_atBot.comp hlin
      simpa using (hexp.const_mul r⁻¹).neg
    have hnn : ∀ t ∈ Set.Ioi (0 : ℝ), 0 ≤ Real.exp (-t * r) := fun _ _ => (Real.exp_pos _).le
    have hint : IntegrableOn (fun t : ℝ => Real.exp (-t * r)) (Set.Ioi 0) volume :=
      integrableOn_Ioi_deriv_of_nonneg (Continuous.continuousWithinAt (by fun_prop))
        hderiv hnn htend
    have hval : ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t * r) = r⁻¹ := by
      have h := integral_Ioi_of_hasDerivAt_of_nonneg (Continuous.continuousWithinAt (by fun_prop))
        hderiv hnn htend
      simp only [neg_zero, zero_mul, Real.exp_zero, mul_one, sub_neg_eq_add, zero_add] at h
      exact h
    rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ => (Real.exp_pos _).le),
      hval, ENNReal.ofReal_inv_of_pos hr_pos]

private lemma lintegral_exp_neg_sq_gaussianReal (t : ℝ) (ht : 0 ≤ t) :
    ∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (-t * x ^ 2)) ∂ gaussianReal 0 1 =
      ENNReal.ofReal ((1 + 2 * t) ^ (-(1 / 2 : ℝ))) := by
  have hvar : (1 : ℝ≥0) ≠ 0 := one_ne_zero
  rw [gaussianReal_of_var_ne_zero 0 hvar,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF 0 1) (by fun_prop)]
  have hfun : ∀ x : ℝ, (gaussianPDF 0 1 * fun x => ENNReal.ofReal (Real.exp (-t * x ^ 2))) x =
      ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(t + 1 / 2) * x ^ 2)) := by
    intro x
    simp only [Pi.mul_apply, gaussianPDF, ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg 0 1 x)]
    congr 1
    rw [gaussianPDFReal_def]
    simp only [NNReal.coe_one, mul_one, sub_zero]
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    ring
  simp_rw [hfun]
  have hb : 0 < t + 1 / 2 := by linarith
  have hint : Integrable (fun x : ℝ => (Real.sqrt (2 * Real.pi))⁻¹ *
      Real.exp (-(t + 1 / 2) * x ^ 2)) volume :=
    (integrable_exp_neg_mul_sq hb).const_mul _
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun x =>
      mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) (Real.exp_pos _).le),
    integral_const_mul, integral_gaussian (t + 1 / 2)]
  congr 1
  have h12 : 0 < 1 + 2 * t := by linarith
  rw [Real.rpow_neg h12.le, ← Real.sqrt_eq_rpow]
  have hpi : 0 < Real.pi := Real.pi_pos
  rw [Real.sqrt_div hpi.le, div_eq_mul_inv, ← mul_assoc]
  have h2pi : Real.sqrt (2 * Real.pi) = Real.sqrt 2 * Real.sqrt Real.pi :=
    Real.sqrt_mul (by norm_num) Real.pi
  have hpi_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr hpi).ne'
  rw [h2pi, mul_inv]
  calc
    (Real.sqrt 2)⁻¹ * (Real.sqrt Real.pi)⁻¹ * Real.sqrt Real.pi * (Real.sqrt (t + 1 / 2))⁻¹
      = (Real.sqrt 2 * Real.sqrt (t + 1 / 2))⁻¹ := by
          rw [mul_inv]
          field_simp [hpi_ne]
    _ = (Real.sqrt (1 + 2 * t))⁻¹ := by
          rw [← Real.sqrt_mul (by norm_num)]
          congr 2
          ring

private lemma lintegral_exp_neg_norm_sq_stdGaussian (k : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    ∫⁻ z : E k, ENNReal.ofReal (Real.exp (-t * ‖z‖ ^ 2)) ∂ stdGaussian (E k) =
      ENNReal.ofReal ((1 + 2 * t) ^ (-(k : ℝ) / 2)) := by
  rw [← map_pi_eq_stdGaussian,
    lintegral_map (by fun_prop) (WithLp.measurable_toLp 2 (Fin k → ℝ))]
  have hprod : (fun x : Fin k → ℝ => ENNReal.ofReal (Real.exp (-t * ‖WithLp.toLp 2 x‖ ^ 2))) =
      fun x => ENNReal.ofReal (∏ i : Fin k, Real.exp (-t * (x i) ^ 2)) := by
    ext x
    congr 1
    rw [EuclideanSpace.real_norm_sq_eq]
    simp only [Finset.mul_sum, Real.exp_sum]
  rw [hprod]
  have hint1 : Integrable (fun x : ℝ => Real.exp (-t * x ^ 2)) (gaussianReal 0 1) := by
    refine Integrable.of_bound (Continuous.aestronglyMeasurable (by fun_prop)) 1
      (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg x])
  have hint_all : Integrable (fun x : Fin k → ℝ => ∏ i : Fin k, Real.exp (-t * (x i) ^ 2))
      (Measure.pi fun _ : Fin k => gaussianReal 0 1) :=
    Integrable.fin_nat_prod (fun _ => hint1)
  rw [← ofReal_integral_eq_lintegral_ofReal hint_all
      (ae_of_all _ fun x => Finset.prod_nonneg fun i _ => (Real.exp_pos _).le)]
  rw [integral_fin_nat_prod_eq_prod (f := fun (_ : Fin k) (x : ℝ) => Real.exp (-t * x ^ 2))]
  have h1d : ∫ x : ℝ, Real.exp (-t * x ^ 2) ∂ gaussianReal 0 1 =
      (1 + 2 * t) ^ (-(1 / 2 : ℝ)) := by
    have h := lintegral_exp_neg_sq_gaussianReal t ht
    rw [← ofReal_integral_eq_lintegral_ofReal hint1 (ae_of_all _ fun _ => (Real.exp_pos _).le)] at h
    exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun _ => (Real.exp_pos _).le)
      (Real.rpow_nonneg (by linarith) _)).mp h
  simp_rw [h1d, Finset.prod_const, Finset.card_fin]
  congr 1
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith : (0 : ℝ) ≤ 1 + 2 * t)]
  congr 1
  ring

private lemma lintegral_inv_rpow_one_add_two_mul (k : ℕ) (hk : 1 ≤ k) :
    ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal ((1 + 2 * t) ^ (-(k : ℝ) / 2)) =
      ((k - 2 : ℕ) : ℝ≥0∞)⁻¹ := by
  by_cases hk3 : 3 ≤ k
  · have hk_real : (2 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 2 < k)
    have hkm2_pos : (0 : ℝ) < (k : ℝ) - 2 := by linarith
    have hexp_neg : 1 - (k : ℝ) / 2 < 0 := by linarith
    have hderiv : ∀ t ∈ Set.Ioi (0 : ℝ),
        HasDerivAt (fun x : ℝ => -(((k : ℝ) - 2)⁻¹ * (1 + 2 * x) ^ (1 - (k : ℝ) / 2)))
          ((1 + 2 * t) ^ (-(k : ℝ) / 2)) t := by
      intro t ht
      have hpos : 0 < 1 + 2 * t := by linarith [Set.mem_Ioi.mp ht]
      have hlin : HasDerivAt (fun x : ℝ => 1 + 2 * x) 2 t := by
        simpa using ((hasDerivAt_id t).const_mul 2).const_add 1
      have hrp : HasDerivAt (fun x : ℝ => (1 + 2 * x) ^ (1 - (k : ℝ) / 2))
          (2 * (1 - (k : ℝ) / 2) * (1 + 2 * t) ^ (1 - (k : ℝ) / 2 - 1)) t :=
        hlin.rpow_const (Or.inl hpos.ne')
      have h3 : HasDerivAt (fun x : ℝ => -(((k : ℝ) - 2)⁻¹ * (1 + 2 * x) ^ (1 - (k : ℝ) / 2)))
          (-(((k : ℝ) - 2)⁻¹ * (2 * (1 - (k : ℝ) / 2) * (1 + 2 * t) ^ (1 - (k : ℝ) / 2 - 1)))) t :=
        (hrp.const_mul ((k : ℝ) - 2)⁻¹).neg
      have hval_d : -(((k : ℝ) - 2)⁻¹ * (2 * (1 - (k : ℝ) / 2) * (1 + 2 * t) ^ (1 - (k : ℝ) / 2 - 1))) =
          (1 + 2 * t) ^ (-(k : ℝ) / 2) := by
        have hpow : (1 : ℝ) - (k : ℝ) / 2 - 1 = -(k : ℝ) / 2 := by ring
        rw [hpow]
        field_simp [hkm2_pos.ne']
        ring
      rw [hval_d] at h3
      exact h3
    have hcont : ContinuousWithinAt
        (fun x : ℝ => -(((k : ℝ) - 2)⁻¹ * (1 + 2 * x) ^ (1 - (k : ℝ) / 2)))
        (Set.Ici 0) 0 := by
      refine ContinuousAt.continuousWithinAt ?_
      refine ContinuousAt.neg (ContinuousAt.mul continuousAt_const ?_)
      exact ContinuousAt.rpow_const (by fun_prop) (Or.inl (by norm_num))
    have htend : Filter.Tendsto
        (fun x : ℝ => -(((k : ℝ) - 2)⁻¹ * (1 + 2 * x) ^ (1 - (k : ℝ) / 2)))
        Filter.atTop (nhds 0) := by
      have hlin : Filter.Tendsto (fun x : ℝ => 1 + 2 * x) Filter.atTop Filter.atTop :=
        Filter.tendsto_atTop_mono (fun x => le_add_of_nonneg_left (zero_le_one' ℝ))
          (Filter.Tendsto.const_mul_atTop zero_lt_two Filter.tendsto_id)
      have hrp : Filter.Tendsto (fun x : ℝ => (1 + 2 * x) ^ (1 - (k : ℝ) / 2))
          Filter.atTop (nhds 0) :=
        ((tendsto_rpow_neg_atTop (by linarith : 0 < -(1 - (k : ℝ) / 2))).comp hlin).congr
          fun x => by simp
      simpa using (hrp.const_mul ((k : ℝ) - 2)⁻¹).neg
    have hnn : ∀ t ∈ Set.Ioi (0 : ℝ), 0 ≤ (1 + 2 * t) ^ (-(k : ℝ) / 2) := fun t ht =>
      Real.rpow_nonneg (by linarith [Set.mem_Ioi.mp ht]) _
    have hint := integrableOn_Ioi_deriv_of_nonneg hcont hderiv hnn htend
    have hval := integral_Ioi_of_hasDerivAt_of_nonneg hcont hderiv hnn htend
    simp only [mul_zero, add_zero, Real.one_rpow, mul_one, sub_neg_eq_add, zero_add] at hval
    rw [← ofReal_integral_eq_lintegral_ofReal hint
        (ae_restrict_of_forall_mem measurableSet_Ioi hnn),
      hval, ENNReal.ofReal_inv_of_pos hkm2_pos]
    congr 1
    have hcast : ((k - 2 : ℕ) : ℝ) = (k : ℝ) - 2 := by
      rw [Nat.cast_sub (by omega : 2 ≤ k), Nat.cast_ofNat]
    rw [← hcast, ENNReal.ofReal_natCast]
  · have hkm2 : k - 2 = 0 := by omega
    rw [hkm2, Nat.cast_zero, ENNReal.inv_zero]
    set I := ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal ((1 + 2 * t) ^ (-(k : ℝ) / 2))
    have hge_M : ∀ M : ℝ, 0 < M → ENNReal.ofReal M ≤ I := by
      intro M hM
      let R : ℝ := (Real.exp (2 * M) - 1) / 2
      have hR_pos : 0 < R := by
        have h1 : 1 < Real.exp (2 * M) := Real.one_lt_exp_iff.mpr (by linarith)
        dsimp only [R]
        linarith
      have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) R,
          HasDerivAt (fun t : ℝ => (1 / 2 : ℝ) * Real.log (1 + 2 * t)) ((1 + 2 * x)⁻¹) x := by
        intro x hx
        rw [Set.uIcc_of_le hR_pos.le] at hx
        have hpos : 0 < 1 + 2 * x := by linarith [hx.1]
        have hlin : HasDerivAt (fun t : ℝ => 1 + 2 * t) 2 x := by
          simpa using ((hasDerivAt_id x).const_mul 2).const_add 1
        have hlog : HasDerivAt (fun t : ℝ => Real.log (1 + 2 * t)) (2 / (1 + 2 * x)) x :=
          hlin.log hpos.ne'
        have h3 : HasDerivAt (fun t : ℝ => (1 / 2 : ℝ) * Real.log (1 + 2 * t))
            ((1 / 2 : ℝ) * (2 / (1 + 2 * x))) x := hlog.const_mul (1 / 2 : ℝ)
        have hval_d : (1 / 2 : ℝ) * (2 / (1 + 2 * x)) = (1 + 2 * x)⁻¹ := by
          field_simp [hpos.ne']
        rw [hval_d] at h3
        exact h3
      have hcont : ContinuousOn (fun t : ℝ => (1 + 2 * t)⁻¹) (Set.uIcc 0 R) := by
        intro x hx
        rw [Set.uIcc_of_le hR_pos.le] at hx
        have hpos : 0 < 1 + 2 * x := by linarith [hx.1]
        have hca : ContinuousAt (fun t : ℝ => 1 + 2 * t) x :=
          continuousAt_const.add (continuousAt_const.mul continuousAt_id)
        exact (hca.inv₀ hpos.ne').continuousWithinAt
      have hint_iv : IntervalIntegrable (fun t : ℝ => (1 + 2 * t)⁻¹) volume 0 R :=
        hcont.intervalIntegrable
      have hval_iv : ∫ t in (0 : ℝ)..R, (1 + 2 * t)⁻¹ = M := by
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_iv]
        have h1R : 1 + 2 * R = Real.exp (2 * M) := by simp [R]; ring
        rw [h1R, Real.log_exp]
        simp only [mul_zero, add_zero, Real.log_one, mul_zero, sub_zero]
        ring
      have hint_Ioc : IntegrableOn (fun t : ℝ => (1 + 2 * t)⁻¹) (Set.Ioc 0 R) volume :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le hR_pos.le).mp hint_iv
      have hval_Ioc : ∫ t in Set.Ioc (0 : ℝ) R, (1 + 2 * t)⁻¹ = M := by
        rw [← intervalIntegral.integral_of_le hR_pos.le]
        exact hval_iv
      calc
        ENNReal.ofReal M = ENNReal.ofReal (∫ t in Set.Ioc (0 : ℝ) R, (1 + 2 * t)⁻¹) := by
            rw [hval_Ioc]
        _ = ∫⁻ t in Set.Ioc (0 : ℝ) R, ENNReal.ofReal ((1 + 2 * t)⁻¹) :=
            ofReal_integral_eq_lintegral_ofReal hint_Ioc
              (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht =>
                inv_nonneg.mpr (by linarith [ht.1]))
        _ ≤ ∫⁻ t in Set.Ioc (0 : ℝ) R, ENNReal.ofReal ((1 + 2 * t) ^ (-(k : ℝ) / 2)) := by
            refine setLIntegral_mono' measurableSet_Ioc fun t ht => ?_
            refine ENNReal.ofReal_le_ofReal ?_
            have h1t : (1 : ℝ) ≤ 1 + 2 * t := by linarith [ht.1]
            have hexp : (-1 : ℝ) ≤ -(k : ℝ) / 2 := by
              have hk2 : (k : ℝ) ≤ 2 := by exact_mod_cast (by omega : k ≤ 2)
              linarith
            simpa [Real.rpow_neg_one] using Real.rpow_le_rpow_of_exponent_le h1t hexp
        _ ≤ I := lintegral_mono_set Set.Ioc_subset_Ioi_self
    by_contra hne
    have hlt : ENNReal.ofReal (I.toReal + 1) ≤ ENNReal.ofReal I.toReal := by
      rw [ENNReal.ofReal_toReal hne]
      exact hge_M (I.toReal + 1) (by linarith [ENNReal.toReal_nonneg (a := I)])
    have hle := (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp hlt
    linarith

private lemma lintegral_inv_norm_sq_stdGaussian (k : ℕ) (hk : 1 ≤ k) :
    ∫⁻ z : E k, (ENNReal.ofReal (‖z‖ ^ 2))⁻¹ ∂ stdGaussian (E k) =
      ((k - 2 : ℕ) : ℝ≥0∞)⁻¹ := by
  have hpoint : ∀ z : E k,
      (ENNReal.ofReal (‖z‖ ^ 2))⁻¹ =
        ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-t * ‖z‖ ^ 2)) :=
    fun z => (lintegral_exp_neg_mul (‖z‖ ^ 2) (sq_nonneg _)).symm
  simp_rw [hpoint]
  have hmeas : AEMeasurable
      (Function.uncurry fun (z : E k) (t : ℝ) => ENNReal.ofReal (Real.exp (-t * ‖z‖ ^ 2)))
      ((stdGaussian (E k)).prod (volume.restrict (Set.Ioi (0 : ℝ)))) := by
    have hcont : Continuous (fun p : E k × ℝ => Real.exp (-p.2 * ‖p.1‖ ^ 2)) := by fun_prop
    exact (ENNReal.measurable_ofReal.comp hcont.measurable).aemeasurable
  rw [lintegral_lintegral_swap hmeas]
  have hinner : ∀ t ∈ Set.Ioi (0 : ℝ),
      (∫⁻ z : E k, ENNReal.ofReal (Real.exp (-t * ‖z‖ ^ 2)) ∂ stdGaussian (E k)) =
        ENNReal.ofReal ((1 + 2 * t) ^ (-(k : ℝ) / 2)) :=
    fun t ht => lintegral_exp_neg_norm_sq_stdGaussian k t (le_of_lt (Set.mem_Ioi.mp ht))
  rw [setLIntegral_congr_fun measurableSet_Ioi hinner]
  exact lintegral_inv_rpow_one_add_two_mul k hk

/-! ### Section 6: Projection law, a.s. linear independence, and final theorem -/

private lemma stdGaussian_map_orthogonalProjectionOnto {N : ℕ} (K : Submodule ℝ (E N)) :
    (stdGaussian (E N)).map K.orthogonalProjectionOnto = stdGaussian K := by
  apply Measure.ext_of_charFunDual
  ext L
  rw [charFunDual_map, charFunDual_stdGaussian, charFunDual_stdGaussian]
  have hnorm : ‖L.comp K.orthogonalProjectionOnto‖ = ‖L‖ := by
    apply le_antisymm
    · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg L) fun x => ?_
      calc
        ‖L (K.orthogonalProjectionOnto x)‖ ≤ ‖L‖ * ‖K.orthogonalProjectionOnto x‖ := L.le_opNorm _
        _ ≤ ‖L‖ * ‖x‖ :=
            mul_le_mul_of_nonneg_left (K.norm_orthogonalProjectionOnto_apply_le x) (norm_nonneg L)
    · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun w => ?_
      have hfix : K.orthogonalProjectionOnto (w : E N) = w :=
        Submodule.orthogonalProjectionOnto_mem_subspace_eq_self w
      calc
        ‖L w‖ = ‖(L.comp K.orthogonalProjectionOnto) (w : E N)‖ := by simp [hfix]
        _ ≤ ‖L.comp K.orthogonalProjectionOnto‖ * ‖(w : E N)‖ :=
            (L.comp K.orthogonalProjectionOnto).le_opNorm _
        _ = ‖L.comp K.orthogonalProjectionOnto‖ * ‖w‖ := rfl
  rw [hnorm]

private lemma stdGaussian_singleton_zero_of_pos_finrank {F : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F] (hdim : 0 < Module.finrank ℝ F) :
    stdGaussian F ({0} : Set F) = 0 := by
  let d := Module.finrank ℝ F
  let b := stdOrthonormalBasis ℝ F
  let e : F ≃ₗᵢ[ℝ] E d := b.repr
  have hmap : (stdGaussian F).map e = stdGaussian (E d) := stdGaussian_map e
  have h0 : ({0} : Set F) = e ⁻¹' ({0} : Set (E d)) := by
    ext x; simp
  rw [h0, ← Measure.map_apply e.continuous.measurable (measurableSet_singleton 0), hmap]
  let i0 : Fin d := ⟨0, hdim⟩
  have hsub : ({0} : Set (E d)) ⊆ (EuclideanSpace.proj i0) ⁻¹' ({0} : Set ℝ) := by
    intro x hx
    simp only [Set.mem_singleton_iff] at hx
    simp [hx]
  refine measure_mono_null hsub ?_
  rw [← map_pi_eq_stdGaussian,
    Measure.map_apply (WithLp.measurable_toLp 2 (Fin d → ℝ))
      ((measurableSet_singleton 0).preimage (EuclideanSpace.proj i0).continuous.measurable)]
  have hpre : WithLp.toLp 2 ⁻¹' ((EuclideanSpace.proj i0) ⁻¹' ({0} : Set ℝ)) =
      Function.eval i0 ⁻¹' ({0} : Set ℝ) := by
    ext x; simp
  rw [hpre, ← Measure.map_apply (measurable_pi_apply i0) (measurableSet_singleton 0),
    Measure.pi_map_eval (μ := fun _ : Fin d => gaussianReal 0 1) i0]
  have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  simp

private lemma stdGaussian_proper_submodule_eq_zero {N : ℕ} (K : Submodule ℝ (E N)) (hK : K ≠ ⊤) :
    stdGaussian (E N) (K : Set (E N)) = 0 := by
  have hbot : Kᗮ ≠ ⊥ := mt Submodule.orthogonal_eq_bot_iff.mp hK
  have hdim : 0 < Module.finrank ℝ Kᗮ := Module.finrank_pos_iff_exists_ne_zero.mpr (by
    rcases Submodule.exists_mem_ne_zero_of_ne_bot hbot with ⟨v, hv, hv0⟩
    exact ⟨⟨v, hv⟩, by simpa using hv0⟩)
  have hsub : (K : Set (E N)) ⊆ Kᗮ.orthogonalProjectionOnto ⁻¹' ({0} : Set Kᗮ) := by
    intro x hx
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    apply Subtype.ext
    have horth := congr_arg (fun f : E N →L[ℝ] E N => f x) (Submodule.starProjection_orthogonal' K)
    simp only [sub_apply, one_apply_eq_self, Submodule.starProjection_apply] at horth
    have hfix : (K.orthogonalProjectionOnto x : E N) = x :=
      Submodule.starProjection_eq_self_iff.mpr hx
    change (Kᗮ.orthogonalProjectionOnto x : E N) = 0
    rw [horth, hfix, sub_self]
  refine measure_mono_null hsub ?_
  rw [← Measure.map_apply Kᗮ.orthogonalProjectionOnto.continuous.measurable
      (measurableSet_singleton 0), stdGaussian_map_orthogonalProjectionOnto]
  exact stdGaussian_singleton_zero_of_pos_finrank hdim

private lemma linearIndependent_iff_det_ne_zero {m N : ℕ} (r : Fin m → E N) :
    LinearIndependent ℝ r ↔ (raw r * (raw r)ᵀ).det ≠ 0 := by
  constructor
  · intro h
    exact (det_gram_pos_of_linearIndependent r h).ne'
  · intro hdet
    rw [Fintype.linearIndependent_iff]
    intro v hv
    have hATv : (raw r)ᵀ *ᵥ v = 0 := by
      ext j
      have hj := congr_arg (fun x : E N => x j) hv
      simp only [PiLp.zero_apply] at hj
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, raw, Matrix.of_apply,
        Pi.zero_apply]
      calc
        ∑ i : Fin m, r i j * v i = ∑ i : Fin m, v i * r i j :=
          Finset.sum_congr rfl fun i _ => mul_comm _ _
        _ = (∑ i : Fin m, v i • r i) j := by simp
        _ = 0 := hj
    have hMv : (raw r * (raw r)ᵀ) *ᵥ v = 0 := by
      rw [← Matrix.mulVec_mulVec, hATv, Matrix.mulVec_zero]
    have hinv := Matrix.nonsing_inv_mul (raw r * (raw r)ᵀ) (isUnit_iff_ne_zero.mpr hdet)
    have hv0 : v = 0 := by
      calc
        v = (1 : Mat m m) *ᵥ v := (Matrix.one_mulVec v).symm
        _ = ((raw r * (raw r)ᵀ)⁻¹ * (raw r * (raw r)ᵀ)) *ᵥ v := by rw [hinv]
        _ = (raw r * (raw r)ᵀ)⁻¹ *ᵥ ((raw r * (raw r)ᵀ) *ᵥ v) := (Matrix.mulVec_mulVec _ _ _).symm
        _ = 0 := by rw [hMv, Matrix.mulVec_zero]
    intro i
    exact congr_fun hv0 i

private lemma measurableSet_linearIndependent (m N : ℕ) :
    MeasurableSet {r : Fin m → E N | LinearIndependent ℝ r} := by
  have heq : {r : Fin m → E N | LinearIndependent ℝ r} =
      {r : Fin m → E N | (OMA.S_mo_492751.gram (raw r) Finset.univ).det ≠ 0} := by
    ext r
    simp [linearIndependent_iff_det_ne_zero, gram_univ]
  rw [heq]
  have hcont : Continuous (fun r : Fin m → E N =>
      (OMA.S_mo_492751.gram (raw r) Finset.univ).det) :=
    (continuous_gram_raw Finset.univ).matrix_det
  exact (measurableSet_singleton 0).compl.preimage hcont.measurable

private lemma ae_linearIndependent_rowLaw (m N : ℕ) (hm : m ≤ N) :
    ∀ᵐ r : Fin m → E N ∂ rowLaw m N, LinearIndependent ℝ r := by
  induction m with
  | zero =>
    exact ae_of_all _ fun r => linearIndependent_empty_type
  | succ m ih =>
    have hm_le : m ≤ N := by omega
    have hih := ih hm_le
    have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => stdGaussian (E N)) 0
    have hbad_zero : ((stdGaussian (E N)).prod (rowLaw m N))
        {p : E N × (Fin m → E N) | ¬ LinearIndependent ℝ (Fin.cons p.1 p.2)} = 0 := by
      have hmeas_bad : MeasurableSet
          {p : E N × (Fin m → E N) | ¬ LinearIndependent ℝ (Fin.cons p.1 p.2)} := by
        have hpre : {p : E N × (Fin m → E N) | ¬ LinearIndependent ℝ (Fin.cons p.1 p.2)} =
            (MeasurableEquiv.piFinSuccAbove (fun _ => E N) 0).symm ⁻¹'
              {r : Fin (m + 1) → E N | LinearIndependent ℝ r}ᶜ := by
          ext ⟨v, r⟩
          simp [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv]
        rw [hpre]
        exact (measurableSet_linearIndependent (m + 1) N).compl.preimage
          (MeasurableEquiv.piFinSuccAbove (fun _ => E N) 0).symm.measurable
      rw [Measure.prod_apply_symm hmeas_bad]
      refine lintegral_eq_zero_iff (measurable_measure_prodMk_right hmeas_bad) |>.mpr ?_
      filter_upwards [hih] with r hr
      let W : Submodule ℝ (E N) := Submodule.span ℝ (Set.range r)
      have hW_ne_top : W ≠ ⊤ := by
        intro htop
        have h1 : Module.finrank ℝ W = m := by
          rw [finrank_span_eq_card hr, Fintype.card_fin]
        have h2 : Module.finrank ℝ W = N := by
          rw [htop, finrank_top, finrank_euclideanSpace_fin]
        omega
      have hsub : {v : E N | ¬ LinearIndependent ℝ (Fin.cons v r)} ⊆ (W : Set (E N)) := by
        intro v hv
        by_contra hvW
        apply hv
        rw [Fintype.linearIndependent_iff]
        intro a ha
        have hcomb : a 0 • v + ∑ i : Fin m, a i.succ • r i = 0 := by
          simpa [Fin.sum_univ_succ] using ha
        have ha0 : a 0 = 0 := by
          by_contra hne
          have hv_mem : v ∈ W := by
            have heq : v = ∑ i : Fin m, (-(a 0)⁻¹ * a i.succ) • r i := by
              have h1 : a 0 • v = - ∑ i : Fin m, a i.succ • r i := eq_neg_of_add_eq_zero_left hcomb
              calc
                v = (a 0)⁻¹ • (a 0 • v) := by rw [inv_smul_smul₀ hne]
                _ = (a 0)⁻¹ • (- ∑ i : Fin m, a i.succ • r i) := by rw [h1]
                _ = ∑ i : Fin m, (-(a 0)⁻¹ * a i.succ) • r i := by
                    rw [smul_neg, Finset.smul_sum, ← Finset.sum_neg_distrib]
                    refine Finset.sum_congr rfl fun i _ => by
                      rw [smul_smul, neg_mul, neg_smul]
            rw [heq]
            exact Submodule.sum_mem W fun i _ =>
              Submodule.smul_mem W _ (Submodule.subset_span ⟨i, rfl⟩)
          exact hvW hv_mem
        have hrest : ∑ i : Fin m, a i.succ • r i = 0 := by
          simpa [ha0] using hcomb
        have ha_succ : ∀ i : Fin m, a i.succ = 0 := Fintype.linearIndependent_iff.mp hr _ hrest
        intro i
        exact Fin.cases ha0 ha_succ i
      exact measure_mono_null hsub (stdGaussian_proper_submodule_eq_zero W hW_ne_top)
    have hset : {r : Fin (m + 1) → E N | ¬ LinearIndependent ℝ r} =
        (MeasurableEquiv.piFinSuccAbove (fun _ => E N) 0) ⁻¹'
          {p : E N × (Fin m → E N) | ¬ LinearIndependent ℝ (Fin.cons p.1 p.2)} := by
      ext r
      have hcons : (Fin.cons (r 0) (fun j : Fin m => r j.succ) : Fin (m + 1) → E N) = r := by
        ext i; refine Fin.cases ?_ ?_ i <;> simp
      have hpair : (MeasurableEquiv.piFinSuccAbove (fun _ => E N) 0) r =
          (r 0, fun j : Fin m => r j.succ) := rfl
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, hpair, hcons]
    have hmeas_bad_set : MeasurableSet
        {p : E N × (Fin m → E N) | ¬ LinearIndependent ℝ (Fin.cons p.1 p.2)} := by
      have hpre : {p : E N × (Fin m → E N) | ¬ LinearIndependent ℝ (Fin.cons p.1 p.2)} =
          (MeasurableEquiv.piFinSuccAbove (fun _ => E N) 0).symm ⁻¹'
            {r : Fin (m + 1) → E N | LinearIndependent ℝ r}ᶜ := by
        ext ⟨v, r⟩
        simp [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv]
      rw [hpre]
      exact (measurableSet_linearIndependent (m + 1) N).compl.preimage
        (MeasurableEquiv.piFinSuccAbove (fun _ => E N) 0).symm.measurable
    rw [ae_iff]
    change rowLaw (m + 1) N {r : Fin (m + 1) → E N | ¬ LinearIndependent ℝ r} = 0
    rw [hset]
    unfold rowLaw
    rw [hmp.measure_preimage hmeas_bad_set.nullMeasurableSet]
    exact hbad_zero

private lemma lintegral_inv_proj_norm_sq {m N : ℕ} (hm : m + 1 ≤ N) (r' : Fin m → E N)
    (h_indep : LinearIndependent ℝ r') :
    ∫⁻ r₀ : E N,
        (ENNReal.ofReal (‖((Submodule.span ℝ (Set.range r'))ᗮ.orthogonalProjectionOnto r₀ : E N)‖ ^ 2))⁻¹
        ∂ stdGaussian (E N) =
      ((N - (m + 1) - 1 : ℕ) : ℝ≥0∞)⁻¹ := by
  let W : Submodule ℝ (E N) := Submodule.span ℝ (Set.range r')
  have hdimW : Module.finrank ℝ W = m := by
    rw [finrank_span_eq_card h_indep, Fintype.card_fin]
  have hdim_sum := W.finrank_add_finrank_orthogonal
  rw [hdimW, finrank_euclideanSpace_fin] at hdim_sum
  have hdim_orth : Module.finrank ℝ Wᗮ = N - m := by omega
  let k : ℕ := N - m
  have hk1 : 1 ≤ k := by omega
  let b := (stdOrthonormalBasis ℝ Wᗮ).reindex (finCongr hdim_orth)
  let iso : Wᗮ ≃ₗᵢ[ℝ] E k := b.repr
  have hnorm_eq : ∀ r₀ : E N,
      ‖(Wᗮ.orthogonalProjectionOnto r₀ : E N)‖ = ‖iso (Wᗮ.orthogonalProjectionOnto r₀)‖ := by
    intro r₀
    rw [iso.norm_map]
    rfl
  change ∫⁻ r₀ : E N, (ENNReal.ofReal (‖(Wᗮ.orthogonalProjectionOnto r₀ : E N)‖ ^ 2))⁻¹
      ∂ stdGaussian (E N) = _
  simp_rw [hnorm_eq]
  have hmeas_norm : Measurable (fun z : E k => (ENNReal.ofReal (‖z‖ ^ 2))⁻¹) :=
    (ENNReal.measurable_ofReal.comp (continuous_norm.pow 2).measurable).inv
  have hmap_comp : ((stdGaussian (E N)).map Wᗮ.orthogonalProjectionOnto).map iso =
      stdGaussian (E k) := by
    rw [stdGaussian_map_orthogonalProjectionOnto, stdGaussian_map iso]
  have hcomp_eval :
      (∫⁻ r₀ : E N, (ENNReal.ofReal (‖iso (Wᗮ.orthogonalProjectionOnto r₀)‖ ^ 2))⁻¹
        ∂ stdGaussian (E N)) =
      ∫⁻ z : E k, (ENNReal.ofReal (‖z‖ ^ 2))⁻¹ ∂ stdGaussian (E k) := by
    rw [← hmap_comp,
      lintegral_map hmeas_norm iso.continuous.measurable,
      lintegral_map (f := fun a : Wᗮ => (ENNReal.ofReal (‖iso a‖ ^ 2))⁻¹)
        (hmeas_norm.comp iso.continuous.measurable)
        Wᗮ.orthogonalProjectionOnto.continuous.measurable]
  rw [hcomp_eval, lintegral_inv_norm_sq_stdGaussian k hk1]
  have hk_sub : k - 2 = N - (m + 1) - 1 := by omega
  rw [hk_sub]

theorem main_solution : ∀ (n N : ℕ), 0 < n → n ≤ N → ∀ (u : Vec n), (∑ i, (u i) ^ 2) = 1 →
    (n : ℝ≥0∞) * ((N - n - 1 : ℕ) : ℝ≥0∞)⁻¹ ≤ expected N u ∧
    expected N u ≤ (n : ℝ≥0∞) * (N - n + 1 : ℕ) * ((N - n - 1 : ℕ) : ℝ≥0∞)⁻¹ ∧
    (expected N u < ⊤ ↔ n + 2 ≤ N) ∧
    ∀ v : Vec n, (∑ i, (v i) ^ 2) = 1 → expected N u = expected N v := by
  intro n N hn hnN u hu
  have hinv : ∀ v : Vec n, (∑ i, (v i) ^ 2) = 1 → expected N u = expected N v :=
    fun v hv => expected_eq_of_unit u v hu hv
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hn)
  let e₀ : Vec (m + 1) := Pi.single 0 1
  have he₀ : (∑ i : Fin (m + 1), (e₀ i) ^ 2) = 1 := by
    rw [Finset.sum_eq_single (0 : Fin (m + 1))]
    · simp [e₀]
    · intro i _ hi; simp [e₀, Pi.single_eq_of_ne hi]
    · intro h0; exact absurd (Finset.mem_univ _) h0
  have heq_e₀ : expected N u = expected N e₀ := hinv e₀ he₀
  have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => stdGaussian (E N)) 0
  have hsplit : expected N e₀ =
      ∫⁻ r' : Fin m → E N, ∫⁻ r₀ : E N, bestCost (raw (Fin.cons r₀ r')) e₀
        ∂ stdGaussian (E N) ∂ rowLaw m N := by
    unfold expected rowLaw
    have hcomp := (hmp.symm).lintegral_comp (measurable_bestCost_raw (N := N) e₀)
    rw [← hcomp]
    have hfun : (fun p : E N × (Fin m → E N) =>
        bestCost (raw ((MeasurableEquiv.piFinSuccAbove (fun _ => E N) 0).symm p)) e₀) =
        fun p => bestCost (raw (Fin.cons p.1 p.2)) e₀ := by
      ext ⟨r₀, r'⟩
      congr 2
      ext i
      simp [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv]
    rw [hfun]
    have hmeas_prod : Measurable (fun p : E N × (Fin m → E N) =>
        bestCost (raw (Fin.cons p.1 p.2)) e₀) := by
      rw [← hfun]
      exact (measurable_bestCost_raw (N := N) e₀).comp
        (MeasurableEquiv.piFinSuccAbove (fun _ => E N) 0).symm.measurable
    exact lintegral_prod_symm _ hmeas_prod.aemeasurable
  have hinner_bounds : ∀ r' : Fin m → E N, LinearIndependent ℝ r' →
      ((m + 1 : ℕ) : ℝ≥0∞) * ((N - (m + 1) - 1 : ℕ) : ℝ≥0∞)⁻¹ ≤
          (∫⁻ r₀ : E N, bestCost (raw (Fin.cons r₀ r')) e₀ ∂ stdGaussian (E N)) ∧
      (∫⁻ r₀ : E N, bestCost (raw (Fin.cons r₀ r')) e₀ ∂ stdGaussian (E N)) ≤
          ((m + 1 : ℕ) : ℝ≥0∞) * ((N - (m + 1) + 1 : ℕ) : ℝ≥0∞) *
            ((N - (m + 1) - 1 : ℕ) : ℝ≥0∞)⁻¹ := by
    intro r' hr'
    let W : Submodule ℝ (E N) := Submodule.span ℝ (Set.range r')
    have hW_ne_top : W ≠ ⊤ := by
      intro htop
      have h1 : Module.finrank ℝ W = m := by
        rw [finrank_span_eq_card hr', Fintype.card_fin]
      have h2 : Module.finrank ℝ W = N := by
        rw [htop, finrank_top, finrank_euclideanSpace_fin]
      omega
    have hae_nz : ∀ᵐ r₀ : E N ∂ stdGaussian (E N),
        (Wᗮ.orthogonalProjectionOnto r₀ : E N) ≠ 0 := by
      rw [ae_iff]
      have hsub : {r₀ : E N | ¬ ((Wᗮ.orthogonalProjectionOnto r₀ : E N) ≠ 0)} ⊆ (W : Set (E N)) := by
        intro r₀ hr₀
        simp only [Set.mem_ofPred_eq, not_not] at hr₀
        have horth := congr_arg (fun f : E N →L[ℝ] E N => f r₀) (Submodule.starProjection_orthogonal' W)
        simp only [sub_apply, one_apply_eq_self, Submodule.starProjection_apply] at horth
        have hmem : r₀ = (W.orthogonalProjectionOnto r₀ : E N) := by
          rw [hr₀] at horth
          exact eq_of_sub_eq_zero horth.symm
        rw [hmem]
        exact Submodule.coe_mem (W.orthogonalProjectionOnto r₀)
      exact measure_mono_null hsub (stdGaussian_proper_submodule_eq_zero W hW_ne_top)
    have hsand_ae : ∀ᵐ r₀ : E N ∂ stdGaussian (E N),
        ((m + 1 : ℕ) : ℝ≥0∞) * (ENNReal.ofReal (‖(Wᗮ.orthogonalProjectionOnto r₀ : E N)‖ ^ 2))⁻¹ ≤
          bestCost (raw (Fin.cons r₀ r')) e₀ ∧
        bestCost (raw (Fin.cons r₀ r')) e₀ ≤
          ((m + 1 : ℕ) : ℝ≥0∞) * ((N - m : ℕ) : ℝ≥0∞) *
            (ENNReal.ofReal (‖(Wᗮ.orthogonalProjectionOnto r₀ : E N)‖ ^ 2))⁻¹ := by
      filter_upwards [hae_nz] with r₀ hr₀
      have hsucc : (fun i : Fin m => (Fin.cons r₀ r' : Fin (m + 1) → E N) i.succ) = r' := by
        ext i; simp
      have h0 : (Fin.cons r₀ r' : Fin (m + 1) → E N) 0 = r₀ := by simp
      have hs := deterministic_sandwich (Fin.cons r₀ r') (by simpa [hsucc] using hr')
        (by simpa [W, hsucc, h0] using hr₀)
      simpa [W, hsucc, h0, e₀] using hs
    have hval := lintegral_inv_proj_norm_sq hnN r' hr'
    have hNm : N - m = N - (m + 1) + 1 := by omega
    have hmeas_proj : Measurable (fun r₀ : E N =>
        (ENNReal.ofReal (‖(Wᗮ.orthogonalProjectionOnto r₀ : E N)‖ ^ 2))⁻¹) :=
      (ENNReal.measurable_ofReal.comp
        ((continuous_norm.comp
          (continuous_subtype_val.comp Wᗮ.orthogonalProjectionOnto.continuous)).pow 2).measurable).inv
    constructor
    · calc
        ((m + 1 : ℕ) : ℝ≥0∞) * ((N - (m + 1) - 1 : ℕ) : ℝ≥0∞)⁻¹
          = ((m + 1 : ℕ) : ℝ≥0∞) *
              ∫⁻ r₀ : E N, (ENNReal.ofReal (‖(Wᗮ.orthogonalProjectionOnto r₀ : E N)‖ ^ 2))⁻¹
                ∂ stdGaussian (E N) := by rw [hval]
        _ = ∫⁻ r₀ : E N,
              ((m + 1 : ℕ) : ℝ≥0∞) *
                (ENNReal.ofReal (‖(Wᗮ.orthogonalProjectionOnto r₀ : E N)‖ ^ 2))⁻¹
              ∂ stdGaussian (E N) := (lintegral_const_mul _ hmeas_proj).symm
        _ ≤ ∫⁻ r₀ : E N, bestCost (raw (Fin.cons r₀ r')) e₀ ∂ stdGaussian (E N) :=
            lintegral_mono_ae (hsand_ae.mono fun _ h => h.1)
    · calc
        ∫⁻ r₀ : E N, bestCost (raw (Fin.cons r₀ r')) e₀ ∂ stdGaussian (E N)
          ≤ ∫⁻ r₀ : E N,
              (((m + 1 : ℕ) : ℝ≥0∞) * ((N - m : ℕ) : ℝ≥0∞)) *
                (ENNReal.ofReal (‖(Wᗮ.orthogonalProjectionOnto r₀ : E N)‖ ^ 2))⁻¹
              ∂ stdGaussian (E N) :=
            lintegral_mono_ae (hsand_ae.mono fun _ h => h.2)
        _ = (((m + 1 : ℕ) : ℝ≥0∞) * ((N - m : ℕ) : ℝ≥0∞)) *
              ∫⁻ r₀ : E N, (ENNReal.ofReal (‖(Wᗮ.orthogonalProjectionOnto r₀ : E N)‖ ^ 2))⁻¹
                ∂ stdGaussian (E N) := lintegral_const_mul _ hmeas_proj
        _ = ((m + 1 : ℕ) : ℝ≥0∞) * ((N - (m + 1) + 1 : ℕ) : ℝ≥0∞) *
              ((N - (m + 1) - 1 : ℕ) : ℝ≥0∞)⁻¹ := by rw [hval, hNm]
  have hae_indep := ae_linearIndependent_rowLaw m N (by omega)
  have hlow : ((m + 1 : ℕ) : ℝ≥0∞) * ((N - (m + 1) - 1 : ℕ) : ℝ≥0∞)⁻¹ ≤ expected N u := by
    rw [heq_e₀, hsplit]
    calc
      ((m + 1 : ℕ) : ℝ≥0∞) * ((N - (m + 1) - 1 : ℕ) : ℝ≥0∞)⁻¹
        = ∫⁻ _ : Fin m → E N, ((m + 1 : ℕ) : ℝ≥0∞) * ((N - (m + 1) - 1 : ℕ) : ℝ≥0∞)⁻¹
            ∂ rowLaw m N := by simp
      _ ≤ ∫⁻ r' : Fin m → E N,
            ∫⁻ r₀ : E N, bestCost (raw (Fin.cons r₀ r')) e₀ ∂ stdGaussian (E N)
            ∂ rowLaw m N :=
          lintegral_mono_ae (hae_indep.mono fun r' hr' => (hinner_bounds r' hr').1)
  have hup : expected N u ≤
      ((m + 1 : ℕ) : ℝ≥0∞) * ((N - (m + 1) + 1 : ℕ) : ℝ≥0∞) *
        ((N - (m + 1) - 1 : ℕ) : ℝ≥0∞)⁻¹ := by
    rw [heq_e₀, hsplit]
    calc
      ∫⁻ r' : Fin m → E N,
          ∫⁻ r₀ : E N, bestCost (raw (Fin.cons r₀ r')) e₀ ∂ stdGaussian (E N)
          ∂ rowLaw m N
        ≤ ∫⁻ _ : Fin m → E N,
            ((m + 1 : ℕ) : ℝ≥0∞) * ((N - (m + 1) + 1 : ℕ) : ℝ≥0∞) *
              ((N - (m + 1) - 1 : ℕ) : ℝ≥0∞)⁻¹
            ∂ rowLaw m N :=
          lintegral_mono_ae (hae_indep.mono fun r' hr' => (hinner_bounds r' hr').2)
      _ = ((m + 1 : ℕ) : ℝ≥0∞) * ((N - (m + 1) + 1 : ℕ) : ℝ≥0∞) *
            ((N - (m + 1) - 1 : ℕ) : ℝ≥0∞)⁻¹ := by simp
  have hfin : expected N u < ⊤ ↔ (m + 1) + 2 ≤ N := by
    constructor
    · intro hlt
      by_contra hnot
      have hzero : N - (m + 1) - 1 = 0 := by omega
      rw [hzero, Nat.cast_zero, ENNReal.inv_zero,
        ENNReal.mul_top (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m))] at hlow
      exact not_lt_of_ge hlow hlt
    · intro hge
      have hpos : N - (m + 1) - 1 ≠ 0 := by omega
      refine lt_of_le_of_lt hup ?_
      refine ENNReal.mul_lt_top ?_ ?_
      · exact ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) (ENNReal.natCast_lt_top _)
      · exact ENNReal.inv_lt_top.mpr (pos_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr hpos))
  exact ⟨hlow, hup, hfin, hinv⟩

end OMAProof_mo_492751

theorem OMA.solution : type_of% @OMA.S_mo_492751.main :=
  OMAProof_mo_492751.main_solution
