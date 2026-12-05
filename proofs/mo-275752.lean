import OMAStatements.S_mo_275752

open Matrix Filter
open scoped Topology

open OMA.S_mo_275752

private theorem hypograph {n : ℕ} (C : Covariance n) (hc : C.PosDef) (m : Missing n) (t : ℝ) :
    (maskLMI C m t).PosSemidef ↔ t ≤ maskRisk C m := by
  have hA : (observedBlock C m).PosDef := hc.submatrix Subtype.val_injective
  letI : Invertible (observedBlock C m) := hA.isUnit.invertible
  rw [maskLMI, PosDef.fromBlocks₁₁ _ _ hA]
  have heq : diagonal (fun _ : Unit ↦ missingTotal C m - t) -
      (crossColumn C m)ᴴ * (observedBlock C m)⁻¹ * crossColumn C m =
      diagonal (fun _ : Unit ↦ maskRisk C m - t) := by
    ext i j
    cases i; cases j
    simp [maskRisk]
    ring
  rw [heq, posSemidef_diagonal_iff]
  simp [sub_nonneg]

private theorem identity_mask {n : ℕ} (m : Missing n) :
    maskRisk (1 : Covariance n) m = m.card := by
  have hC : crossColumn (1 : Covariance n) m = 0 := by
    ext i u
    simp [crossColumn, Matrix.one_apply, Finset.sum_ite_eq, i.property]
  have hD : missingTotal (1 : Covariance n) m = m.card := by
    simp [missingTotal, Matrix.one_apply, Finset.sum_ite_eq]
  simp [maskRisk, hC, hD]

private theorem affine_LMI {n : ℕ} (C D : Covariance n) (m : Missing n) (α β t u : ℝ) :
    maskLMI (α • C + β • D) m (α*t+β*u) = α • maskLMI C m t + β • maskLMI D m u := by
  have hTotal : missingTotal (α • C + β • D) m =
      α * missingTotal C m + β * missingTotal D m := by
    simp only [missingTotal, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Finset.sum_add_distrib, Finset.mul_sum]
  ext i j
  cases i <;> cases j <;>
    simp [maskLMI, observedBlock, crossColumn, hTotal, Finset.sum_add_distrib, Finset.mul_sum,
      Matrix.smul_apply, Matrix.add_apply, smul_eq_mul] <;> ring

private theorem regularize {n : ℕ} (law : Missing n → ℝ) (hLaw : ∀ m, 0 ≤ law m)
    (C : Covariance n) (t : Missing n → ℝ) (hC : feasible C t)
    (ε : ℝ) (he : 0 < ε) (he1 : ε ≤ 1) :
    let D := (1-ε) • C + ε • (1 : Covariance n)
    D.PosDef ∧ isCorrelation D ∧
      (1-ε) * expectation law t + ε * expectation law (fun m ↦ m.card) ≤ risk law D := by
  dsimp only
  let D := (1-ε) • C + ε • (1 : Covariance n)
  have hA : 0 ≤ 1-ε := by linarith
  have hd : D.PosDef := Matrix.PosDef.posSemidef_add (hC.1.smul hA) (Matrix.PosDef.one.smul he)
  have hdiag : isCorrelation D := by
    intro i
    simp [D, Matrix.smul_apply, smul_eq_mul, hC.2.1 i]
  refine ⟨hd,hdiag,?_⟩
  have hh (m : Missing n) : (1-ε)*t m + ε*m.card ≤ maskRisk D m := by
    apply (hypograph D hd m _).mp
    unfold D
    rw [affine_LMI]
    exact ((hC.2.2 m).smul hA).add
      (((hypograph 1 Matrix.PosDef.one m _).mpr (identity_mask m).ge).smul he.le)
  unfold risk expectation
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro m hm
  nlinarith only [mul_le_mul_of_nonneg_left (hh m) (hLaw m)]

private theorem upper_equivalence {n : ℕ} (law : Missing n → ℝ) (hw : ∀ m, 0 ≤ law m) (U : ℝ) :
    (∀ C : Covariance n, C.PosDef → isCorrelation C → risk law C ≤ U) ↔
    (∀ (C : Covariance n) (t : Missing n → ℝ), feasible C t → expectation law t ≤ U) := by
  constructor
  · intro h C t hf
    let ε : ℕ → ℝ := fun k ↦ ((k:ℝ)+1)⁻¹
    have he (k : ℕ) : 0 < ε k := by
      change 0 < ((k:ℝ)+1)⁻¹
      positivity
    have he1 (k : ℕ) : ε k ≤ 1 := by
      change ((k:ℝ)+1)⁻¹ ≤ 1
      exact inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k])
    have hε : Tendsto ε atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
    have hL : Tendsto (fun k ↦ (1-ε k) * expectation law t +
        ε k * expectation law (fun m ↦ m.card)) atTop (𝓝 (expectation law t)) := by
      simpa using (((tendsto_const_nhds (x := (1:ℝ))).sub hε).mul
        (tendsto_const_nhds (x := expectation law t))).add
        (hε.mul (tendsto_const_nhds (x := expectation law (fun m ↦ m.card))))
    apply le_of_tendsto hL
    filter_upwards with k
    obtain ⟨hP,hD,hR⟩ := regularize law hw C t hf (ε k) (he k) (he1 k)
    exact hR.trans (h _ hP hD)
  · intro h C hC hd
    exact h C (maskRisk C) ⟨hC.posSemidef, hd, fun m ↦ (hypograph C hC m _).mpr le_rfl⟩

private theorem empty_mask {n : ℕ} (C : Covariance n) : maskRisk C ∅ = 0 := by
  have hb : crossColumn C ∅ = 0 := by ext i u; simp [crossColumn]
  simp [maskRisk, missingTotal, hb]

private theorem univ_mask {n : ℕ} (C : Covariance n) :
    maskRisk C Finset.univ = ∑ i, ∑ j, C i j := by
  have hb : crossColumn C Finset.univ = 0 := by
    ext i u
    exact (i.property (Finset.mem_univ _)).elim
  simp [maskRisk, missingTotal, hb]

private theorem single_mask (C : Covariance 2) (hC : isCorrelation C) (i j : Fin 2)
    (hij : i ≠ j) : maskRisk C {i} = 1 - (C j i)^2 := by
  have hOne : ∀ k : Observed ({i} : Missing 2), k.val = j := by
    intro k
    let k' := k.val
    have hk : k' ≠ i := by simpa using k.property
    change k' = j
    clear_value k'
    fin_cases i <;> fin_cases j <;> fin_cases k' <;> simp_all
  let j' : Observed ({i} : Missing 2) := ⟨j, by simpa using hij.symm⟩
  have huni : ∀ k : Observed ({i} : Missing 2), k = j' := fun k ↦ Subtype.ext (hOne k)
  letI : Unique (Observed ({i} : Missing 2)) := ⟨⟨j'⟩, huni⟩
  have hOb : observedBlock C {i} = 1 := by
    ext a b
    rw [huni a, huni b]
    simpa [observedBlock, j'] using hC j
  rw [maskRisk, hOb, inv_one, Matrix.mul_one]
  simp [missingTotal, crossColumn, Matrix.mul_apply, hOne, hC i, pow_two]

private theorem all_masks : (Finset.univ : Finset (Missing 2)) =
    {∅, {(0 : Fin 2)}, {(1 : Fin 2)}, Finset.univ} := by decide

private theorem law_sums :
    (∑ m, together m = 1) ∧ (∑ m, apart m = 1) ∧
    ∀ i, marginal together i = marginal apart i := by
  constructor
  · rw [all_masks]
    have h0 : ({(0 : Fin 2)} : Missing 2) ≠ Finset.univ := by decide
    have h1 : ({(1 : Fin 2)} : Missing 2) ≠ Finset.univ := by decide
    have d0 : (∅ : Missing 2) ∉ ({{0}, {1}, Finset.univ} : Finset (Missing 2)) := by decide
    have d1 : ({0} : Missing 2) ∉ ({{1}, Finset.univ} : Finset (Missing 2)) := by decide
    have d2 : ({1} : Missing 2) ∉ ({Finset.univ} : Finset (Missing 2)) := by decide
    rw [Finset.sum_insert d0, Finset.sum_insert d1, Finset.sum_insert d2, Finset.sum_singleton]
    norm_num [together, h0, h1]
  constructor
  · rw [all_masks]
    norm_num [apart, Finset.sum_insert, Finset.sum_singleton]
  · intro i
    fin_cases i <;> unfold marginal <;> rw [all_masks] <;>
      norm_num [together, apart, Finset.sum_insert, Finset.sum_singleton]

private theorem two_risks (C : Covariance 2) (hp : C.PosDef) (hd : isCorrelation C) :
    risk together C = 1 + C 0 1 ∧ risk apart C = 1 - (C 0 1)^2 := by
  have hsym : C 1 0 = C 0 1 := by
    have H := congrFun (congrFun hp.isHermitian (0 : Fin 2)) (1 : Fin 2)
    simpa [Matrix.conjTranspose_apply] using H
  constructor
  · unfold risk expectation
    rw [all_masks]
    norm_num [together, Finset.sum_insert, Finset.sum_singleton, empty_mask,
      univ_mask, Fin.sum_univ_two, hd 0, hd 1, hsym]
    ring
  · unfold risk expectation
    rw [all_masks]
    norm_num [apart, Finset.sum_insert, Finset.sum_singleton, empty_mask,
      single_mask C hd 0 1 (by decide), single_mask C hd 1 0 (by decide), hsym]
    ring

private def twoCorrelation (r : ℝ) : Covariance 2 :=
  Matrix.of (fun i j ↦ if i = j then 1 else r)

private theorem twoDiag (r : ℝ) : isCorrelation (twoCorrelation r) := by
  intro i
  simp [twoCorrelation]

private theorem twoPos (r : ℝ) (hr : 0 ≤ r) (hr1 : r < 1) : (twoCorrelation r).PosDef := by
  apply Matrix.PosDef.of_dotProduct_mulVec_pos
  · ext i j
    simp [twoCorrelation, Matrix.conjTranspose_apply, eq_comm (a := j)]
  · intro x hx
    have hq : star x ⬝ᵥ (twoCorrelation r *ᵥ x) =
        (x 0 + r*x 1)^2 + (1-r^2)*x 1^2 := by
      simp [twoCorrelation, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      ring
    rw [hq]
    by_cases h : x 1 = 0
    · have h0 : x 0 ≠ 0 := by
        intro h0
        apply hx
        funext i
        fin_cases i <;> simp [h0,h]
      simpa [h] using sq_pos_of_ne_zero h0
    · have H : 0 < 1-r^2 := by nlinarith
      exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos H (sq_pos_of_ne_zero h))

private theorem correlation_entry_lt (C : Covariance 2) (hp : C.PosDef)
    (hd : isCorrelation C) : C 0 1 < 1 := by
  have hsym : C 1 0 = C 0 1 := by
    have H := congrFun (congrFun hp.isHermitian (0 : Fin 2)) (1 : Fin 2)
    simpa [Matrix.conjTranspose_apply] using H
  have hx : (![1, -1] : Fin 2 → ℝ) ≠ 0 := by
    intro h
    have H := congrFun h (0 : Fin 2)
    norm_num at H
  have hq := hp.dotProduct_mulVec_pos hx
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hd 0, hd 1, hsym] at hq
  linarith

private theorem scale_optimum :
    IsLUB {v : ℝ | ∃ C : Covariance 2, C.PosDef ∧ isCorrelation C ∧ v = risk together C} 2 ∧
    IsGreatest {v : ℝ | ∃ C : Covariance 2, C.PosDef ∧ isCorrelation C ∧ v = risk apart C} 1 := by
  have hr0 : (twoCorrelation 0).PosDef := twoPos 0 le_rfl (by norm_num)
  have hzero : (twoCorrelation 0) 0 1 = 0 := by norm_num [twoCorrelation]
  constructor
  · constructor
    · rintro _ ⟨C,hC,hd,rfl⟩
      rw [(two_risks C hC hd).1]
      linarith [correlation_entry_lt C hC hd]
    · intro U hU
      have hbase : 1 ≤ U := hU ⟨_, hr0, twoDiag 0, by
        rw [(two_risks _ hr0 (twoDiag 0)).1, hzero, add_zero]⟩
      by_contra! hcut
      have hr : (twoCorrelation (U/2)).PosDef := twoPos _ (by linarith) (by linarith)
      have hbound := hU ⟨_, hr, twoDiag (U/2), rfl⟩
      rw [(two_risks _ hr (twoDiag (U/2))).1] at hbound
      norm_num [twoCorrelation] at hbound
      linarith
  · constructor
    · exact ⟨_, hr0, twoDiag 0, by rw [(two_risks _ hr0 (twoDiag 0)).2, hzero]; norm_num⟩
    · rintro _ ⟨C,hC,hd,rfl⟩
      rw [(two_risks C hC hd).2]
      nlinarith [sq_nonneg (C 0 1)]

theorem OMA.solution : type_of% @OMA.S_mo_275752.main := by
  intro n
  exact ⟨hypograph, regularize, upper_equivalence, empty_mask, law_sums.1, law_sums.2.1,
    law_sums.2.2, two_risks, scale_optimum.1, scale_optimum.2⟩
