import OMAStatements.S_mo_281871

namespace OMAProof_mo_281871

open MeasureTheory ProbabilityTheory Finset OMA.S_mo_281871
open scoped BigOperators ENNReal
open Classical

private lemma finite_miss_bound {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (F : Finset (Set Ω)) (ε : ℝ) (_hε : 0 < ε)
    (hF : ∀ A ∈ F, MeasurableSet A ∧ ε ≤ P.real A) (n : ℕ) :
    1 - (F.card : ℝ) * (1 - ε) ^ n ≤
      (Measure.pi (fun _ : Fin n => P)).real {x | ∀ A ∈ F, ∃ i : Fin n, x i ∈ A} := by
  let μ := Measure.pi (fun _ : Fin n => P)
  by_cases hne : F.Nonempty
  · obtain ⟨A₀, hA₀⟩ := hne
    have hε1 : ε ≤ 1 := (hF A₀ hA₀).2.trans measureReal_le_one
    let E : Set (Fin n → Ω) := {x | ∃ A ∈ F, ∀ i : Fin n, x i ∉ A}
    have hE_meas : MeasurableSet E := by
      have hE_eq : E = ⋃ A ∈ F, Set.univ.pi (fun _ : Fin n => Aᶜ) := by
        ext x; simp [E, Set.mem_pi]
      rw [hE_eq]
      exact Finset.measurableSet_biUnion F fun A hA =>
        MeasurableSet.univ_pi fun _ => (hF A hA).1.compl
    have hcompl : {x : Fin n → Ω | ∀ A ∈ F, ∃ i : Fin n, x i ∈ A} = Eᶜ := by
      ext x; simp [E]
    rw [hcompl, measureReal_compl hE_meas, probReal_univ]
    have hE_le : μ.real E ≤ (F.card : ℝ) * (1 - ε) ^ n := by
      have hE_eq : E = ⋃ A ∈ F, Set.univ.pi (fun _ : Fin n => Aᶜ) := by
        ext x; simp [E, Set.mem_pi]
      rw [hE_eq]
      refine (measureReal_biUnion_finset_le F _).trans ?_
      calc
        ∑ A ∈ F, μ.real (Set.univ.pi fun _ : Fin n => Aᶜ)
          = ∑ A ∈ F, (1 - P.real A) ^ n := by
              refine Finset.sum_congr rfl fun A hA => ?_
              rw [Measure.real_def, Measure.pi_pi]
              simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
                ENNReal.toReal_pow, ← Measure.real_def]
              rw [measureReal_compl (hF A hA).1, probReal_univ]
        _ ≤ ∑ _A ∈ F, (1 - ε) ^ n := by
              refine Finset.sum_le_sum fun A hA => ?_
              exact pow_le_pow_left₀ (sub_nonneg.mpr measureReal_le_one)
                (sub_le_sub_left (hF A hA).2 1) n
        _ = (F.card : ℝ) * (1 - ε) ^ n := by simp
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    subst hne
    have huniv : {x : Fin n → Ω | ∀ A ∈ (∅ : Finset (Set Ω)), ∃ i : Fin n, x i ∈ A} = Set.univ := by
      ext x; simp
    rw [huniv, probReal_univ]
    simp

private lemma vcDim_zero_unique {Ω : Type*} (F : Set (Set Ω)) (hvc : VCDimLe F 0)
    {A B : Set Ω} (hA : A ∈ F) (hB : B ∈ F) : A = B := by
  by_contra hne
  have hdiff : ∃ x : Ω, (x ∈ A) ≠ (x ∈ B) := by
    by_contra hall
    push Not at hall
    exact hne (Set.ext fun x => eq_iff_iff.mp (hall x))
  obtain ⟨x, hx⟩ := hdiff
  have hsh : Shatters F ({x} : Finset Ω) := by
    intro T hT
    rw [Finset.subset_singleton_iff] at hT
    rcases hT with rfl | rfl
    · by_cases hxA : x ∈ A
      · refine ⟨B, hB, fun y hy => ?_⟩
        rw [Finset.mem_singleton] at hy
        rw [hy]
        have hxB : x ∉ B := fun h => hx (eq_iff_iff.mpr ⟨fun _ => h, fun _ => hxA⟩)
        simp [hxB]
      · exact ⟨A, hA, fun y hy => by rw [Finset.mem_singleton] at hy; rw [hy]; simp [hxA]⟩
    · by_cases hxA : x ∈ A
      · exact ⟨A, hA, fun y hy => by rw [Finset.mem_singleton] at hy; rw [hy]; simp [hxA]⟩
      · refine ⟨B, hB, fun y hy => ?_⟩
        rw [Finset.mem_singleton] at hy
        rw [hy]
        have hxB : x ∈ B := by
          by_contra h
          exact hx (eq_iff_iff.mpr ⟨fun h1 => absurd h1 hxA, fun h2 => absurd h2 h⟩)
        simp [hxB]
  have hcard := hvc {x} hsh
  simp at hcard

private lemma exp_neg_le_two_rpow {x : ℝ} (hx : 0 ≤ x) :
    Real.exp (-x) ≤ (2 : ℝ) ^ (-x / 2) := by
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), Real.exp_le_exp]
  have hlog : Real.log 2 ≤ 2 := Real.log_two_lt_d9.le.trans (by norm_num)
  nlinarith

private lemma small_neps_bound {x : ℝ} (hx0 : 0 ≤ x) (hx8 : x ≤ 8) :
    1 ≤ 2 * (1 + 2 * x) * (2 : ℝ) ^ (-x / 2) := by
  by_cases hx2 : x ≤ 2
  · have h1 : (2 : ℝ) ^ (-(1 : ℝ)) ≤ (2 : ℝ) ^ (-x / 2) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have h2 : (1 : ℝ) / 2 ≤ (2 : ℝ) ^ (-x / 2) := by
      have hpow : (2 : ℝ) ^ (-(1 : ℝ)) = 1 / 2 := by norm_num
      linarith
    nlinarith
  · push Not at hx2
    by_cases hx4 : x ≤ 4
    · have h1 : (2 : ℝ) ^ (-(2 : ℝ)) ≤ (2 : ℝ) ^ (-x / 2) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      have h2 : (1 : ℝ) / 4 ≤ (2 : ℝ) ^ (-x / 2) := by
        have hpow : (2 : ℝ) ^ (-(2 : ℝ)) = 1 / 4 := by norm_num
        linarith
      nlinarith
    · push Not at hx4
      have h1 : (2 : ℝ) ^ (-(4 : ℝ)) ≤ (2 : ℝ) ^ (-x / 2) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      have h2 : (1 : ℝ) / 16 ≤ (2 : ℝ) ^ (-x / 2) := by
        have hpow : (2 : ℝ) ^ (-(4 : ℝ)) = 1 / 16 := by norm_num
        linarith
      nlinarith

private lemma chebyshev_hits {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {A : Set Ω} (hA : MeasurableSet A) {ε : ℝ}
    (hε : 0 < ε) (hp : ε ≤ P.real A) {n : ℕ} (hnε : 8 ≤ (n : ℝ) * ε) :
    (1 / 2 : ℝ) ≤
      (Measure.pi (fun _ : Fin n => P)).real
        {x : Fin n → Ω | (n : ℝ) * ε / 2 ≤ ((Finset.univ.filter fun j => x j ∈ A).card : ℝ)} := by
  let μ := Measure.pi (fun _ : Fin n => P)
  let Y : Fin n → (Fin n → Ω) → ℝ := fun j x => A.indicator 1 (x j)
  have hY_meas : ∀ j, Measurable (Y j) := fun j =>
    (measurable_const.indicator hA).comp (measurable_pi_apply j)
  have hY_memLp : ∀ j, MemLp (Y j) 2 μ := fun j => by
    refine MemLp.of_bound (hY_meas j).aestronglyMeasurable 1 (Filter.Eventually.of_forall fun x => ?_)
    dsimp [Y, Set.indicator]
    split_ifs <;> norm_num
  have hY_int : ∀ j, ∫ x, Y j x ∂μ = P.real A := fun j => by
    have hmp := measurePreserving_eval (fun _ : Fin n => P) j
    have heq : ∫ x, Y j x ∂μ = ∫ x, A.indicator (1 : Ω → ℝ) (Function.eval j x) ∂μ := rfl
    rw [heq, ← integral_map (measurable_pi_apply j).aemeasurable
      (measurable_const.indicator hA).aestronglyMeasurable, hmp.map_eq]
    exact integral_indicator_one hA
  have hY_var : ∀ j, Var[Y j; μ] ≤ P.real A := fun j => by
    rw [variance_eq_sub (hY_memLp j)]
    have hsq : (Y j) ^ 2 = Y j := by
      ext x
      dsimp [Y, Set.indicator]
      split_ifs <;> norm_num
    rw [hsq, hY_int j]
    nlinarith [sq_nonneg (P.real A)]
  have h_indep : iIndepFun Y μ := by
    have hbase := iIndepFun_pi (μ := fun _ : Fin n => P)
      (X := fun _ : Fin n => A.indicator (1 : Ω → ℝ))
      fun _ => (measurable_const.indicator hA).aemeasurable
    simpa [Y] using hbase
  let N : (Fin n → Ω) → ℝ := fun x => ∑ j : Fin n, Y j x
  have hN_eval : ∀ x, N x = ((Finset.univ.filter fun j => x j ∈ A).card : ℝ) := fun x => by
    simp only [N, Y, Set.indicator_apply, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> simp
  have hN_fun : N = ∑ j : Fin n, Y j := by ext x; simp [N]
  have hN_memLp : MemLp N 2 μ := by
    rw [hN_fun]
    exact memLp_finsetSum' Finset.univ fun j _ => hY_memLp j
  have hN_int : ∫ x, N x ∂μ = (n : ℝ) * P.real A := by
    simp only [N]
    rw [integral_finsetSum _ fun j _ => (hY_memLp j).integrable one_le_two]
    simp [hY_int]
  have hN_var : Var[N; μ] ≤ (n : ℝ) * P.real A := by
    have hpair : ((Finset.univ : Finset (Fin n)) : Set (Fin n)).Pairwise fun i j => Y i ⟂ᵢ[μ] Y j :=
      fun i _ j _ hij => h_indep.indepFun hij
    rw [hN_fun, show (∑ j : Fin n, Y j) = ∑ j ∈ Finset.univ, Y j from rfl]
    rw [IndepFun.variance_sum (fun j _ => hY_memLp j) hpair]
    calc
      ∑ _j ∈ Finset.univ, Var[Y _j; μ] ≤ ∑ _j ∈ (Finset.univ : Finset (Fin n)), P.real A :=
        Finset.sum_le_sum fun j _ => hY_var j
      _ = (n : ℝ) * P.real A := by simp
  have hnp_pos : 0 < (n : ℝ) * P.real A := by
    have hn_pos : (0 : ℝ) < n := by
      by_contra h0
      have hn0 : (n : ℝ) ≤ 0 := not_lt.mp h0
      have : (n : ℝ) * ε ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hn0 hε.le
      linarith
    exact mul_pos hn_pos (hε.trans_le hp)
  have hc_pos : 0 < (n : ℝ) * P.real A / 2 := by linarith
  have h_cheb := ProbabilityTheory.meas_ge_le_variance_div_sq hN_memLp hc_pos
  have hS_meas : MeasurableSet
      {x : Fin n → Ω | (n : ℝ) * ε / 2 ≤ ((Finset.univ.filter fun j => x j ∈ A).card : ℝ)} := by
    have hN_meas : Measurable N := Finset.measurable_fun_sum Finset.univ fun j _ => hY_meas j
    have heq : {x : Fin n → Ω | (n : ℝ) * ε / 2 ≤ ((Finset.univ.filter fun j => x j ∈ A).card : ℝ)} =
        {x | (n : ℝ) * ε / 2 ≤ N x} := by
      ext x; simp only [Set.mem_ofPred_eq, hN_eval x]
    rw [heq]
    exact measurableSet_le measurable_const hN_meas
  have h_sub :
      {x : Fin n → Ω | (n : ℝ) * ε / 2 ≤ ((Finset.univ.filter fun j => x j ∈ A).card : ℝ)}ᶜ ⊆
        {x : Fin n → Ω | (n : ℝ) * P.real A / 2 ≤ |N x - ∫ y, N y ∂μ|} := by
    intro x hx
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hx ⊢
    rw [← hN_eval x] at hx
    rw [hN_int]
    have h1 : N x < (n : ℝ) * P.real A / 2 := by
      have : (n : ℝ) * ε ≤ (n : ℝ) * P.real A := mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg n)
      linarith
    rw [abs_of_neg (by linarith)]
    linarith
  have h_compl_le :
      μ.real {x : Fin n → Ω | (n : ℝ) * ε / 2 ≤ ((Finset.univ.filter fun j => x j ∈ A).card : ℝ)}ᶜ ≤
        1 / 2 := by
    have hnp_ne : (n : ℝ) * P.real A ≠ 0 := hnp_pos.ne'
    calc
      μ.real {x | (n : ℝ) * ε / 2 ≤ ((Finset.univ.filter fun j => x j ∈ A).card : ℝ)}ᶜ
        ≤ μ.real {x | (n : ℝ) * P.real A / 2 ≤ |N x - ∫ y, N y ∂μ|} :=
          measureReal_mono h_sub
      _ ≤ (ENNReal.ofReal (Var[N; μ] / ((n : ℝ) * P.real A / 2) ^ 2)).toReal :=
          ENNReal.toReal_mono ENNReal.ofReal_ne_top h_cheb
      _ = Var[N; μ] / ((n : ℝ) * P.real A / 2) ^ 2 :=
          ENNReal.toReal_ofReal (div_nonneg (variance_nonneg N μ) (sq_nonneg _))
      _ ≤ ((n : ℝ) * P.real A) / ((n : ℝ) * P.real A / 2) ^ 2 :=
          div_le_div_of_nonneg_right hN_var (sq_nonneg _)
      _ = 4 / ((n : ℝ) * P.real A) := by field_simp [hnp_ne]; ring
      _ ≤ 4 / ((n : ℝ) * ε) := by
          have hne : (n : ℝ) * ε ≤ (n : ℝ) * P.real A :=
            mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg n)
          exact div_le_div_of_nonneg_left (by norm_num) (by linarith) hne
      _ ≤ 4 / 8 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hnε
      _ = 1 / 2 := by norm_num
  rw [measureReal_compl hS_meas, probReal_univ] at h_compl_le
  linarith

private lemma trace_card_le {Ω : Type*} (F : Set (Set Ω)) {d : ℕ} (hvc : VCDimLe F d)
    {n : ℕ} (z : Fin n ⊕ Fin n → Ω) :
    (Set.toFinite ((fun A => Finset.univ.filter fun u => z u ∈ A) '' F)).toFinset.card ≤
      ∑ i ∈ Finset.Iic d, (2 * n).choose i := by
  let G : Finset (Finset (Fin n ⊕ Fin n)) :=
    (Set.toFinite ((fun A => Finset.univ.filter fun u => z u ∈ A) '' F)).toFinset
  have hG_vc : G.vcDim ≤ d := by
    unfold Finset.vcDim
    refine Finset.sup_le fun T hT => ?_
    rw [Finset.mem_shatterer] at hT
    have hinj : Set.InjOn z (T : Set (Fin n ⊕ Fin n)) := by
      intro u₁ hu₁ u₂ hu₂ heq
      by_contra hne
      obtain ⟨B, hB, hTB⟩ := hT (Finset.singleton_subset_iff.mpr hu₁)
      have hB' : ∃ A ∈ F, Finset.univ.filter (fun u => z u ∈ A) = B := by
        simpa [G] using hB
      obtain ⟨A, _, rfl⟩ := hB'
      have hm₁ : u₁ ∈ T ∩ Finset.univ.filter (fun u => z u ∈ A) := by rw [hTB]; simp
      have hm₂ : u₂ ∉ T ∩ Finset.univ.filter (fun u => z u ∈ A) := by
        rw [hTB]; simp [Ne.symm hne]
      simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and] at hm₁ hm₂
      exact hm₂ ⟨hu₂, heq ▸ hm₁.2⟩
    have hshF : Shatters F (T.image z) := by
      intro V hV
      let U := T.filter fun u => z u ∈ V
      have hU : U ⊆ T := Finset.filter_subset _ _
      obtain ⟨B, hB, hTU⟩ := hT hU
      have hB' : ∃ A ∈ F, Finset.univ.filter (fun u => z u ∈ A) = B := by
        simpa [G] using hB
      obtain ⟨A, hA, rfl⟩ := hB'
      refine ⟨A, hA, fun x hx => ?_⟩
      rw [Finset.mem_image] at hx
      obtain ⟨u, huT, rfl⟩ := hx
      have hiff : u ∈ T ∩ Finset.univ.filter (fun v => z v ∈ A) ↔ u ∈ U := by rw [hTU]
      simpa [U, huT] using hiff
    rw [← Finset.card_image_of_injOn hinj]
    exact hvc (T.image z) hshF
  calc
    G.card ≤ G.shatterer.card := Finset.card_le_card_shatterer G
    _ ≤ ∑ i ∈ Finset.Iic G.vcDim, (Fintype.card (Fin n ⊕ Fin n)).choose i :=
      Finset.card_shatterer_le_sum_vcDim
    _ = ∑ i ∈ Finset.Iic G.vcDim, (2 * n).choose i := by
      simp [Fintype.card_sum, Fintype.card_fin, two_mul]
    _ ≤ ∑ i ∈ Finset.Iic d, (2 * n).choose i :=
      Finset.sum_le_sum_of_subset (Finset.Iic_subset_Iic.mpr hG_vc)

private lemma swap_count_le {n : ℕ} (J : Finset (Fin n ⊕ Fin n)) (ε : ℝ) :
    ((Finset.univ.filter fun σ : Fin n → Bool =>
      (∀ i : Fin n, (if σ i then Sum.inr i else Sum.inl i) ∉ J) ∧
      (n : ℝ) * ε / 2 ≤ ((Finset.univ.filter fun j : Fin n =>
        (if σ j then Sum.inl j else Sum.inr j) ∈ J).card : ℝ)).card : ℝ) ≤
      (2 : ℝ) ^ (n : ℝ) * (2 : ℝ) ^ (-(n : ℝ) * ε / 2) := by
  let Pσ : (Fin n → Bool) → Prop := fun σ =>
    (∀ i : Fin n, (if σ i then Sum.inr i else Sum.inl i) ∉ J) ∧
    (n : ℝ) * ε / 2 ≤ ((Finset.univ.filter fun j : Fin n =>
      (if σ j then Sum.inl j else Sum.inr j) ∈ J).card : ℝ)
  let Fσ := Finset.univ.filter Pσ
  change (Fσ.card : ℝ) ≤ _
  by_cases hboth : ∃ i : Fin n, Sum.inl i ∈ J ∧ Sum.inr i ∈ J
  · obtain ⟨i, hi1, hi2⟩ := hboth
    have hemp : Fσ = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro σ hσ
      rw [Finset.mem_filter] at hσ
      have h1 := hσ.2.1 i
      cases hσi : σ i <;> simp [hσi, hi1, hi2] at h1
    rw [hemp, Finset.card_empty, Nat.cast_zero]
    positivity
  · push Not at hboth
    let S : Finset (Fin n) := Finset.univ.filter fun i => Sum.inl i ∈ J ∨ Sum.inr i ∈ J
    by_cases hS : (S.card : ℝ) < (n : ℝ) * ε / 2
    · have hemp : Fσ = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro σ hσ
        rw [Finset.mem_filter] at hσ
        have hsub : (Finset.univ.filter fun j : Fin n =>
            (if σ j then Sum.inl j else Sum.inr j) ∈ J) ⊆ S := by
          intro j hj
          rw [Finset.mem_filter] at hj ⊢
          refine ⟨Finset.mem_univ j, ?_⟩
          cases hσj : σ j <;> simp [hσj] at hj <;> tauto
        have hcard : ((Finset.univ.filter fun j : Fin n =>
            (if σ j then Sum.inl j else Sum.inr j) ∈ J).card : ℝ) ≤ (S.card : ℝ) :=
          Nat.cast_le.mpr (Finset.card_le_card hsub)
        linarith [hσ.2.2]
      rw [hemp, Finset.card_empty, Nat.cast_zero]
      positivity
    · push Not at hS
      have hdet : ∀ σ ∈ Fσ, ∀ i ∈ S, σ i = decide (Sum.inl i ∈ J) := by
        intro σ hσ i hi
        rw [Finset.mem_filter] at hσ hi
        have hnot := hσ.2.1 i
        rcases hi.2 with hl | hr
        · have hr' : Sum.inr i ∉ J := hboth i hl
          cases hσi : σ i
          · simp [hσi, hl] at hnot
          · simp [hl]
        · have hl' : Sum.inl i ∉ J := fun h => hboth i h hr
          cases hσi : σ i
          · simp [hl']
          · simp [hσi, hr] at hnot
      let restr : (Fin n → Bool) → ({i : Fin n // i ∉ S} → Bool) := fun σ i => σ i.1
      have hinj : Set.InjOn restr (Fσ : Set (Fin n → Bool)) := by
        intro σ₁ hσ₁ σ₂ hσ₂ heq
        ext i
        by_cases hi : i ∈ S
        · rw [hdet σ₁ hσ₁ i hi, hdet σ₂ hσ₂ i hi]
        · exact congr_fun heq ⟨i, hi⟩
      have hcard_le : Fσ.card ≤ Fintype.card ({i : Fin n // i ∉ S} → Bool) :=
        (Finset.card_le_card_of_injOn restr (fun _ _ => by simp) hinj).trans_eq
          (Finset.card_univ)
      have hcard_rhs : Fintype.card ({i : Fin n // i ∉ S} → Bool) = 2 ^ (n - S.card) := by
        rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_subtype_compl, Fintype.card_fin,
          Fintype.card_coe]
      have hSn : S.card ≤ n := (Finset.card_le_univ S).trans (by simp)
      have hle_real : (Fσ.card : ℝ) ≤ (2 : ℝ) ^ (n - S.card) := by
        exact_mod_cast (hcard_le.trans_eq hcard_rhs)
      refine hle_real.trans ?_
      rw [← Real.rpow_natCast (2 : ℝ) (n - S.card), Nat.cast_sub hSn,
        show ((n : ℝ) - (S.card : ℝ)) = (n : ℝ) + (-(S.card : ℝ)) by ring,
        Real.rpow_add (by norm_num)]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)

private noncomputable def swapPerm {n : ℕ} (σ : Fin n → Bool) : Equiv.Perm (Fin n ⊕ Fin n) where
  toFun u := match u with
    | Sum.inl i => if σ i then Sum.inr i else Sum.inl i
    | Sum.inr i => if σ i then Sum.inl i else Sum.inr i
  invFun u := match u with
    | Sum.inl i => if σ i then Sum.inr i else Sum.inl i
    | Sum.inr i => if σ i then Sum.inl i else Sum.inr i
  left_inv u := by cases u with | inl i => cases h : σ i <;> simp [h] | inr i => cases h : σ i <;> simp [h]
  right_inv u := by cases u with | inl i => cases h : σ i <;> simp [h] | inr i => cases h : σ i <;> simp [h]

private lemma symmetrize_bound {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (F : Set (Set Ω)) (d : ℕ) (ε : ℝ) (hvc : VCDimLe F d)
    {n : ℕ} (E₁ : Set ((Fin n → Ω) × (Fin n → Ω))) (hE₁ : MeasurableSet E₁)
    (hE₁_def : ∀ p, p ∈ E₁ ↔ ∃ A ∈ F, (∀ i : Fin n, p.1 i ∉ A) ∧
      (n : ℝ) * ε / 2 ≤ ((Finset.univ.filter fun j : Fin n => p.2 j ∈ A).card : ℝ)) :
    ((Measure.pi (fun _ : Fin n => P)).prod (Measure.pi (fun _ : Fin n => P))).real E₁ ≤
      (∑ i ∈ Finset.Iic d, ((2 * n).choose i : ℝ)) * (2 : ℝ) ^ (-(n : ℝ) * ε / 2) := by
  let μ := Measure.pi (fun _ : Fin n => P)
  let μ₂ := Measure.pi (fun _ : Fin n ⊕ Fin n => P)
  let eSum := MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin n ⊕ Fin n => Ω)
  have hmp_sum : MeasurePreserving eSum μ₂ (μ.prod μ) :=
    measurePreserving_sumPiEquivProdPi (fun _ : Fin n ⊕ Fin n => P)
  let E₂ : Set (Fin n ⊕ Fin n → Ω) := eSum ⁻¹' E₁
  have hE₂ : MeasurableSet E₂ := hE₁.preimage eSum.measurable
  have hE₁_eq : (μ.prod μ).real E₁ = μ₂.real E₂ := by
    change (μ.prod μ).real E₁ = μ₂.real (eSum ⁻¹' E₁)
    rw [Measure.real_def, Measure.real_def, hmp_sum.measure_preimage hE₁.nullMeasurableSet]
  rw [hE₁_eq]
  have hswap_meas : ∀ σ : Fin n → Bool,
      μ₂.real ((MeasurableEquiv.piCongrLeft (fun _ : Fin n ⊕ Fin n => Ω) (swapPerm σ)) ⁻¹' E₂) =
        μ₂.real E₂ := fun σ => by
    have hmap := Measure.pi_map_piCongrLeft (swapPerm σ) (fun _ : Fin n ⊕ Fin n => P)
    change (μ₂ ((MeasurableEquiv.piCongrLeft (fun _ : Fin n ⊕ Fin n => Ω) (swapPerm σ)) ⁻¹' E₂)).toReal =
      (μ₂ E₂).toReal
    rw [← Measure.map_apply
      (MeasurableEquiv.piCongrLeft (fun _ : Fin n ⊕ Fin n => Ω) (swapPerm σ)).measurable hE₂, hmap]
  let ind : (Fin n → Bool) → (Fin n ⊕ Fin n → Ω) → ℝ := fun σ z =>
    ((MeasurableEquiv.piCongrLeft (fun _ : Fin n ⊕ Fin n => Ω) (swapPerm σ)) ⁻¹' E₂).indicator
      1 z
  have hind_meas : ∀ σ, Measurable (ind σ) := fun σ =>
    measurable_const.indicator
      (hE₂.preimage
        (MeasurableEquiv.piCongrLeft (fun _ : Fin n ⊕ Fin n => Ω) (swapPerm σ)).measurable)
  have hind_int : ∀ σ, Integrable (ind σ) μ₂ := fun σ =>
    Integrable.of_bound (hind_meas σ).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun z => by
        dsimp [ind, Set.indicator]; split_ifs <;> norm_num)
  have hind_eval : ∀ σ, ∫ z, ind σ z ∂μ₂ = μ₂.real E₂ := fun σ => by
    rw [← hswap_meas σ]
    dsimp [ind]
    exact integral_indicator_one
      (hE₂.preimage
        (MeasurableEquiv.piCongrLeft (fun _ : Fin n ⊕ Fin n => Ω) (swapPerm σ)).measurable)
  have hsum_eq : (2 : ℝ) ^ (n : ℝ) * μ₂.real E₂ =
      ∫ z, (∑ σ : Fin n → Bool, ind σ z) ∂μ₂ := by
    rw [integral_finsetSum _ fun σ _ => hind_int σ]
    simp_rw [hind_eval]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, Real.rpow_natCast]
  have hpointwise : ∀ z : Fin n ⊕ Fin n → Ω,
      ∑ σ : Fin n → Bool, ind σ z ≤
        (2 : ℝ) ^ (n : ℝ) * ((∑ i ∈ Finset.Iic d, ((2 * n).choose i : ℝ)) *
          (2 : ℝ) ^ (-(n : ℝ) * ε / 2)) := fun z => by
    let G : Finset (Finset (Fin n ⊕ Fin n)) :=
      (Set.toFinite ((fun A => Finset.univ.filter fun u => z u ∈ A) '' F)).toFinset
    have hG_card : (G.card : ℝ) ≤ ∑ i ∈ Finset.Iic d, ((2 * n).choose i : ℝ) := by
      exact_mod_cast trace_card_le F hvc z
    let badσ : Finset (Fin n → Bool) := Finset.univ.filter fun σ =>
      z ∈ (MeasurableEquiv.piCongrLeft (fun _ : Fin n ⊕ Fin n => Ω) (swapPerm σ)) ⁻¹' E₂
    have hsum_bad : ∑ σ : Fin n → Bool, ind σ z = (badσ.card : ℝ) := by
      simp only [ind, Set.indicator_apply, badσ, Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun σ _ => ?_
      split_ifs <;> simp
    rw [hsum_bad]
    have hbad_sub : badσ ⊆ G.biUnion fun J => Finset.univ.filter fun σ : Fin n → Bool =>
        (∀ i : Fin n, (if σ i then Sum.inr i else Sum.inl i) ∉ J) ∧
        (n : ℝ) * ε / 2 ≤ ((Finset.univ.filter fun j : Fin n =>
          (if σ j then Sum.inl j else Sum.inr j) ∈ J).card : ℝ) := by
      intro σ hσ
      rw [Finset.mem_filter] at hσ
      have hzE₁ : eSum (MeasurableEquiv.piCongrLeft (fun _ : Fin n ⊕ Fin n => Ω) (swapPerm σ) z) ∈ E₁ :=
        hσ.2
      rw [hE₁_def] at hzE₁
      obtain ⟨A, hA, hmiss, hhit⟩ := hzE₁
      let J := Finset.univ.filter fun u : Fin n ⊕ Fin n => z u ∈ A
      have hJ : J ∈ G := by simp [G, J]; exact ⟨A, hA, rfl⟩
      refine Finset.mem_biUnion.mpr ⟨J, hJ, Finset.mem_filter.mpr ⟨Finset.mem_univ σ, ?_, ?_⟩⟩
      · intro i hi
        rw [Finset.mem_filter] at hi
        apply hmiss i
        have hval : (eSum (MeasurableEquiv.piCongrLeft (fun _ : Fin n ⊕ Fin n => Ω) (swapPerm σ) z)).1 i =
            z (if σ i then Sum.inr i else Sum.inl i) := by
          change (MeasurableEquiv.piCongrLeft (fun _ : Fin n ⊕ Fin n => Ω) (swapPerm σ) z) (Sum.inl i) = _
          rw [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_eq_cast]
          cases hσi : σ i <;> simp [swapPerm, hσi]
        rw [hval]
        exact hi.2
      · refine hhit.trans_eq (congrArg Nat.cast (congrArg Finset.card ?_))
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, J]
        have hval : (eSum (MeasurableEquiv.piCongrLeft (fun _ : Fin n ⊕ Fin n => Ω) (swapPerm σ) z)).2 j =
            z (if σ j then Sum.inl j else Sum.inr j) := by
          change (MeasurableEquiv.piCongrLeft (fun _ : Fin n ⊕ Fin n => Ω) (swapPerm σ) z) (Sum.inr j) = _
          rw [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_eq_cast]
          cases hσj : σ j <;> simp [swapPerm, hσj]
        rw [hval]
    have hcard_biUnion : (badσ.card : ℝ) ≤
        ∑ J ∈ G, ((Finset.univ.filter fun σ : Fin n → Bool =>
          (∀ i : Fin n, (if σ i then Sum.inr i else Sum.inl i) ∉ J) ∧
          (n : ℝ) * ε / 2 ≤ ((Finset.univ.filter fun j : Fin n =>
            (if σ j then Sum.inl j else Sum.inr j) ∈ J).card : ℝ)).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hbad_sub).trans Finset.card_biUnion_le
    refine hcard_biUnion.trans ?_
    calc
      ∑ J ∈ G, ((Finset.univ.filter fun σ : Fin n → Bool =>
          (∀ i : Fin n, (if σ i then Sum.inr i else Sum.inl i) ∉ J) ∧
          (n : ℝ) * ε / 2 ≤ ((Finset.univ.filter fun j : Fin n =>
            (if σ j then Sum.inl j else Sum.inr j) ∈ J).card : ℝ)).card : ℝ)
        ≤ ∑ _J ∈ G, (2 : ℝ) ^ (n : ℝ) * (2 : ℝ) ^ (-(n : ℝ) * ε / 2) :=
          Finset.sum_le_sum fun J _ => swap_count_le J ε
      _ = (G.card : ℝ) * ((2 : ℝ) ^ (n : ℝ) * (2 : ℝ) ^ (-(n : ℝ) * ε / 2)) := by simp
      _ ≤ (∑ i ∈ Finset.Iic d, ((2 * n).choose i : ℝ)) *
            ((2 : ℝ) ^ (n : ℝ) * (2 : ℝ) ^ (-(n : ℝ) * ε / 2)) :=
          mul_le_mul_of_nonneg_right hG_card (by positivity)
      _ = (2 : ℝ) ^ (n : ℝ) * ((∑ i ∈ Finset.Iic d, ((2 * n).choose i : ℝ)) *
            (2 : ℝ) ^ (-(n : ℝ) * ε / 2)) := by ring
  have hint_le : ∫ z, (∑ σ : Fin n → Bool, ind σ z) ∂μ₂ ≤
      (2 : ℝ) ^ (n : ℝ) * ((∑ i ∈ Finset.Iic d, ((2 * n).choose i : ℝ)) *
        (2 : ℝ) ^ (-(n : ℝ) * ε / 2)) := by
    have hconst : Integrable (fun _ : Fin n ⊕ Fin n → Ω =>
        (2 : ℝ) ^ (n : ℝ) * ((∑ i ∈ Finset.Iic d, ((2 * n).choose i : ℝ)) *
          (2 : ℝ) ^ (-(n : ℝ) * ε / 2))) μ₂ := integrable_const _
    have hsum_int : Integrable (fun z => ∑ σ : Fin n → Bool, ind σ z) μ₂ :=
      integrable_finsetSum Finset.univ fun σ _ => hind_int σ
    calc
      ∫ z, (∑ σ : Fin n → Bool, ind σ z) ∂μ₂
        ≤ ∫ _z, (2 : ℝ) ^ (n : ℝ) * ((∑ i ∈ Finset.Iic d, ((2 * n).choose i : ℝ)) *
            (2 : ℝ) ^ (-(n : ℝ) * ε / 2)) ∂μ₂ :=
          integral_mono hsum_int hconst hpointwise
      _ = (2 : ℝ) ^ (n : ℝ) * ((∑ i ∈ Finset.Iic d, ((2 * n).choose i : ℝ)) *
            (2 : ℝ) ^ (-(n : ℝ) * ε / 2)) := by simp
  have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ (n : ℝ) := by positivity
  rw [← hsum_eq] at hint_le
  exact le_of_mul_le_mul_left hint_le h2n_pos

private lemma vc_miss_bound {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (F : Set (Set Ω)) (d : ℕ) (ε : ℝ) (hε : 0 < ε)
    (hFc : F.Countable) (hvc : VCDimLe F d)
    (hF : ∀ A ∈ F, MeasurableSet A ∧ ε ≤ P.real A) (n : ℕ) :
    1 - 2 * (∑ i ∈ Finset.Iic d, ((2 * n).choose i : ℝ)) * (2 : ℝ) ^ (-(n : ℝ) * ε / 2) ≤
      (Measure.pi (fun _ : Fin n => P)).real {x | ∀ A ∈ F, ∃ i : Fin n, x i ∈ A} := by
  let μ := Measure.pi (fun _ : Fin n => P)
  by_cases hne : F.Nonempty
  · obtain ⟨A₀, hA₀⟩ := hne
    have hε1 : ε ≤ 1 := (hF A₀ hA₀).2.trans measureReal_le_one
    let E : Set (Fin n → Ω) := {x | ∃ A ∈ F, ∀ i : Fin n, x i ∉ A}
    have hE_meas : MeasurableSet E := by
      have hE_eq : E = ⋃ A ∈ F, Set.univ.pi (fun _ : Fin n => Aᶜ) := by
        ext x; simp [E, Set.mem_pi]
      rw [hE_eq]
      exact MeasurableSet.biUnion hFc fun A hA =>
        MeasurableSet.univ_pi fun _ => (hF A hA).1.compl
    have hcompl : {x : Fin n → Ω | ∀ A ∈ F, ∃ i : Fin n, x i ∈ A} = Eᶜ := by
      ext x; simp [E]
    rw [hcompl, measureReal_compl hE_meas, probReal_univ]
    suffices hbound : μ.real E ≤
        2 * (∑ i ∈ Finset.Iic d, ((2 * n).choose i : ℝ)) * (2 : ℝ) ^ (-(n : ℝ) * ε / 2) by
      linarith
    by_cases hd0 : d = 0
    · subst hd0
      have hF_uniq : ∀ A ∈ F, A = A₀ := fun A hA => vcDim_zero_unique F hvc hA hA₀
      have hE_eq : E = Set.univ.pi (fun _ : Fin n => A₀ᶜ) := by
        ext x
        simp only [E, Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_compl_iff]
        exact ⟨fun ⟨A, hA, h⟩ => hF_uniq A hA ▸ h, fun h => ⟨A₀, hA₀, h⟩⟩
      have hE_real : μ.real E = (1 - P.real A₀) ^ n := by
        rw [hE_eq, Measure.real_def, Measure.pi_pi]
        simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          ENNReal.toReal_pow, ← Measure.real_def]
        rw [measureReal_compl (hF A₀ hA₀).1, probReal_univ]
      have h1 : (1 - P.real A₀) ^ n ≤ (1 - ε) ^ n :=
        pow_le_pow_left₀ (sub_nonneg.mpr measureReal_le_one) (sub_le_sub_left (hF A₀ hA₀).2 1) n
      have h2 : (1 - ε) ^ n ≤ Real.exp (-ε) ^ n :=
        pow_le_pow_left₀ (sub_nonneg.mpr hε1) (Real.one_sub_le_exp_neg ε) n
      have h3 : Real.exp (-ε) ^ n = Real.exp (-((n : ℝ) * ε)) := by
        rw [← Real.exp_nat_mul]; ring_nf
      have h4 : Real.exp (-((n : ℝ) * ε)) ≤ (2 : ℝ) ^ (-((n : ℝ) * ε) / 2) :=
        exp_neg_le_two_rpow (mul_nonneg (Nat.cast_nonneg n) hε.le)
      have hIic0 : Finset.Iic (0 : ℕ) = {0} := by ext i; simp
      have hsum0 : ∑ i ∈ Finset.Iic 0, ((2 * n).choose i : ℝ) = 1 := by
        rw [hIic0, Finset.sum_singleton]; simp
      rw [hE_real, hsum0]
      calc
        (1 - P.real A₀) ^ n ≤ (2 : ℝ) ^ (-((n : ℝ) * ε) / 2) := h1.trans (h2.trans (h3 ▸ h4))
        _ ≤ 2 * 1 * (2 : ℝ) ^ (-(n : ℝ) * ε / 2) := by
          have : -(n : ℝ) * ε / 2 = -((n : ℝ) * ε) / 2 := by ring
          rw [this]
          have hpos : 0 ≤ (2 : ℝ) ^ (-((n : ℝ) * ε) / 2) := by positivity
          linarith
    · have hd1 : 1 ≤ d := Nat.pos_of_ne_zero hd0
      by_cases hneps : (n : ℝ) * ε ≤ 8
      · have hE_le1 : μ.real E ≤ 1 := measureReal_le_one
        have hsum_ge : 1 + 2 * ((n : ℝ) * ε) ≤ ∑ i ∈ Finset.Iic d, ((2 * n).choose i : ℝ) := by
          have hsub : ({0, 1} : Finset ℕ) ⊆ Finset.Iic d := by
            intro i hi
            simp only [Finset.mem_insert, Finset.mem_singleton] at hi
            rw [Finset.mem_Iic]
            rcases hi with rfl | rfl <;> omega
          have h01 : (0 : ℕ) ≠ 1 := by omega
          have hsum01 : (∑ i ∈ ({0, 1} : Finset ℕ), ((2 * n).choose i : ℝ)) = 1 + 2 * (n : ℝ) := by
            rw [Finset.sum_pair h01]
            simp [Nat.choose_one_right]
          have hle1 : 1 + 2 * ((n : ℝ) * ε) ≤ 1 + 2 * (n : ℝ) := by
            nlinarith [mul_le_mul_of_nonneg_left hε1 (Nat.cast_nonneg n)]
          calc
            1 + 2 * ((n : ℝ) * ε) ≤ 1 + 2 * (n : ℝ) := hle1
            _ = ∑ i ∈ ({0, 1} : Finset ℕ), ((2 * n).choose i : ℝ) := hsum01.symm
            _ ≤ ∑ i ∈ Finset.Iic d, ((2 * n).choose i : ℝ) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
        have hsmall := small_neps_bound (mul_nonneg (Nat.cast_nonneg n) hε.le) hneps
        have hmul : 2 * (1 + 2 * ((n : ℝ) * ε)) * (2 : ℝ) ^ (-((n : ℝ) * ε) / 2) ≤
            2 * (∑ i ∈ Finset.Iic d, ((2 * n).choose i : ℝ)) * (2 : ℝ) ^ (-(n : ℝ) * ε / 2) := by
          have hpow_eq : -((n : ℝ) * ε) / 2 = -(n : ℝ) * ε / 2 := by ring
          rw [hpow_eq]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hsum_ge (by norm_num)) (by positivity)
        exact hE_le1.trans (hsmall.trans hmul)
      · push Not at hneps
        let E₁ : Set ((Fin n → Ω) × (Fin n → Ω)) :=
          {p | ∃ A ∈ F, (∀ i : Fin n, p.1 i ∉ A) ∧
            (n : ℝ) * ε / 2 ≤ ((Finset.univ.filter fun j : Fin n => p.2 j ∈ A).card : ℝ)}
        have hE₁_meas : MeasurableSet E₁ := by
          have hE₁_eq : E₁ = ⋃ A ∈ F, (Set.univ.pi (fun _ : Fin n => Aᶜ)) ×ˢ
              {x' : Fin n → Ω | (n : ℝ) * ε / 2 ≤
                ∑ j : Fin n, A.indicator (fun _ => (1 : ℝ)) (x' j)} := by
            ext ⟨x, x'⟩
            simp only [E₁, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_prod, Set.mem_pi,
              Set.mem_univ, true_implies, Set.mem_compl_iff]
            constructor
            · rintro ⟨A, hA, h1, h2⟩
              refine ⟨A, hA, h1, ?_⟩
              have hsum_eq : ∑ j : Fin n, A.indicator (fun _ => (1 : ℝ)) (x' j) =
                  ((Finset.univ.filter fun j : Fin n => x' j ∈ A).card : ℝ) := by
                simp only [Set.indicator_apply, Finset.card_filter, Nat.cast_sum]
                refine Finset.sum_congr rfl fun j _ => ?_
                split_ifs <;> simp
              rwa [hsum_eq]
            · rintro ⟨A, hA, h1, h2⟩
              refine ⟨A, hA, h1, ?_⟩
              have hsum_eq : ∑ j : Fin n, A.indicator (fun _ => (1 : ℝ)) (x' j) =
                  ((Finset.univ.filter fun j : Fin n => x' j ∈ A).card : ℝ) := by
                simp only [Set.indicator_apply, Finset.card_filter, Nat.cast_sum]
                refine Finset.sum_congr rfl fun j _ => ?_
                split_ifs <;> simp
              rwa [← hsum_eq]
          rw [hE₁_eq]
          refine MeasurableSet.biUnion hFc fun A hA => MeasurableSet.prod
            (MeasurableSet.univ_pi fun _ => (hF A hA).1.compl) ?_
          refine measurableSet_le measurable_const ?_
          exact Finset.measurable_fun_sum Finset.univ fun j _ =>
            (measurable_const.indicator (hF A hA).1).comp (measurable_pi_apply j)
        have hFubini : (1 / 2 : ℝ) * μ.real E ≤ (μ.prod μ).real E₁ := by
          have hENN : (1 / 2 : ℝ≥0∞) * μ E ≤ (μ.prod μ) E₁ := by
            rw [Measure.prod_apply hE₁_meas]
            have hset : (1 / 2 : ℝ≥0∞) * μ E = ∫⁻ _x in E, (1 / 2 : ℝ≥0∞) ∂μ := by
              rw [setLIntegral_const]
            rw [hset]
            refine (setLIntegral_mono' hE_meas fun x hx => ?_).trans
              (setLIntegral_le_lintegral E _)
            obtain ⟨A, hA, hmiss⟩ := hx
            let hitSet : Set (Fin n → Ω) :=
              {x' | (n : ℝ) * ε / 2 ≤ ((Finset.univ.filter fun j => x' j ∈ A).card : ℝ)}
            have hhit_sub : hitSet ⊆ Prod.mk x ⁻¹' E₁ := by
              intro x' hx'
              exact ⟨A, hA, hmiss, hx'⟩
            have hhit_real : (1 / 2 : ℝ) ≤ μ.real hitSet :=
              chebyshev_hits P (hF A hA).1 hε (hF A hA).2 hneps.le
            have hhit_ENN : (1 / 2 : ℝ≥0∞) ≤ μ hitSet := by
              rw [Measure.real_def, ← ENNReal.ofReal_le_iff_le_toReal (measure_ne_top μ hitSet)]
                at hhit_real
              simpa [ENNReal.ofReal_inv_of_pos] using hhit_real
            exact hhit_ENN.trans (measure_mono hhit_sub)
          have hENN_real := ENNReal.toReal_mono (measure_ne_top (μ.prod μ) E₁) hENN
          rw [ENNReal.toReal_mul] at hENN_real
          simpa [Measure.real_def, show ((1 / 2 : ℝ≥0∞)).toReal = 1 / 2 by norm_num] using hENN_real
        have hsym := symmetrize_bound P F d ε hvc E₁ hE₁_meas (fun _ => Iff.rfl)
        linarith
  · have hemp : {x : Fin n → Ω | ∀ A ∈ F, ∃ i : Fin n, x i ∈ A} = Set.univ := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      intro A hA
      exact absurd ⟨A, hA⟩ hne
    rw [hemp, probReal_univ]
    have hnonneg : 0 ≤ 2 * (∑ i ∈ Finset.Iic d, ((2 * n).choose i : ℝ)) *
        (2 : ℝ) ^ (-(n : ℝ) * ε / 2) := by positivity
    linarith

end OMAProof_mo_281871

theorem OMA.solution : type_of% @OMA.S_mo_281871.main := by
  refine ⟨?_, ?_⟩
  · intro Ω _ P _ F ε hε hF n
    exact OMAProof_mo_281871.finite_miss_bound P F ε hε hF n
  · intro Ω _ P _ F d ε hε hFc hvc hF n
    exact OMAProof_mo_281871.vc_miss_bound P F d ε hε hFc hvc hF n
