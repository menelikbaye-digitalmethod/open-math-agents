import OMAStatements.S_mo_294813

open scoped ENNReal NNReal Topology ProbabilityTheory
open Filter Finset MeasureTheory ProbabilityTheory Set

open OMA.S_mo_294813

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

private theorem moment_submartingale [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ}
    (hM : ∀ i, Measurable (X i)) (hI : iIndepFun X μ)
    (hLp : ∀ i, MemLp (X i) 2 μ) (hZero : ∀ i, (∫ ω, X i ω ∂μ) = 0)
    (σ2 : ℝ) (hV : ∀ i, variance (X i) μ = σ2) :
    (∃ F : Filtration ℕ (inferInstance : MeasurableSpace Ω),
      Submartingale (fun n ω ↦ (partialSum X n ω)^2) F μ) ∧
      ∀ n : ℕ, (∫ ω, (partialSum X n ω)^2 ∂μ) = ((n:ℝ)+1) * σ2 := by
  let S := partialSum X
  let F := Filtration.natural X (fun i ↦ (hM i).stronglyMeasurable)
  have hSm (n : ℕ) : Measurable[F n] (S n) := by
    apply Finset.measurable_fun_sum
    intro i hi
    have hiN : i ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    exact ((Filtration.stronglyAdapted_natural (u := X) (fun i ↦ (hM i).stronglyMeasurable)) i).measurable.mono
      (F.mono hiN) le_rfl
  have hSp (n : ℕ) : MemLp (S n) 2 μ := by
    change MemLp (fun ω ↦ ∑ i ∈ Finset.range (n+1), X i ω) 2 μ
    rw [show (fun ω ↦ ∑ i ∈ range (n+1), X i ω) = ∑ i ∈ range (n+1), X i from
      funext fun ω ↦ (Finset.sum_apply ω _ _).symm]
    exact memLp_finsetSum' _ fun i _ ↦ hLp i
  have hSi (n : ℕ) : Integrable (S n) μ := (hSp n).integrable one_le_two
  have hMart : Martingale S F μ := by
    apply martingale_nat (fun n ↦ (hSm n).stronglyMeasurable) hSi
    intro n
    have hSstep : S (n+1) = S n + X (n+1) := by
      funext ω
      simp only [S, partialSum, Finset.sum_range_succ, Pi.add_apply]
    rw [hSstep]
    have hcond := condExp_add (hSi n) ((hLp (n+1)).integrable one_le_two) (F n)
    have hind := hI.condExp_natural_ae_eq_of_lt (fun i ↦ (hM i).stronglyMeasurable) n.lt_succ_self
    rw [hZero] at hind
    have hprev := condExp_of_stronglyMeasurable (F.le n) (hSm n).stronglyMeasurable (hSi n)
    filter_upwards [hcond, hind] with ω hω hω'
    rw [hω, Pi.add_apply, hprev]
    rw [show (μ[X (n+1) | F n]) ω = 0 from hω', add_zero]
  constructor
  · refine ⟨F, submartingale_nat (fun n ↦ ((hSm n).pow_const 2).stronglyMeasurable)
      (fun n ↦ (hSp n).integrable_sq) ?_⟩
    intro n
    have hvar := condVar_ae_eq_condExp_sq_sub_sq_condExp (F.le n) (hSp (n+1))
    have hnon : 0 ≤ᵐ[μ] Var[S (n+1); μ | F n] := by
      exact condExp_nonneg (ae_of_all _ fun ω ↦ sq_nonneg _)
    have hmart := hMart.condExp_ae_eq n.le_succ
    filter_upwards [hvar, hnon, hmart] with ω hω hn hm
    change 0 ≤ _ at hn
    simp only [Pi.sub_apply, Pi.pow_apply] at hω
    rw [hm] at hω
    change S n ω ^ 2 ≤ (μ[S (n+1) ^ 2 | F n]) ω
    rw [hω] at hn
    exact sub_nonneg.mp hn
  · intro n
    have hS : S n = ∑ i ∈ range (n+1), X i := by
      funext ω
      simp [S, partialSum, Finset.sum_apply]
    have hsum : (∫ ω, S n ω ∂μ) = 0 := by
      simp [hS, Finset.sum_apply, integral_finsetSum _ (fun i _ ↦ (hLp i).integrable one_le_two), hZero]
    rw [← variance_of_integral_eq_zero (hSp n).aemeasurable hsum]
    change variance (S n) μ = _
    rw [hS, IndepFun.variance_sum (fun i _ ↦ hLp i) (fun i _ j _ hij ↦ hI.indepFun hij)]
    simp [hV, nsmul_eq_mul]

private noncomputable def runningAbs (S : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  (Finset.range (n+1)).sup' Finset.nonempty_range_add_one (fun j ↦ |S j ω|)

private theorem abs_max_tail [IsProbabilityMeasure μ] {S : ℕ → Ω → ℝ} {F : Filtration ℕ (inferInstance : MeasurableSpace Ω)}
    (hSub : Submartingale (fun n ω ↦ (S n ω)^2) F μ)
    (n : ℕ) (a : ℝ) (ha : 0 < a) :
    μ {ω | a < runningAbs S n ω} ≤ ENNReal.ofReal ((∫ ω, (S n ω)^2 ∂μ) / a^2) := by
  let ε : ℝ≥0 := ⟨a^2, sq_nonneg a⟩
  let E : Set Ω := {ω | (ε : ℝ) ≤
    (Finset.range (n+1)).sup' Finset.nonempty_range_add_one (fun j ↦ (S j ω)^2)}
  have hE : {ω | a < runningAbs S n ω} ⊆ E := by
    intro ω hω
    change a < runningAbs S n ω at hω
    unfold runningAbs at hω
    have hh := (Finset.lt_sup'_iff _).1 hω
    obtain ⟨j,hj,hj'⟩ := hh
    change (ε : ℝ) ≤ (Finset.range (n+1)).sup' Finset.nonempty_range_add_one (fun j ↦ (S j ω)^2)
    exact (Finset.le_sup'_iff _).2 ⟨j,hj, by
      change a^2 ≤ S j ω ^ 2
      rw [← sq_abs (S j ω)]
      exact pow_le_pow_left₀ ha.le hj'.le 2⟩
  have h0 := maximal_ineq hSub (fun i ω ↦ sq_nonneg _) (ε := ε) n
  have h1 : (ε : ℝ≥0∞) * μ E ≤ ENNReal.ofReal (∫ ω, (S n ω)^2 ∂μ) :=
    h0.trans (ENNReal.ofReal_le_ofReal (setIntegral_le_integral (hSub.integrable n)
      (ae_of_all _ (fun ω ↦ sq_nonneg _))))
  have hc : ENNReal.ofReal (a^2) = (ε : ℝ≥0∞) := by
    change ENNReal.ofReal (ε : ℝ) = (ε : ℝ≥0∞)
    exact (ENNReal.coe_nnreal_eq ε).symm
  apply (measure_mono hE).trans
  rw [ENNReal.ofReal_div_of_pos (sq_pos_of_pos ha)]
  exact (ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr (sq_pos_of_pos ha)).ne')
    (by simp)).mpr (by rw [hc, mul_comm]; exact h1)

private theorem lintegral_from_tail [IsProbabilityMeasure μ] {Z : Ω → ℝ} (hz : Measurable Z)
    (hz0 : ∀ ω, 0 ≤ Z ω) {A : ℝ} (hA : 0 ≤ A)
    (h : ∀ t > 0, μ {ω | t < Z ω} ≤ ENNReal.ofReal (A/t^2)) :
    ∫⁻ ω, ENNReal.ofReal (Z ω) ∂μ ≤ ENNReal.ofReal (2*Real.sqrt A+1) := by
  let b := Real.sqrt A + 1
  have hb : 0 < b := by dsimp [b]; positivity
  have hsplit : Set.Ioc (0:ℝ) b ∪ Set.Ioi b = Set.Ioi 0 := Ioc_union_Ioi_eq_Ioi hb.le
  rw [lintegral_eq_lintegral_meas_lt μ (ae_of_all _ hz0) hz.aemeasurable, ← hsplit,
    lintegral_union measurableSet_Ioi (by
      refine Set.disjoint_left.2 ?_
      intro t ht ht'
      exact (not_lt_of_ge ht.2) ht')]
  have hfirst : ∫⁻ t in Set.Ioc (0:ℝ) b, μ {ω | t < Z ω} ≤ ENNReal.ofReal b := by
    calc
      _ ≤ ∫⁻ _ in Set.Ioc (0:ℝ) b, (1 : ℝ≥0∞) :=
        lintegral_mono (fun _ ↦ prob_le_one)
      _ = _ := by simp [Real.volume_Ioc]
  have hrpow (t : ℝ) (ht : 0 ≤ t) : A/t^2 = A*t^(-2:ℝ) := by
    rw [show (-2:ℝ) = -((2:ℕ):ℝ) by norm_num, Real.rpow_neg ht, Real.rpow_natCast]
    rfl
  have hI : IntegrableOn (fun t : ℝ ↦ A/t^2) (Set.Ioi b) := by
    have hh := integrableOn_Ioi_rpow_of_lt (a := (-2:ℝ)) (c := b) (by norm_num) hb
    have hAA : IntegrableOn (fun t : ℝ ↦ A*t^(-2:ℝ)) (Set.Ioi b) := hh.const_mul A
    exact IntegrableOn.congr_fun hAA (fun t ht ↦ (hrpow t (hb.trans ht).le).symm) measurableSet_Ioi
  have hcalc : ∫ t in Set.Ioi b, A/t^2 = A/b := by
    calc
      _ = ∫ t in Set.Ioi b, A*t^(-2:ℝ) :=
        setIntegral_congr_fun measurableSet_Ioi (fun t ht ↦ hrpow t (hb.trans ht).le)
      _ = _ := by
        rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num) hb]
        norm_num
        rw [show (-1:ℝ) = -((1:ℕ):ℝ) by norm_num, Real.rpow_neg hb.le, Real.rpow_natCast, pow_one]
        ring
  have hsecond : ∫⁻ t in Set.Ioi b, μ {ω | t < Z ω} ≤ ENNReal.ofReal (A/b) := by
    calc
      _ ≤ ∫⁻ t in Set.Ioi b, ENNReal.ofReal (A/t^2) := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        exact h t (hb.trans ht)
      _ = _ := by rw [← ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ fun t ↦ by positivity), hcalc]
  refine (add_le_add hfirst hsecond).trans ?_
  rw [← ENNReal.ofReal_add hb.le (div_nonneg hA hb.le)]
  apply ENNReal.ofReal_le_ofReal
  have hb' : A/b ≤ Real.sqrt A := (div_le_iff₀ hb).mpr (by
    dsimp [b]; nlinarith [Real.sq_sqrt hA, Real.sqrt_nonneg A])
  dsimp [b] at *
  linarith

private def spanLength (N j : ℕ) : ℕ := 2^j * (N+1)

private theorem span_pos (N j : ℕ) : 0 < spanLength N j := by
  unfold spanLength
  positivity

private theorem dyadic_cover {N n : ℕ} (hN : N ≤ n) :
    ∃ j, spanLength N j ≤ n+1 ∧ n+1 < spanLength N (j+1) := by
  have hex : ∃ j, n+1 < spanLength N (j+1) := by
    refine ⟨n, ?_⟩
    exact (n+1).lt_two_pow_self.trans_le (Nat.le_mul_of_pos_right _ (by omega))
  refine ⟨Nat.find hex, ?_, Nat.find_spec hex⟩
  generalize he : Nat.find hex = j
  cases j with
  | zero => simpa [spanLength] using hN
  | succ j =>
    exact le_of_not_gt (Nat.find_min hex (by omega))

private theorem measurable_partial (X : ℕ → Ω → ℝ) (hM : ∀ i, Measurable (X i)) (n : ℕ) :
    Measurable (partialSum X n) :=
  Finset.measurable_fun_sum _ (fun i _ ↦ hM i)

private theorem measurable_average (X : ℕ → Ω → ℝ) (hM : ∀ i, Measurable (X i)) (n : ℕ) :
    Measurable (sampleAverage X n) := (measurable_partial X hM n).div_const _

private theorem average_shift (X : ℕ → Ω → ℝ) (c : ℝ) (n : ℕ) (ω : Ω) :
    sampleAverage X n ω = sampleAverage (fun i w ↦ X i w - c) n ω + c := by
  unfold sampleAverage partialSum
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  field_simp
  ring

private theorem geometric_bound (N : ℕ) (A : ℝ) (hA : 0 ≤ A) :
    HasSum (fun j ↦ (2*Real.sqrt ((spanLength N (j+1):ℝ)*A)+1)/(spanLength N j : ℝ))
      ((2 * Real.sqrt 2 / (1 - 1 / Real.sqrt 2)) *
        Real.sqrt A / Real.sqrt ((N:ℝ)+1) + 2/((N:ℝ)+1)) := by
  let T : ℝ := (N:ℝ)+1
  let q : ℝ := 1 / Real.sqrt 2
  have hT : 0 < T := by dsimp [T]; positivity
  have hq : ‖q‖ < 1 := by
    have H : 1 < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    rw [Real.norm_eq_abs, abs_of_nonneg (by dsimp [q]; positivity)]
    exact (div_lt_one (by positivity)).mpr H
  have h2 : ‖(1/2:ℝ)‖ < 1 := by norm_num
  have hA' : 0 ≤ Real.sqrt A := Real.sqrt_nonneg _
  let C := 2 * Real.sqrt 2 * Real.sqrt A / Real.sqrt T
  have H := ((hasSum_geometric_of_norm_lt_one hq).mul_left C).add
      ((hasSum_geometric_of_norm_lt_one h2).mul_left (1/T))
  have HE (j : ℕ) :
      C*q^j + (1/T)*(1/2:ℝ)^j = (2*Real.sqrt ((spanLength N (j+1):ℝ)*A)+1)/(spanLength N j : ℝ) := by
    have h1 : (spanLength N j : ℝ) = (2:ℝ)^j * T := by simp [spanLength, T]
    have h2 : (spanLength N (j+1) : ℝ) = 2 * ((2:ℝ)^j * T) := by
      calc
        _ = (2:ℝ)^(j+1)*T := by simp [spanLength, T]
        _ = _ := by rw [pow_succ]; ring
    have hEq : (2:ℝ)^j = (Real.sqrt 2)^j * (Real.sqrt 2)^j := by
      rw [← mul_pow, Real.mul_self_sqrt zero_le_two]
    have hSP : Real.sqrt ((2:ℝ)^j) = (Real.sqrt 2)^j := by
      rw [hEq, ← pow_two, Real.sqrt_sq (by positivity)]
    have hRoot : Real.sqrt ((spanLength N (j+1):ℝ)*A) =
        Real.sqrt 2 * ((Real.sqrt 2)^j * Real.sqrt T) * Real.sqrt A := by
      rw [h2, Real.sqrt_mul (by positivity : 0 ≤ (2:ℝ)*(2^j*T)),
        Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2), Real.sqrt_mul (by positivity : 0 ≤ (2:ℝ)^j), hSP]
    rw [h1,hRoot]
    dsimp [C,q]
    rw [div_pow, div_pow]
    simp only [one_pow]
    rw [hEq]
    have hrpos := Real.sqrt_pos.2 hT
    have hr2 := Real.mul_self_sqrt hT.le
    generalize hR : Real.sqrt T = r at *
    rw [← hr2]
    field_simp [hrpos.ne'] <;> ring
  have HL : C * (1-q)⁻¹ + 1/T * (1-(1/2:ℝ))⁻¹ =
      (2 * Real.sqrt 2 / (1 - 1 / Real.sqrt 2)) *
        Real.sqrt A / Real.sqrt ((N:ℝ)+1) + 2/((N:ℝ)+1) := by
    dsimp [C, q, T]
    rw [show (1-(1/2:ℝ))⁻¹ = 2 by norm_num]
    ring
  rw [← HL]
  exact H.congr_fun (fun j ↦ (HE j).symm)

private theorem tail_envelope [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ}
    (hM : ∀ n, Measurable (X n)) (hI : iIndepFun X μ) (hLp : ∀ i, MemLp (X i) 2 μ)
    (hZero : ∀ i, (∫ ω, X i ω ∂μ) = 0)
    (A : ℝ) (hA : 0 ≤ A) (hVar : ∀ i, variance (X i) μ = A) (N : ℕ) :
    ∃ D : Ω → ℝ, Integrable D μ ∧ (∀ ω, 0 ≤ D ω) ∧
      (∀ᵐ ω ∂μ, ∀ n ≥ N, |sampleAverage X n ω| ≤ D ω) ∧
      (∫ ω, D ω ∂μ) ≤
        (2 * Real.sqrt 2 / (1 - 1 / Real.sqrt 2)) * Real.sqrt A /
          Real.sqrt ((N:ℝ)+1) + 2/((N:ℝ)+1) := by
  obtain ⟨⟨F,hSub⟩, hMoment⟩ := moment_submartingale hM hI hLp hZero A hVar
  let V : ℕ → Ω → ℝ := fun j ω ↦
    runningAbs (partialSum X) (spanLength N (j+1)-1) ω / (spanLength N j : ℝ)
  let E : Ω → ℝ≥0∞ := fun ω ↦ ∑' j, ENNReal.ofReal (V j ω)
  let D : Ω → ℝ := fun ω ↦ (E ω).toReal
  let C := (2 * Real.sqrt 2 / (1 - 1 / Real.sqrt 2)) * Real.sqrt A /
          Real.sqrt ((N:ℝ)+1) + 2/((N:ℝ)+1)
  have hMabs (n : ℕ) : Measurable (runningAbs (partialSum X) n) :=
    measurable_range_sup'' (fun i _ ↦ (measurable_partial X hM i).abs)
  have hAbs0 (n : ℕ) (ω : Ω) : 0 ≤ runningAbs (partialSum X) n ω :=
    (abs_nonneg (partialSum X 0 ω)).trans
      (Finset.le_sup' (fun j ↦ |partialSum X j ω|) (Finset.mem_range.mpr (Nat.zero_lt_succ n)))
  have hTV (j : ℕ) : Measurable (V j) := (hMabs _).div_const _
  have hE : Measurable E := Measurable.tsum (fun j ↦ (hTV j).ennreal_ofReal)
  have hVL (j : ℕ) :
      ∫⁻ ω, ENNReal.ofReal (V j ω) ∂μ ≤
        ENNReal.ofReal ((2*Real.sqrt ((spanLength N (j+1):ℝ)*A)+1)/(spanLength N j : ℝ)) := by
    have hN := span_pos N (j+1)
    have hJ : 0 < (spanLength N j : ℝ) := by exact_mod_cast span_pos N j
    let m := spanLength N (j+1)-1
    have hM' : (m:ℝ)+1 = (spanLength N (j+1):ℝ) := by
      exact_mod_cast (show m+1 = spanLength N (j+1) by dsimp [m]; omega)
    have hh := lintegral_from_tail (hMabs m) (hAbs0 m) (mul_nonneg (Nat.cast_nonneg _) hA)
      (fun t ht ↦ by
        have hn := abs_max_tail hSub m t ht
        rw [hMoment, hM'] at hn
        exact hn)
    dsimp [V]
    simp_rw [div_eq_inv_mul, ENNReal.ofReal_mul (inv_nonneg.mpr hJ.le)]
    rw [lintegral_const_mul _ (hMabs m).ennreal_ofReal]
    gcongr
  have hS := geometric_bound N A hA
  have hX : ∫⁻ ω, E ω ∂μ ≤ ENNReal.ofReal C := by
    unfold E C
    rw [lintegral_tsum (fun j ↦ ((hTV j).ennreal_ofReal).aemeasurable),
      ← hS.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hS.summable]
    exact ENNReal.tsum_le_tsum hVL
  have hF : ∀ᵐ ω ∂μ, E ω < ⊤ := ae_lt_top hE (hX.trans_lt ENNReal.ofReal_lt_top).ne
  refine ⟨D, (integrable_toReal_iff hE.aemeasurable (hF.mono fun _ hw ↦ hw.ne)).2
    (hX.trans_lt ENNReal.ofReal_lt_top).ne, fun _ ↦ ENNReal.toReal_nonneg, ?_, ?_⟩
  · filter_upwards [hF] with ω hw n hn
    obtain ⟨j,h₁,h₂⟩ := dyadic_cover hn
    have hpos : 0 < (spanLength N j : ℝ) := by exact_mod_cast span_pos N j
    have hn' : (spanLength N j : ℝ) ≤ (n:ℝ)+1 := by exact_mod_cast h₁
    have hp : |partialSum X n ω| ≤ runningAbs (partialSum X) (spanLength N (j+1)-1) ω :=
      Finset.le_sup' (fun j ↦ |partialSum X j ω|) (Finset.mem_range.mpr (by omega))
    have hterm : |sampleAverage X n ω| ≤ V j ω := by
      unfold sampleAverage V
      rw [abs_div, abs_of_pos (by positivity : (0:ℝ)<(n:ℝ)+1)]
      exact (div_le_div_of_nonneg_left (abs_nonneg _) hpos hn').trans
        (div_le_div_of_nonneg_right hp hpos.le)
    have hL : ENNReal.ofReal (V j ω) ≤ E ω := ENNReal.le_tsum j
    exact hterm.trans (by
      have hh := ENNReal.toReal_mono hw.ne hL
      rwa [ENNReal.toReal_ofReal (div_nonneg (hAbs0 _ _) hpos.le)] at hh)
  · rw [integral_toReal hE.aemeasurable hF]
    exact ENNReal.toReal_le_of_le_ofReal (by
      have hq : (1:ℝ) < Real.sqrt 2 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
      have hd : 0 ≤ 1 - 1/Real.sqrt 2 := sub_nonneg.mpr
        ((div_le_one (by positivity)).2 hq.le)
      positivity) hX

private theorem finite_max_integrable [IsFiniteMeasure μ] {X : ℕ → Ω → ℝ}
    (hM : ∀ i, Measurable (X i)) (hI : ∀ i, Integrable (X i) μ) (N : ℕ) :
    Integrable (runningMax X N) μ := by
  have hInt (n : ℕ) : Integrable (sampleAverage X n) μ := by
    unfold sampleAverage partialSum
    exact (integrable_finsetSum (range (n+1)) (fun i _ ↦ hI i)).div_const _
  have hmeas : Measurable (runningMax X N) :=
    measurable_range_sup'' (fun n _ ↦ measurable_average X hM n)
  apply (integrable_finsetSum' (Finset.range (N+1)) (fun k _ ↦ (hInt k).abs)).mono'
    hmeas.aestronglyMeasurable
  apply ae_of_all
  intro ω
  obtain ⟨k,hk,hval⟩ := Finset.exists_mem_eq_sup' (s := Finset.range (N+1))
    Finset.nonempty_range_add_one (fun i ↦ sampleAverage X i ω)
  change ‖runningMax X N ω‖ ≤ _
  rw [runningMax, hval, Real.norm_eq_abs]
  rw [Finset.sum_apply]
  exact Finset.single_le_sum (fun j _ ↦ abs_nonneg (sampleAverage X j ω)) hk

theorem OMA.solution : type_of% @OMA.S_mo_294813.main := by
  intro Ω _ μ X hM hI hSame hP
  letI : IsProbabilityMeasure μ := hI.isProbabilityMeasure
  let c := ∫ ω, X 0 ω ∂μ
  let Y : ℕ → Ω → ℝ := fun i ω ↦ X i ω - c
  have hXi (i : ℕ) : MemLp (X i) 2 μ := (hSame i).memLp_iff.2 hP
  have hXint (i : ℕ) : Integrable (X i) μ := (hXi i).integrable one_le_two
  have hMY (i : ℕ) : Measurable (Y i) := (hM i).sub_const c
  have hYI : iIndepFun Y μ := hI.comp (fun i x ↦ x - c) (fun _ ↦ measurable_id.sub_const _)
  have hYp (i : ℕ) : MemLp (Y i) 2 μ := (hXi i).sub (memLp_const c)
  have hYz (i : ℕ) : (∫ ω, Y i ω ∂μ) = 0 := by
    change (∫ ω, X i ω - c ∂μ) = 0
    rw [integral_sub (hXint i) (integrable_const c), (hSame i).integral_eq, integral_const, probReal_univ]
    simp [c]
  have hYv (i : ℕ) : variance (Y i) μ = variance (X 0) μ :=
    (variance_sub_const (hXi i).aestronglyMeasurable c).trans (hSame i).variance_eq
  have hmeas : Measurable (allMax X) := Measurable.iSup fun n ↦ measurable_average X hM n
  have main (N : ℕ) : ∃ D : Ω → ℝ, Integrable D μ ∧
      (∀ᵐ ω ∂μ, runningMax X N ω ≤ allMax X ω ∧
        allMax X ω ≤ runningMax X N ω + 2*D ω) ∧
      (∫ ω, D ω ∂μ) ≤ (2 * Real.sqrt 2 / (1 - 1 / Real.sqrt 2)) *
        Real.sqrt (variance (X 0) μ) / Real.sqrt ((N:ℝ)+1) + 2/((N:ℝ)+1) := by
    obtain ⟨D,hD,hD0,hDst,hDE⟩ := tail_envelope hMY hYI hYp hYz _ (variance_nonneg _ _) hYv N
    refine ⟨D,hD,?_,hDE⟩
    filter_upwards [hDst] with ω hω
    have hN : c ≤ runningMax X N ω + D ω := by
      have hB := hω N le_rfl
      have hA : sampleAverage X N ω ≤ runningMax X N ω :=
        Finset.le_sup' (fun j ↦ sampleAverage X j ω) (Finset.mem_range.mpr (Nat.lt_succ_self N))
      rw [average_shift X c] at hA
      linarith [neg_le_abs (sampleAverage Y N ω)]
    have hUpper (n : ℕ) : sampleAverage X n ω ≤ runningMax X N ω + 2*D ω := by
      by_cases hn : N ≤ n
      · have hb := hω n hn
        rw [average_shift X c]
        linarith [le_abs_self (sampleAverage Y n ω)]
      · have hA : sampleAverage X n ω ≤ runningMax X N ω :=
          Finset.le_sup' (fun j ↦ sampleAverage X j ω) (Finset.mem_range.mpr (by omega))
        linarith [hD0 ω]
    have hAbove : BddAbove (Set.range (fun n ↦ sampleAverage X n ω)) := by
      refine ⟨runningMax X N ω + 2*D ω, ?_⟩
      rintro x ⟨n,rfl⟩
      exact hUpper n
    exact ⟨Finset.sup'_le _ _ (fun n _ ↦ le_ciSup hAbove n), ciSup_le hUpper⟩
  have hTop : Integrable (allMax X) μ := by
    obtain ⟨D,hD,hω,_⟩ := main 0
    have htmp := (finite_max_integrable hM hXint 0).abs.add (hD.const_mul 2)
    apply htmp.mono' hmeas.aestronglyMeasurable
    filter_upwards [hω] with ω hw
    simp only [Real.norm_eq_abs, Pi.add_apply]
    apply abs_le.mpr
    constructor <;> linarith [abs_nonneg (runningMax X 0 ω), neg_abs_le (runningMax X 0 ω),
      le_abs_self (runningMax X 0 ω)]
  refine ⟨hTop, fun N ↦ ?_⟩
  obtain ⟨D,hD,hω,hE⟩ := main N
  have hFin := finite_max_integrable hM hXint N
  have hUp : (∫ ω, allMax X ω ∂μ) ≤ ∫ ω, runningMax X N ω + 2 * D ω ∂μ :=
    integral_mono_ae hTop (hFin.add (hD.const_mul 2)) (hω.mono fun _ h ↦ h.2)
  rw [integral_add hFin (hD.const_mul 2), integral_const_mul] at hUp
  refine ⟨hFin, sub_nonneg.mpr (integral_mono_ae hFin hTop (hω.mono fun _ h ↦ h.1)), ?_⟩
  calc
    _ ≤ 2 * ∫ ω, D ω ∂μ := by linarith
    _ ≤ 2 * ((2 * Real.sqrt 2 / (1 - 1 / Real.sqrt 2)) *
        Real.sqrt (variance (X 0) μ) / Real.sqrt ((N:ℝ)+1) + 2/((N:ℝ)+1)) :=
      mul_le_mul_of_nonneg_left hE (by norm_num)
    _ = _ := by ring
