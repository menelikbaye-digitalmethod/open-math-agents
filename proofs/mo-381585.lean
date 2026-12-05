import OMAStatements.S_mo_381585

open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology ENNReal BigOperators

namespace CltAux

open OMA.S_mo_381585

noncomputable def heavy : Measure ℕ :=
  Measure.sum (fun n : ℕ => (2 : ℝ≥0∞) ^ (-1 - (n : ℤ)) • Measure.dirac n)

instance : IsProbabilityMeasure heavy := by
  constructor
  simp only [heavy, Measure.sum_apply _ MeasurableSet.univ, Measure.smul_apply, smul_eq_mul,
    Measure.dirac_apply_of_mem (mem_univ _), mul_one]
  exact ENNReal.tsum_two_zpow_neg_add_one

lemma heavy_singleton (n : ℕ) : heavy {n} = 2 ^ (-1 - (n : ℤ)) :=
  Measure.sum_smul_dirac_singleton

noncomputable def normal : Measure ℝ := gaussianReal 0 1

instance : IsProbabilityMeasure normal := inferInstanceAs (IsProbabilityMeasure (gaussianReal 0 1))

noncomputable def coord : Measure (ℕ × ℝ) := heavy.prod normal

instance : IsProbabilityMeasure coord :=
  inferInstanceAs (IsProbabilityMeasure (heavy.prod normal))

abbrev Sample := ℕ → ℕ × ℝ

noncomputable def P : Measure Sample := Measure.infinitePi fun _ : ℕ => coord

instance : IsProbabilityMeasure P :=
  inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi fun _ : ℕ => coord))

def N (i : ℕ) (ω : Sample) : ℕ := (ω i).1

def G (i : ℕ) (ω : Sample) : ℝ := (ω i).2

noncomputable def Y (n : ℕ) : ℝ := 2 ^ (n + 1)

noncomputable def D (i : ℕ) (ω : Sample) : ℝ := Y (N (i + 1) ω) - Y (N i ω)

noncomputable def X (i : ℕ) (ω : Sample) : ℝ := D i ω + G i ω

lemma measurable_Y : Measurable Y := measurable_of_countable _

lemma measurable_N (i : ℕ) : Measurable (N i) :=
  measurable_fst.comp (measurable_pi_apply i)

lemma measurable_G (i : ℕ) : Measurable (G i) :=
  measurable_snd.comp (measurable_pi_apply i)

lemma measurable_D (i : ℕ) : Measurable (D i) :=
  (measurable_Y.comp (measurable_N (i + 1))).sub (measurable_Y.comp (measurable_N i))

lemma measurable_X (i : ℕ) : Measurable (X i) := (measurable_D i).add (measurable_G i)

lemma iid : iIndepFun (fun i (ω : Sample) => ω i) P :=
  iIndepFun_infinitePi (X := fun _ ω => ω) (fun _ => measurable_id)

lemma pair_law {i j : ℕ} (h : i ≠ j) :
    HasLaw (fun ω : Sample => (ω i, ω j)) (coord.prod coord) P :=
  ⟨((measurable_pi_apply i).prodMk (measurable_pi_apply j)).aemeasurable,
    Measure.infinitePi_map_eval_prod h⟩

lemma ident_pair {i j k l : ℕ} (hij : i ≠ j) (hkl : k ≠ l) :
    IdentDistrib (fun ω : Sample => (ω i, ω j)) (fun ω : Sample => (ω k, ω l)) P P :=
  (pair_law hij).identDistrib (pair_law hkl)

lemma ident_X (i : ℕ) : IdentDistrib (X i) (X 0) P P := by
  have h := ident_pair (i := i + 1) (j := i) (k := 1) (l := 0) (by omega) (by omega)
  exact h.comp (u := fun p : (ℕ × ℝ) × (ℕ × ℝ) => Y p.1.1 - Y p.2.1 + p.2.2)
    (((measurable_Y.comp measurable_fst.fst).sub
      (measurable_Y.comp measurable_snd.fst)).add measurable_snd.snd)

lemma one_dependent : QDependent P 1 X := by
  intro k
  let σ (i : ℕ) := MeasurableSpace.comap (fun ω : Sample => ω i) inferInstance
  let block (S : Set ℕ) := ⨆ i ∈ S, σ i
  have hblocks : Indep (block (Iic (k + 1))) (block (Ioi (k + 1))) P :=
    indep_iSup_of_disjoint (fun i => (measurable_pi_apply i).comap_le) iid (Iic_disjoint_Ioi le_rfl)
  have hle (S A : Set ℕ) (hA : ∀ i ∈ A, i ∈ S ∧ i + 1 ∈ S) :
      generated X A ≤ block S := by
    have evalM {i : ℕ} (hi : i ∈ S) : Measurable[block S] (fun ω : Sample => ω i) :=
      Measurable.of_comap_le (le_iSup_of_le i (le_iSup (fun _ : i ∈ S => σ i) hi))
    apply iSup_le fun i => iSup_le fun hi => ?_
    obtain ⟨hi0, hi1⟩ := hA i hi
    exact (((measurable_Y.comp (evalM hi1).fst).sub
      (measurable_Y.comp (evalM hi0).fst)).add (evalM hi0).snd).comap_le
  refine indep_of_indep_of_le hblocks (hle _ _ ?_) (hle _ _ ?_)
  · intro i hi
    change i ≤ k at hi
    exact ⟨by simp only [mem_Iic]; omega, by simpa only [mem_Iic] using Nat.succ_le_succ hi⟩
  · intro i hi
    change k + 1 < i at hi
    exact ⟨hi, by simp only [mem_Ioi]; omega⟩

lemma law_coord (i : ℕ) : HasLaw (fun ω : Sample => ω i) coord P :=
  ⟨(measurable_pi_apply i).aemeasurable, Measure.infinitePi_map_eval (fun _ : ℕ => coord) i⟩

lemma law_G (i : ℕ) : HasLaw (G i) normal P :=
  HasLaw.comp ⟨measurable_snd.aemeasurable,
    (measurePreserving_snd (μ := heavy) (ν := normal)).map_eq⟩ (law_coord i)

lemma law_N (i : ℕ) : HasLaw (N i) heavy P :=
  HasLaw.comp ⟨measurable_fst.aemeasurable,
    (measurePreserving_fst (μ := heavy) (ν := normal)).map_eq⟩ (law_coord i)

lemma heavy_difference :
    (∫⁻ ω, ENNReal.ofReal ((D 0 ω) ^ 2) ∂P) = ∞ := by
  have hN : iIndepFun N P := iid.comp (fun _ => Prod.fst) (fun _ => measurable_fst)
  have hm (i n : ℕ) : P (N i ⁻¹' {n}) = 2 ^ (-1 - (n : ℤ)) := by
    rw [← Measure.map_apply (measurable_N i) (measurableSet_singleton n),
      (law_N i).map_eq, heavy_singleton]
  have hbig (n : ℕ) : (2 : ℝ≥0∞) ^ n ≤ ∫⁻ ω, ENNReal.ofReal ((D 0 ω) ^ 2) ∂P := by
    let s := N 1 ⁻¹' {n + 2} ∩ N 0 ⁻¹' {0}
    have hs : MeasurableSet s :=
      ((measurable_N 1) (measurableSet_singleton _)).inter
        ((measurable_N 0) (measurableSet_singleton _))
    have hmass : P s =
        (2 : ℝ≥0∞) ^ (-1 - ((n + 2 : ℕ) : ℤ)) * 2 ^ (-1 - ((0 : ℕ) : ℤ)) := by
      change P (N 1 ⁻¹' {n + 2} ∩ N 0 ⁻¹' {0}) = _
      rw [(hN.indepFun (show (1 : ℕ) ≠ 0 by decide)).measure_inter_preimage_eq_mul {n + 2} {0}
        (measurableSet_singleton _) (measurableSet_singleton _), hm, hm]
    calc
      (2 : ℝ≥0∞) ^ n = (2 : ℝ≥0∞) ^ ((n + 2) * 2) * P s := by
        rw [hmass]
        simp only [← zpow_natCast, ← ENNReal.zpow_add (by norm_num : (2 : ℝ≥0∞) ≠ 0)
          (by simp : (2 : ℝ≥0∞) ≠ ∞)]
        congr 1
        push_cast
        omega
      _ = ∫⁻ ω, s.indicator (fun _ => (2 : ℝ≥0∞) ^ ((n + 2) * 2)) ω ∂P :=
        (lintegral_indicator_const hs _).symm
      _ ≤ ∫⁻ ω, ENNReal.ofReal ((D 0 ω) ^ 2) ∂P := by
        apply lintegral_mono
        intro ω
        by_cases hω : ω ∈ s
        · have h1 : N 1 ω = n + 2 := hω.1
          have h0 : N 0 ω = 0 := hω.2
          simp only [indicator_of_mem hω, D, h1, h0, Y, zero_add, pow_one]
          have hp : (2 : ℝ) ≤ 2 ^ (n + 2) := by
            calc
              (2 : ℝ) = 2 ^ (1 : ℕ) := by norm_num
              _ ≤ 2 ^ (n + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
          have hsq : ((2 : ℝ) ^ (n + 2)) ^ 2 ≤ (2 ^ (n + 2 + 1) - 2) ^ 2 := by
            rw [pow_succ (2 : ℝ) (n + 2)]
            nlinarith
          rw [← pow_mul] at hsq
          simpa only [ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 2),
            ENNReal.ofReal_ofNat] using ENNReal.ofReal_le_ofReal hsq
        · simp [indicator_of_notMem hω]
  by_contra hinf
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt
    (∫⁻ ω, ENNReal.ofReal ((D 0 ω) ^ 2) ∂P).toReal (by norm_num : (1 : ℝ) < 2)
  have hle := ENNReal.toReal_mono hinf (hbig n)
  simp only [ENNReal.toReal_pow, ENNReal.toReal_ofNat] at hle
  exact (not_lt_of_ge hle) hn

lemma infinite_second_moment :
    ¬ (∫⁻ ω, ENNReal.ofReal ((X 0 ω) ^ 2) ∂P) < ∞ := by
  intro hfin
  have hX : MemLp (X 0) 2 P := by
    apply (memLp_two_iff_integrable_sq (measurable_X 0).aestronglyMeasurable).2
    exact ⟨((measurable_X 0).pow_const 2).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (.of_forall fun _ => sq_nonneg _)).2 hfin⟩
  have hG : MemLp (G 0) 2 P := by
    have hId : HasLaw (id : ℝ → ℝ) normal normal :=
      ⟨measurable_id.aemeasurable, Measure.map_id⟩
    exact ((law_G 0).identDistrib hId).memLp_iff.mpr
      (memLp_id_gaussianReal' 2 (by simp))
  have hD : MemLp (D 0) 2 P := by
    convert hX.sub hG using 1
    funext ω
    simp [X, Pi.sub_apply]
  have hfinite := (hasFiniteIntegral_iff_ofReal (.of_forall fun _ => sq_nonneg (D 0 _))).1
    hD.integrable_sq.2
  rw [heavy_difference] at hfinite
  exact (lt_irrefl _) hfinite

noncomputable def noiseSum (n : ℕ) (ω : Sample) : ℝ :=
  (Real.sqrt (n : ℝ))⁻¹ * ∑ i ∈ Finset.range n, G i ω

noncomputable def boundary (n : ℕ) (ω : Sample) : ℝ :=
  (Real.sqrt (n : ℝ))⁻¹ * (Y (N n ω) - Y (N 0 ω))

lemma boundary_tendsto : TendstoInMeasure P boundary atTop (fun _ => 0) := by
  let fixed (n : ℕ) (ω : Sample) : ℝ := (Real.sqrt (n : ℝ))⁻¹ * D 0 ω
  have hlim : Tendsto (fun n : ℕ => (Real.sqrt (n : ℝ))⁻¹) atTop (𝓝 0) :=
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).inv_tendsto_atTop
  have hfixed : TendstoInMeasure P fixed atTop (fun _ => 0) := by
    apply tendstoInMeasure_of_tendsto_ae
    · exact fun n => ((measurable_D 0).const_mul _).aestronglyMeasurable
    · exact .of_forall fun ω => by simpa [fixed] using hlim.mul_const (D 0 ω)
  rw [tendstoInMeasure_iff_norm] at hfixed ⊢
  intro ε hε
  refine (hfixed ε hε).congr fun n => ?_
  by_cases hn : n = 0
  · subst n
    simp [fixed, boundary]
  have h := (ident_pair (i := 1) (j := 0) (k := n) (l := 0) (by omega) hn).comp
    (u := fun p : (ℕ × ℝ) × (ℕ × ℝ) =>
      ‖(Real.sqrt (n : ℝ))⁻¹ * (Y p.1.1 - Y p.2.1)‖)
    ((((measurable_Y.comp measurable_fst.fst).sub
      (measurable_Y.comp measurable_snd.fst)).const_mul _).norm)
  simpa only [fixed, boundary, D, N, Nat.zero_add, sub_zero, Set.preimage, Set.mem_Ici,
    Function.comp_apply] using
    h.measure_mem_eq (s := Ici ε) measurableSet_Ici

lemma gaussian_limit :
    TendstoInDistribution
      (fun (n : ℕ) ω => (Real.sqrt (n : ℝ))⁻¹ * ∑ i ∈ Finset.range n, X i ω)
      atTop (id : ℝ → ℝ) (fun _ => P) normal := by
  have hId : HasLaw (id : ℝ → ℝ) normal normal :=
    ⟨measurable_id.aemeasurable, Measure.map_id⟩
  have hGid := (law_G 0).identDistrib hId
  have hmean : (∫ ω, G 0 ω ∂P) = 0 := hGid.integral_eq.trans integral_id_gaussianReal
  have hsquare : (∫ ω, (G 0 ω) ^ 2 ∂P) = 1 := by
    have hs : (∫ ω, (G 0 ω) ^ 2 ∂P) = ∫ x : ℝ, x ^ 2 ∂normal :=
      (hGid.comp (u := fun x : ℝ => x ^ 2) (by fun_prop)).integral_eq
    rw [hs]
    have hvar := variance_fun_id_gaussianReal (μ := 0) (v := 1)
    have hzero : (∫ x : ℝ, x ∂gaussianReal 0 1) = 0 := integral_id_gaussianReal
    rw [variance_of_integral_eq_zero (X := fun x : ℝ => x)
      measurable_id.aemeasurable hzero] at hvar
    simpa [normal, Function.comp_def] using hvar
  have hCLT : TendstoInDistribution noiseSum atTop (id : ℝ → ℝ) (fun _ => P) normal :=
    tendstoInDistribution_inv_sqrt_mul_sum hId hmean hsquare
      (iid.comp (fun _ => Prod.snd) (fun _ => measurable_snd))
      (fun i => (law_G i).identDistrib (law_G 0))
  let A (n : ℕ) (ω : Sample) := (Real.sqrt (n : ℝ))⁻¹ * ∑ i ∈ Finset.range n, X i ω
  have htel (n : ℕ) (ω : Sample) : (∑ i ∈ Finset.range n, D i ω) =
      Y (N n ω) - Y (N 0 ω) := by
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, ih]; dsimp [D]; ring
  have hdiff : A - noiseSum = boundary := by
    funext n ω
    simp only [Pi.sub_apply, A, noiseSum, X, Finset.sum_add_distrib, mul_add, add_sub_cancel_right,
      htel, boundary]
  change TendstoInDistribution A atTop (id : ℝ → ℝ) (fun _ => P) normal
  refine tendstoInDistribution_of_tendstoInMeasure_sub A id hCLT ?_ ?_
  · rw [hdiff]
    exact boundary_tendsto
  · intro n
    exact .const_mul (Finset.aemeasurable_fun_sum _ fun i _ => (measurable_X i).aemeasurable) _

end CltAux

open CltAux

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_381585.main) := by
  intro h
  exact infinite_second_moment
    (h P normal 1 X id (by decide) one_dependent ident_X gaussian_limit)
