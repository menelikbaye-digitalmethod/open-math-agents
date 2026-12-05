import OMAStatements.S_mo_409445
import Mathlib

namespace OMA.P_mo_409445

open MeasureTheory Filter Complex
open scoped Topology SchwartzMap ComplexConjugate

section general

variable {X : Type*} [MeasurableSpace X] (μ : Measure X)

/-- Cauchy-Schwarz on a cell of measure at most `1 / N`. -/
lemma cell_bound (N : ℕ) (hN : 0 < N) (A : Set X) (hA : MeasurableSet A)
    (hv : μ A ≤ ENNReal.ofReal (1 / N)) (f : X → ℂ) (hf : Integrable f μ)
    (hf2 : Integrable (fun y => ‖f y‖ ^ 2) μ) :
    ‖∫ y in A, f y ∂μ‖ ^ 2 ≤ 1 / N * ∫ y in A, ‖f y‖ ^ 2 ∂μ := by
  set c := ∫ y in A, ‖f y‖ ∂μ with hc
  have hc0 : 0 ≤ c := integral_nonneg (fun _ => norm_nonneg _)
  have h1 : ‖∫ y in A, f y ∂μ‖ ≤ c := norm_integral_le_integral_norm _
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hAfin : μ A < ⊤ := lt_of_le_of_lt hv ENNReal.ofReal_lt_top
  have hvr : (μ A).toReal ≤ 1 / N := by
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hv
    rwa [ENNReal.toReal_ofReal (by positivity)] at this
  have hv0 : 0 ≤ (μ A).toReal := ENNReal.toReal_nonneg
  have i1 : IntegrableOn (fun y => 2 * c * ‖f y‖) A μ := (hf.norm.const_mul _).integrableOn
  have i2 : IntegrableOn (fun _ : X => (N : ℝ) * c ^ 2) A μ := integrableOn_const hAfin.ne
  have i3 : IntegrableOn (fun y => ‖f y‖ ^ 2 / N) A μ := (hf2.div_const _).integrableOn
  have h2 : ∫ y in A, 2 * c * ‖f y‖ ∂μ ≤ ∫ y in A, ((N : ℝ) * c ^ 2 + ‖f y‖ ^ 2 / N) ∂μ := by
    apply setIntegral_mono_on i1 (i2.add i3) hA
    intro y _
    show 2 * c * ‖f y‖ ≤ (N : ℝ) * c ^ 2 + ‖f y‖ ^ 2 / N
    have h0 : 0 ≤ ((N : ℝ) * c - ‖f y‖) ^ 2 / N := by positivity
    have e : ((N : ℝ) * c - ‖f y‖) ^ 2 / N = N * c ^ 2 + ‖f y‖ ^ 2 / N - 2 * c * ‖f y‖ := by
      field_simp
      ring
    linarith
  rw [integral_const_mul, integral_add i2 i3, integral_div, setIntegral_const] at h2
  simp only [smul_eq_mul, Measure.real] at h2
  have h3 : (μ A).toReal * ((N : ℝ) * c ^ 2) ≤ c ^ 2 := by
    have : (μ A).toReal * ((N : ℝ) * c ^ 2) ≤ 1 / N * ((N : ℝ) * c ^ 2) :=
      mul_le_mul_of_nonneg_right hvr (by positivity)
    have e : 1 / (N : ℝ) * ((N : ℝ) * c ^ 2) = c ^ 2 := by field_simp
    linarith
  have h4 : c ^ 2 ≤ 1 / N * ∫ y in A, ‖f y‖ ^ 2 ∂μ := by
    have e : 2 * c * c = 2 * c ^ 2 := by ring
    have e' : (∫ y in A, ‖f y‖ ^ 2 ∂μ) / N = 1 / N * ∫ y in A, ‖f y‖ ^ 2 ∂μ := by ring
    linarith
  exact le_trans (pow_le_pow_left₀ (norm_nonneg _) h1 2) h4

lemma parseval (N : ℕ) (Q : Set X) (e : ℕ → X → ℂ)
    (hint : ∀ j j', IntegrableOn (fun x => e j x * conj (e j' x)) Q μ)
    (horth : ∀ j j', ∫ x in Q, e j x * conj (e j' x) ∂μ = if j = j' then 1 else 0)
    (a : ℕ → ℂ) :
    ∫ x in Q, ‖∑ j ∈ Finset.range N, e j x * a j‖ ^ 2 ∂μ = ∑ j ∈ Finset.range N, ‖a j‖ ^ 2 := by
  have key : ∀ x, ((‖∑ j ∈ Finset.range N, e j x * a j‖ ^ 2 : ℝ) : ℂ) =
      ∑ j ∈ Finset.range N, ∑ j' ∈ Finset.range N,
        (a j * conj (a j')) * (e j x * conj (e j' x)) := by
    intro x
    push_cast
    rw [← Complex.mul_conj', map_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun j' _ => ?_
    rw [map_mul]
    ring
  have h2 : ∫ x in Q, ((‖∑ j ∈ Finset.range N, e j x * a j‖ ^ 2 : ℝ) : ℂ) ∂μ =
      ((∑ j ∈ Finset.range N, ‖a j‖ ^ 2 : ℝ) : ℂ) := by
    simp_rw [key]
    rw [integral_finsetSum _ (fun j _ => integrable_finsetSum _
      (fun j' _ => (hint j j').const_mul _))]
    push_cast
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [integral_finsetSum _ (fun j' _ => (hint j j').const_mul _)]
    simp_rw [integral_const_mul, horth]
    rw [Finset.sum_eq_single j]
    · rw [if_pos rfl, mul_one, Complex.mul_conj']
    · intro j' _ hne
      rw [if_neg (Ne.symm hne), mul_zero]
    · intro hj'
      exact absurd hj hj'
  have h3 := integral_ofReal (μ := μ.restrict Q) (𝕜 := ℂ)
    (f := fun x => ‖∑ j ∈ Finset.range N, e j x * a j‖ ^ 2)
  exact Complex.ofReal_injective (h3.symm.trans h2)

open Classical in
lemma opbound (N : ℕ) (hN : 0 < N) (Q : Set X) (hQ : MeasurableSet Q) (J : X → ℕ)
    (hJ : Measurable J) (hJN : ∀ y ∈ Q, J y < N)
    (hv : ∀ j, μ (Q ∩ J ⁻¹' {j}) ≤ ENNReal.ofReal (1 / N))
    (e : ℕ → X → ℂ)
    (hint : ∀ j j', IntegrableOn (fun x => e j x * conj (e j' x)) Q μ)
    (horth : ∀ j j', ∫ x in Q, e j x * conj (e j' x) ∂μ = if j = j' then 1 else 0)
    (f : X → ℂ) (hf : Integrable f μ) (hf2 : Integrable (fun y => ‖f y‖ ^ 2) μ) :
    ∫ x, ‖∫ y, (if x ∈ Q ∧ y ∈ Q then e (J y) x else 0) * f y ∂μ‖ ^ 2 ∂μ
      ≤ 1 / N * ∫ y, ‖f y‖ ^ 2 ∂μ := by
  set A : ℕ → Set X := fun j => Q ∩ J ⁻¹' {j} with hAdef
  have hAm : ∀ j, MeasurableSet (A j) := fun j => hQ.inter (hJ (measurableSet_singleton j))
  have hdisj : Set.PairwiseDisjoint (↑(Finset.range N)) A := by
    intro i _ j _ hij
    refine Set.disjoint_left.2 ?_
    rintro y ⟨_, hy1⟩ ⟨_, hy2⟩
    have h1 : J y = i := hy1
    have h2 : J y = j := hy2
    exact hij (h1.symm.trans h2)
  have hU : (⋃ j ∈ Finset.range N, A j) = Q := by
    ext y
    simp only [Set.mem_iUnion, Finset.mem_range, exists_prop, hAdef, Set.mem_inter_iff,
      Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · rintro ⟨j, _, hy, _⟩
      exact hy
    · intro hy
      exact ⟨J y, hJN y hy, hy, rfl⟩
  set a : ℕ → ℂ := fun j => ∫ y in A j, f y ∂μ with hadef
  have inner : ∀ x, ∫ y, (if x ∈ Q ∧ y ∈ Q then e (J y) x else 0) * f y ∂μ
      = Q.indicator (fun x => ∑ j ∈ Finset.range N, e j x * a j) x := by
    intro x
    by_cases hx : x ∈ Q
    · rw [Set.indicator_of_mem hx]
      have e1 : (fun y => (if x ∈ Q ∧ y ∈ Q then e (J y) x else 0) * f y)
          = Q.indicator (fun y => e (J y) x * f y) := by
        funext y
        by_cases hy : y ∈ Q <;> simp [hx, hy]
      rw [e1, integral_indicator hQ, ← hU, integral_biUnion_finset _ (fun j _ => hAm j) hdisj]
      · refine Finset.sum_congr rfl fun j _ => ?_
        rw [hadef, ← integral_const_mul]
        refine setIntegral_congr_fun (hAm j) fun y hy => ?_
        have h1 : J y = j := hy.2
        simp only [h1]
      · intro j _
        have hi : IntegrableOn (fun y => e j x * f y) (A j) μ := hf.integrableOn.const_mul _
        refine hi.congr_fun (fun y hy => ?_) (hAm j)
        have h1 : J y = j := hy.2
        simp only [h1]
    · rw [Set.indicator_of_notMem hx]
      simp [hx]
  simp_rw [inner]
  have e2 : (fun x => ‖Q.indicator (fun x => ∑ j ∈ Finset.range N, e j x * a j) x‖ ^ 2)
      = Q.indicator (fun x => ‖∑ j ∈ Finset.range N, e j x * a j‖ ^ 2) := by
    funext x
    by_cases hx : x ∈ Q <;> simp [hx]
  rw [e2, integral_indicator hQ, parseval μ N Q e hint horth a]
  calc ∑ j ∈ Finset.range N, ‖a j‖ ^ 2
      ≤ ∑ j ∈ Finset.range N, 1 / N * ∫ y in A j, ‖f y‖ ^ 2 ∂μ :=
        Finset.sum_le_sum fun j _ => cell_bound μ N hN (A j) (hAm j) (hv j) f hf hf2
    _ = 1 / N * ∫ y in ⋃ j ∈ Finset.range N, A j, ‖f y‖ ^ 2 ∂μ := by
        rw [integral_biUnion_finset _ (fun j _ => hAm j) hdisj (fun j _ => hf2.integrableOn),
          Finset.mul_sum]
    _ ≤ 1 / N * ∫ y, ‖f y‖ ^ 2 ∂μ := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact setIntegral_le_integral hf2 (Eventually.of_forall fun y => by positivity)

end general

abbrev Sp := OMA.S_mo_409445.Space 1

/-- the coordinate map to the real line -/
noncomputable def pr : Sp ≃ᵐ ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans (MeasurableEquiv.funUnique (Fin 1) ℝ)

lemma pr_mp : MeasurePreserving pr volume volume :=
  (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 1)).trans
    (volume_preserving_funUnique (Fin 1) ℝ)

/-- unit interval in the space -/
def Q : Set Sp := pr ⁻¹' Set.Ico 0 1

lemma hQm : MeasurableSet Q := pr.measurable measurableSet_Ico

lemma volQ : volume Q = 1 := by
  rw [Q, pr_mp.measure_preimage_equiv, Real.volume_Ico]
  simp

/-- cell index -/
noncomputable def J (N : ℕ) (y : Sp) : ℕ := ⌊(N : ℝ) * pr y⌋₊

lemma hJm (N : ℕ) : Measurable (J N) :=
  Nat.measurable_floor.comp (measurable_const.mul pr.measurable)

/-- exponentials -/
noncomputable def ee (j : ℕ) (x : Sp) : ℂ := Complex.exp (((2 * Real.pi * j * pr x : ℝ) : ℂ) * I)

lemma ee_norm (j : ℕ) (x : Sp) : ‖ee j x‖ = 1 := Complex.norm_exp_ofReal_mul_I _

lemma ee_meas (j : ℕ) : Measurable (ee j) := by
  unfold ee
  have := pr.measurable
  fun_prop

lemma hJN (N : ℕ) (hN : 0 < N) : ∀ y ∈ Q, J N y < N := by
  intro y hy
  have hy' : pr y ∈ Set.Ico (0 : ℝ) 1 := hy
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  unfold J
  rw [Nat.floor_lt (mul_nonneg hNpos.le hy'.1)]
  nlinarith [hy'.2]

lemma hv (N : ℕ) (hN : 0 < N) (j : ℕ) :
    volume (Q ∩ J N ⁻¹' {j}) ≤ ENNReal.ofReal (1 / N) := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hsub : Q ∩ J N ⁻¹' {j} ⊆ pr ⁻¹' Set.Ico ((j : ℝ) / N) ((j + 1 : ℝ) / N) := by
    rintro y ⟨hy, hj⟩
    have hy' : pr y ∈ Set.Ico (0 : ℝ) 1 := hy
    have hj' : ⌊(N : ℝ) * pr y⌋₊ = j := hj
    rw [Nat.floor_eq_iff (mul_nonneg hNpos.le hy'.1)] at hj'
    show pr y ∈ Set.Ico ((j : ℝ) / N) ((j + 1 : ℝ) / N)
    constructor
    · rw [div_le_iff₀ hNpos]; linarith [hj'.1]
    · rw [lt_div_iff₀ hNpos]; linarith [hj'.2]
  refine (measure_mono hsub).trans ?_
  rw [pr_mp.measure_preimage_equiv, Real.volume_Ico]
  apply le_of_eq
  congr 1
  field_simp
  ring

lemma hint (j j' : ℕ) : IntegrableOn (fun x => ee j x * conj (ee j' x)) Q volume := by
  refine Measure.integrableOn_of_bounded (M := 1) (by rw [volQ]; simp) ?_ ?_
  · exact ((ee_meas j).mul (continuous_conj.measurable.comp (ee_meas j'))).aestronglyMeasurable
  · refine Eventually.of_forall fun x => ?_
    rw [norm_mul, RCLike.norm_conj, ee_norm, ee_norm, mul_one]

lemma horth (j j' : ℕ) :
    ∫ x in Q, ee j x * conj (ee j' x) = if j = j' then 1 else 0 := by
  set F : ℝ → ℂ := fun t : ℝ => Complex.exp ((((j : ℤ) - (j' : ℤ) : ℤ) * (2 * Real.pi * I)) * t)
    with hF
  have h1 : ∀ x : Sp, ee j x * conj (ee j' x) = F (pr x) := by
    intro x
    simp only [ee, hF]
    rw [← Complex.exp_conj, ← Complex.exp_add]
    congr 1
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
    push_cast
    ring
  have h2 := pr_mp.setIntegral_preimage_emb pr.measurableEmbedding F (Set.Ico 0 1)
  have h3 : ∫ x in Q, ee j x * conj (ee j' x) = ∫ x in pr ⁻¹' Set.Ico 0 1, F (pr x) :=
    setIntegral_congr_fun hQm (fun x _ => h1 x)
  rw [h3, h2, integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  simp only [hF]
  split_ifs with h
  · subst h
    simp
  · have hc : (((j : ℤ) - (j' : ℤ) : ℤ) : ℂ) * (2 * Real.pi * I) ≠ 0 := by
      apply mul_ne_zero
      · have : (j : ℤ) - (j' : ℤ) ≠ 0 := by omega
        exact_mod_cast this
      · simp [Real.pi_ne_zero]
    rw [integral_exp_mul_complex hc]
    simp only [Complex.ofReal_one, mul_one, Complex.ofReal_zero, mul_zero, Complex.exp_zero]
    rw [Complex.exp_int_mul_two_pi_mul_I]
    simp

open Classical in
/-- the kernels -/
noncomputable def K (n : ℕ) (z : Sp × Sp) : ℂ :=
  if z.1 ∈ Q ∧ z.2 ∈ Q then ee (J (n + 1) z.2) z.1 else 0

lemma K_meas (n : ℕ) : Measurable (K n) := by
  unfold K
  refine Measurable.ite ?_ ?_ measurable_const
  · exact (measurable_fst hQm).inter (measurable_snd hQm)
  · have h : Measurable (fun p : ℕ × Sp => ee p.1 p.2) :=
      measurable_from_prod_countable_right fun j => ee_meas j
    have h2 : Measurable (fun z : Sp × Sp => (J (n + 1) z.2, z.1)) :=
      ((hJm (n + 1)).comp measurable_snd).prodMk measurable_fst
    have h3 : Measurable ((fun p : ℕ × Sp => ee p.1 p.2) ∘ (fun z : Sp × Sp => (J (n + 1) z.2, z.1))) :=
      Measurable.comp h h2
    exact h3

lemma volS : volume (Q ×ˢ Q) = 1 := by
  rw [Measure.volume_eq_prod, Measure.prod_prod, volQ, one_mul]

lemma K_norm_le (n : ℕ) (z : Sp × Sp) :
    ‖K n z‖ ≤ ‖(Q ×ˢ Q).indicator (fun _ => (1 : ℝ)) z‖ := by
  unfold K
  by_cases h : z.1 ∈ Q ∧ z.2 ∈ Q
  · rw [if_pos h, Set.indicator_of_mem (Set.mem_prod.2 h), ee_norm]
    simp
  · rw [if_neg h]
    simp

lemma K_norm_on (n : ℕ) (z : Sp × Sp) (hz : z ∈ Q ×ˢ Q) : ‖K n z‖ = 1 := by
  unfold K
  rw [if_pos (Set.mem_prod.1 hz), ee_norm]

end OMA.P_mo_409445

open MeasureTheory Filter Complex OMA.P_mo_409445 in
open scoped Topology SchwartzMap in
theorem OMA.solution : type_of% @OMA.S_mo_409445.main := by
  intro H
  classical
  have hSm : MeasurableSet (Q ×ˢ Q) := hQm.prod hQm
  have hind : MemLp ((Q ×ˢ Q).indicator (fun _ => (1 : ℝ))) 2 (volume : Measure (Sp × Sp)) :=
    memLp_indicator_const 2 hSm 1 (Or.inr (by rw [volS]; simp))
  have hK2 : ∀ n, MemLp (K n) 2 (volume : Measure (Sp × Sp)) := fun n =>
    hind.of_le (K_meas n).aestronglyMeasurable (Eventually.of_forall (K_norm_le n))
  have hC : ∃ C : ℝ, ∀ n, (∫ z, ‖K n z‖ ^ 2) ≤ C := by
    refine ⟨∫ z, ‖(Q ×ˢ Q).indicator (fun _ => (1 : ℝ)) z‖ ^ 2, fun n => ?_⟩
    refine integral_mono_of_nonneg (Eventually.of_forall fun z => by positivity)
      (hind.integrable_norm_pow (by norm_num)) (Eventually.of_forall fun z => ?_)
    exact pow_le_pow_left₀ (norm_nonneg _) (K_norm_le n z) 2
  have hop : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ f : 𝓢(Sp, ℂ),
      (∫ x, ‖∫ y, (K n (x, y) - (0 : Sp × Sp → ℂ) (x, y)) * f y‖ ^ 2) ≤ ε * ∫ y, ‖f y‖ ^ 2 := by
    intro ε hε
    filter_upwards [eventually_ge_atTop ⌈1 / ε⌉₊] with n hn f
    have hf2 : Integrable (fun y => ‖f y‖ ^ 2) (volume : Measure Sp) :=
      (f.memLp 2 volume).norm.integrable_sq
    have hb := opbound volume (n + 1) (Nat.succ_pos n) Q hQm (J (n + 1)) (hJm (n + 1))
      (hJN (n + 1) (Nat.succ_pos n)) (hv (n + 1) (Nat.succ_pos n)) ee hint horth f
      f.integrable hf2
    have e : ∀ x y, K n (x, y) - (0 : Sp × Sp → ℂ) (x, y)
        = if x ∈ Q ∧ y ∈ Q then ee (J (n + 1) y) x else 0 := by
      intro x y
      simp [K]
    simp_rw [e]
    refine hb.trans (mul_le_mul_of_nonneg_right ?_ (integral_nonneg fun y => by positivity))
    have h1 : 1 / ε ≤ (n : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hn)
    have h2 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    push_cast
    rw [div_le_iff₀ h2]
    have h3 : 1 ≤ ε * n := by
      have := mul_le_mul_of_nonneg_left h1 hε.le
      rwa [mul_one_div_cancel hε.ne'] at this
    nlinarith
  obtain ⟨s, -, hae⟩ := H 1 one_pos K 0 hK2 MemLp.zero hC hop
  have hnot : ∀ z ∈ Q ×ˢ Q, ¬ Tendsto (fun n => K (s n) z) atTop (𝓝 ((0 : Sp × Sp → ℂ) z)) := by
    intro z hz ht
    have h1 := ht.norm
    have h2 : (fun n => ‖K (s n) z‖) = fun _ => (1 : ℝ) := funext fun n => K_norm_on (s n) z hz
    rw [h2] at h1
    have h3 := tendsto_nhds_unique h1 tendsto_const_nhds
    simp at h3
  have hnull : volume (Q ×ˢ Q) = 0 := measure_mono_null (fun z hz => hnot z hz) (ae_iff.1 hae)
  rw [volS] at hnull
  exact one_ne_zero hnull
