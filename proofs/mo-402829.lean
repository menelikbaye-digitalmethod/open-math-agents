import OMAStatements.S_mo_402829
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Probability.CentralLimitTheorem
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology BigOperators

namespace OMA.S_mo_402829

noncomputable section

-- Each coordinate is usually zero, with symmetric spikes of increasing amplitude.
private def size (k : ℕ) : ℝ := 4 ^ k
private def weight (k : ℕ) : ℝ≥0 := (4 ^ k * (k + 1))⁻¹
private def root (k : ℕ) : ℝ := Real.sqrt (Real.sqrt (k + 1))
private def amp (k : ℕ) : ℝ := Real.sqrt (size k * root k)
private def v (k : ℕ) : ℝ := root k / (k + 1)

private theorem size_pos (k : ℕ) : 0 < size k := by unfold size; positivity
private theorem root_pos (k : ℕ) : 0 < root k := by unfold root; positivity
private theorem amp_pos (k : ℕ) : 0 < amp k := by
  exact Real.sqrt_pos.2 (mul_pos (size_pos k) (root_pos k))
private theorem weight_le_one (k : ℕ) : weight k ≤ 1 := by
  unfold weight
  have h₁ : (1 : ℝ≥0) ≤ 4 ^ k := one_le_pow₀ (by norm_num)
  have h₂ : (1 : ℝ≥0) ≤ (k : ℝ≥0) + 1 :=
    le_add_of_nonneg_left (by positivity)
  exact inv_le_one_of_one_le₀ (one_le_mul_of_one_le_of_one_le h₁ h₂)
private theorem coe_weight (k : ℕ) : (weight k : ℝ) = (size k * (k + 1))⁻¹ := by
  simp [weight, size]
private theorem amp_sq (k : ℕ) : amp k ^ 2 = size k * root k :=
  Real.sq_sqrt (mul_nonneg (size_pos k).le (root_pos k).le)
private theorem root_sq (k : ℕ) : root k ^ 2 = Real.sqrt (k + 1) :=
  Real.sq_sqrt (Real.sqrt_nonneg _)

private def spike (k : ℕ) : Measure ℝ :=
  (↑(weight k / 2) : ℝ≥0∞) • Measure.dirac (amp k) +
  (↑(weight k / 2) : ℝ≥0∞) • Measure.dirac (-amp k) +
  (↑(1 - weight k) : ℝ≥0∞) • Measure.dirac 0

private instance spikeProbability (k : ℕ) : IsProbabilityMeasure (spike k) := by
  constructor
  simp only [spike, Measure.add_apply, Measure.smul_apply, Measure.dirac_apply_of_mem
    (Set.mem_univ _), smul_eq_mul, mul_one, ← ENNReal.coe_add, ENNReal.coe_eq_one]
  rw [add_halves, add_tsub_cancel_of_le (weight_le_one k)]

private theorem spike_integrable (k : ℕ) (g : ℝ → ℝ) : Integrable g (spike k) := by
  unfold spike
  exact (((integrable_dirac (by simp)).smul_measure_nnreal).add_measure
    ((integrable_dirac (by simp)).smul_measure_nnreal)).add_measure ((integrable_dirac (by simp)).smul_measure_nnreal)

private theorem spike_integral (k : ℕ) (g : ℝ → ℝ) :
    ∫ x, g x ∂spike k = ((weight k : ℝ) / 2) * (g (amp k) + g (-amp k)) +
      (1 - (weight k : ℝ)) * g 0 := by
  unfold spike
  have h (a : ℝ) (c : ℝ≥0) : Integrable g ((c : ℝ≥0∞) • Measure.dirac a) :=
    (integrable_dirac (by simp)).smul_measure_nnreal
  rw [integral_add_measure ((h _ _).add_measure (h _ _)) (h _ _),
    integral_add_measure (h _ _) (h _ _)]
  simp only [integral_smul_measure, integral_dirac, ENNReal.coe_toReal, NNReal.coe_div,
    NNReal.coe_ofNat, NNReal.coe_sub (weight_le_one k), NNReal.coe_one, smul_eq_mul]
  ring

private theorem spike_nonzero (k : ℕ) : spike k {x | x ≠ 0} = weight k := by
  have h := (amp_pos k).ne'
  have hs : MeasurableSet {x : ℝ | x ≠ 0} := (measurableSet_singleton (0 : ℝ)).compl
  simp [spike, hs, h]

private abbrev Obs := ℕ → ℝ
private abbrev Space := ℕ → Obs
private def law : Measure Obs := Measure.infinitePi spike
private instance : IsProbabilityMeasure law := by unfold law; infer_instance
private def prob : Measure Space := Measure.infinitePi fun _ ↦ law
private instance : IsProbabilityMeasure prob := by unfold prob; infer_instance
private def row (j : ℕ) (ω : Space) : Obs := ω j
private def coord (k : ℕ) (x : Obs) : ℝ := x k
private def value (k j : ℕ) (ω : Space) : ℝ := ω j k

private theorem row_meas (j : ℕ) : Measurable (row j) := measurable_pi_apply j
private theorem coord_meas (k : ℕ) : Measurable (coord k) := measurable_pi_apply k
private theorem value_meas (k j : ℕ) : Measurable (value k j) :=
  (coord_meas k).comp (row_meas j)

private theorem row_indep : iIndepFun row prob :=
  iIndepFun_infinitePi (X := fun _ ↦ id) fun _ ↦ measurable_id

private theorem row_law (j : ℕ) : HasLaw (row j) law prob :=
  ⟨(row_meas j).aemeasurable, Measure.infinitePi_map_eval _ j⟩

private theorem coord_law (k : ℕ) : HasLaw (coord k) (spike k) law :=
  ⟨(coord_meas k).aemeasurable, Measure.infinitePi_map_eval _ k⟩

private theorem value_law (k j : ℕ) : HasLaw (value k j) (spike k) prob := by
  exact (coord_law k).comp (row_law j)

private theorem value_indep (k : ℕ) : iIndepFun (value k) prob :=
  row_indep.comp (fun _ ↦ coord k) (fun _ ↦ coord_meas k)

private theorem coord_integrable (k : ℕ) : Integrable (coord k) law :=
  by
  have h := spike_integrable k id
  rw [← (coord_law k).map_eq] at h
  exact h.comp_aemeasurable (coord_meas k).aemeasurable

private theorem coord_mean (k : ℕ) : ∫ x, coord k x ∂law = 0 := by
  rw [(coord_law k).integral_eq, spike_integral]
  simp

private theorem value_integral (k j : ℕ) (g : ℝ → ℝ) (hg : Measurable g) :
    ∫ ω, g (value k j ω) ∂prob = ∫ z, g z ∂spike k := by
  rw [← (value_law k j).map_eq, integral_map (value_meas k j).aemeasurable hg.aestronglyMeasurable]

private theorem value_int (k j : ℕ) (g : ℝ → ℝ) (_hg : Measurable g) :
    Integrable (fun ω ↦ g (value k j ω)) prob := by
  have h := spike_integrable k g
  rw [← (value_law k j).map_eq] at h
  exact h.comp_aemeasurable (value_meas k j).aemeasurable

private theorem centered (k j : ℕ) : ∫ ω, value k j ω ∂prob = 0 := by
  exact (value_integral k j id measurable_id).trans (by rw [spike_integral]; simp)

private theorem second (k j : ℕ) : ∫ ω, (value k j ω)^2 ∂prob = v k := by
  rw [value_integral k j (fun z ↦ z^2) (by fun_prop), spike_integral]
  simp only [neg_sq, zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero, coe_weight]
  rw [amp_sq, v]
  field_simp [(size_pos k).ne']
  ring

private theorem third (k j : ℕ) : ∫ ω, (value k j ω)^3 ∂prob = 0 := by
  rw [value_integral k j (fun z ↦ z^3) (by fun_prop), spike_integral]
  ring

private theorem fourth (k j : ℕ) :
    ∫ ω, (value k j ω)^4 ∂prob = size k / Real.sqrt (k + 1) := by
  rw [value_integral k j (fun z ↦ z^4) (by fun_prop), spike_integral]
  have h : amp k ^ 4 = size k ^ 2 * Real.sqrt (k + 1) := by
    calc
      amp k ^ 4 = (amp k ^ 2)^2 := by ring
      _ = _ := by rw [amp_sq, mul_pow, root_sq]
  have hs : 0 < Real.sqrt (k + 1 : ℝ) := by positivity
  have hsq : (Real.sqrt (k + 1 : ℝ))^2 = k + 1 := Real.sq_sqrt (by positivity)
  have hn : (k : ℝ) + 1 ≠ 0 := by positivity
  have hk : size k ≠ 0 := (size_pos k).ne'
  rw [show (-amp k)^4 = amp k ^ 4 by ring, h, coe_weight]
  simp only [zero_pow (by decide : 4 ≠ 0), mul_zero, add_zero]
  field_simp [hs.ne', hn, hk]
  rw [hsq]
  ring

private def psum (k n : ℕ) (ω : Space) : ℝ := ∑ j ∈ Finset.range n, value k j ω

private theorem psum_meas (k n : ℕ) : Measurable (psum k n) :=
  Finset.measurable_fun_sum _ fun j _ ↦ value_meas k j

private theorem value_support (k j : ℕ) :
    ∀ᵐ ω ∂prob, value k j ω = amp k ∨ value k j ω = -amp k ∨ value k j ω = 0 := by
  have h : ∀ᵐ a ∂spike k, a = amp k ∨ a = -amp k ∨ a = 0 := by
    unfold spike
    rw [ae_add_measure_iff, ae_add_measure_iff]
    exact ⟨⟨Measure.ae_smul_measure (by simp [ae_dirac_eq]) _,
      Measure.ae_smul_measure (by simp [ae_dirac_eq]) _⟩,
      Measure.ae_smul_measure (by simp [ae_dirac_eq]) _⟩
  exact ((value_law k j).ae_iff (by fun_prop)).2 h

private theorem value_bound (k : ℕ) : ∀ᵐ ω ∂prob, ∀ j, |value k j ω| ≤ amp k := by
  refine ae_all_iff.2 fun j ↦ (value_support k j).mono ?_
  rintro ω (h | h | h) <;> simp [h, abs_of_pos (amp_pos k), (amp_pos k).le]

private theorem psum_bound (k n : ℕ) : ∀ᵐ ω ∂prob, |psum k n ω| ≤ n * amp k := by
  filter_upwards [value_bound k] with ω hw
  exact (Finset.abs_sum_le_sum_abs ..).trans (by
    simpa using Finset.sum_le_sum (s := Finset.range n) fun j _ ↦ hw j)

private theorem psum_monomial_int (k n a b : ℕ) (c : ℝ) :
    Integrable (fun ω ↦ c * (psum k n ω)^a * (value k n ω)^b) prob := by
  have hx := psum_meas k n
  have hy := value_meas k n
  have hA := (amp_pos k).le
  refine Integrable.of_bound (Measurable.aestronglyMeasurable (by fun_prop))
    (|c| * (n * amp k)^a * (amp k)^b) ?_
  filter_upwards [psum_bound k n, value_bound k] with ω hω hv
  simp only [Real.norm_eq_abs, abs_mul, abs_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (hv n) _)
    (mul_nonneg (abs_nonneg _) (by positivity)) |>.trans
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hω _) (abs_nonneg _))
      (by positivity))

private theorem psum_integrable_pow (k n a : ℕ) :
    Integrable (fun ω ↦ (psum k n ω)^a) prob := by
  simpa using psum_monomial_int k n a 0 1

private theorem psum_second (k n : ℕ) : ∫ ω, (psum k n ω)^2 ∂prob = n * v k := by
  induction n with
  | zero => simp [psum]
  | succ n ih =>
    have heq : (∑ j ∈ Finset.range n, value k j) = psum k n := by
      ext ω; simp [psum, Finset.sum_apply]
    have hind := (value_indep k).indepFun_finsetSum_of_notMem (value_meas k)
      (s := Finset.range n) (i := n) (by simp)
    rw [heq] at hind
    have hm := hind.integral_fun_mul_eq_mul_integral (psum_meas k n).aestronglyMeasurable
      (value_meas k n).aestronglyMeasurable
    have hi := psum_monomial_int k n 1 1 2
    simp only [pow_one] at hi
    have expanded : (fun ω ↦ (psum k (n+1) ω)^2) = fun ω ↦
        (psum k n ω)^2 + 2 * (psum k n ω * value k n ω) + (value k n ω)^2 := by
      funext ω; simp only [psum, Finset.sum_range_succ]; ring
    rw [expanded, integral_add, integral_add, integral_const_mul, hm, centered, second, ih]
    · push_cast; ring
    · exact psum_integrable_pow k n 2
    · simpa [← mul_assoc] using hi
    · exact (psum_integrable_pow k n 2).add (by simpa [← mul_assoc] using hi)
    · exact value_int k n (fun z ↦ z^2) (by fun_prop)

private theorem psum_fourth (k n : ℕ) :
    ∫ ω, (psum k n ω)^4 ∂prob ≤
      n * (size k / Real.sqrt (k + 1)) + 3 * n^2 * (v k)^2 := by
  induction n with
  | zero => simp [psum]
  | succ n ih =>
    let X := psum k n
    let Y := value k n
    have hmX : Measurable X := psum_meas k n
    have hmY : Measurable Y := value_meas k n
    have hind : IndepFun X Y prob := by
      have heq : (∑ j ∈ Finset.range n, value k j) = X := by
        ext ω; simp [X, psum, Finset.sum_apply]
      rw [← heq]
      exact (value_indep k).indepFun_finsetSum_of_notMem (value_meas k)
        (s := Finset.range n) (i := n) (by simp)
    have hmul (a b : ℕ) : (∫ ω, (X ω)^a * (Y ω)^b ∂prob) =
        (∫ ω, (X ω)^a ∂prob) * (∫ ω, (Y ω)^b ∂prob) :=
      hind.integral_fun_comp_mul_comp (f := fun z ↦ z^a) (g := fun z ↦ z^b)
        hmX.aemeasurable hmY.aemeasurable (by fun_prop) (by fun_prop)
    have hi (a b : ℕ) (c : ℝ) :
        Integrable (fun ω ↦ c * ((X ω)^a * (Y ω)^b)) prob := by
      simpa only [← mul_assoc] using psum_monomial_int k n a b c
    have h1 := hi 3 1 4
    have h2 := hi 2 2 6
    have h3 := hi 1 3 4
    have h4 := psum_integrable_pow k n 4
    have h5 := value_int k n (fun z ↦ z^4) (by fun_prop)
    change Integrable (fun ω ↦ (X ω)^4) prob at h4
    change Integrable (fun ω ↦ (Y ω)^4) prob at h5
    have expanded : (fun ω ↦ (psum k (n+1) ω)^4) = fun ω ↦
        (X ω)^4 + 4 * ((X ω)^3 * (Y ω)^1) + 6 * ((X ω)^2 * (Y ω)^2) +
          4 * ((X ω)^1 * (Y ω)^3) + (Y ω)^4 := by
      funext ω; dsimp [X, Y]; simp only [psum, Finset.sum_range_succ]; ring
    rw [expanded]
    have e1 := integral_add (((h4.add h1).add h2).add h3) h5
    have e2 := integral_add ((h4.add h1).add h2) h3
    have e3 := integral_add (h4.add h1) h2
    have e4 := integral_add h4 h1
    simp only [Pi.add_apply] at e1 e2 e3 e4
    rw [e1, e2, e3, e4]
    simp_rw [integral_const_mul, hmul, pow_one]
    dsimp [X, Y] at *
    rw [centered, third, second, fourth, psum_second]
    push_cast
    linarith [sq_nonneg (v k)]

-- The scalar central limit theorem applies to every finite coordinate combination.
private def combination (s : Finset ℕ) (a : ℕ → ℝ) (g : Obs) : ℝ :=
  ∑ i ∈ s, a i * g i

private theorem combination_meas (s : Finset ℕ) (a : ℕ → ℝ) :
    Measurable (combination s a) :=
  Finset.measurable_fun_sum _ fun k _ ↦ (coord_meas k).const_mul _

private def finvar (s : Finset ℕ) (a : ℕ → ℝ) : ℝ≥0 :=
  ∑ k ∈ s, (a k ^ 2).toNNReal * (v k).toNNReal

private theorem gaussian_combo (s : Finset ℕ) (a : ℕ → ℝ) :
    HasLaw (combination s a) (gaussianReal 0 (finvar s a))
      (Measure.infinitePi fun k ↦ gaussianReal 0 (v k).toNNReal) := by
  classical
  let ν : Measure Obs := Measure.infinitePi fun k ↦ gaussianReal 0 (v k).toNNReal
  change HasLaw (combination s a) _ ν
  have hmeas (k : ℕ) : Measurable (fun g : Obs ↦ a k * g k) := (coord_meas k).const_mul _
  have hind : iIndepFun (fun k (g : Obs) ↦ a k * g k) ν :=
    iIndepFun_infinitePi (X := fun k x ↦ a k * x) (by fun_prop)
  have hterm (k : ℕ) : HasLaw (fun g : Obs ↦ a k * g k)
      (gaussianReal 0 ((a k ^ 2).toNNReal * (v k).toNNReal)) ν := by
    have hc : HasLaw (coord k) (gaussianReal 0 (v k).toNNReal) ν :=
      ⟨(coord_meas k).aemeasurable, Measure.infinitePi_map_eval _ k⟩
    have heq : (a k ^ 2).toNNReal = NNReal.mk (a k ^ 2) (sq_nonneg _) :=
      NNReal.eq (Real.coe_toNNReal _ (sq_nonneg _))
    simpa [coord, heq] using gaussianReal_const_mul hc (a k)
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨(combination_meas _ _).aemeasurable, by
      have heq : combination ∅ a = fun _ ↦ (0 : ℝ) := by ext; simp [combination]
      simp [heq, finvar, gaussianReal_zero_var, Measure.map_const, ν]⟩
  | insert k s hks ih =>
    refine ⟨(combination_meas _ _).aemeasurable, ?_⟩
    have hi := hind.indepFun_finsetSum_of_notMem hmeas hks
    have he : (∑ j ∈ s, (fun g : Obs ↦ a j * g j)) = combination s a := by
      ext g; simp [combination, Finset.sum_apply]
    rw [he] at hi
    have heq : combination (insert k s) a = (fun g : Obs ↦ a k * g k) + combination s a := by
      funext g; simp [combination, Finset.sum_insert hks]
    rw [heq, gaussianReal_add_gaussianReal_of_indepFun hi.symm (hterm k).map_eq ih.map_eq]
    simp [finvar, Finset.sum_insert hks]

private theorem coord_memLp (k j : ℕ) : MemLp (value k j) 2 prob := by
  apply (memLp_two_iff_integrable_sq (value_meas k j).aestronglyMeasurable).2
  exact value_int k j (fun z ↦ z^2) (by fun_prop)

private theorem individual_variance (k j : ℕ) : variance (value k j) prob = v k := by
  rw [variance_eq_integral (value_meas k j).aemeasurable, centered]
  simpa using second k j

private theorem finite_laws (s : Finset ℕ) (a : ℕ → ℝ) :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ ∑ k ∈ s, a k * ((Real.sqrt n)⁻¹ * psum k n ω)) atTop id
      (fun _ ↦ prob) (gaussianReal 0 (finvar s a)) := by
  let X (j : ℕ) (ω : Space) : ℝ := combination s a (row j ω)
  have hXm (j : ℕ) : Measurable (X j) := (combination_meas s a).comp (row_meas j)
  have hXi : iIndepFun X prob := row_indep.comp (fun _ ↦ combination s a)
    (fun _ ↦ combination_meas s a)
  have hXd (j : ℕ) : IdentDistrib (X j) (X 0) prob prob := by
    refine ⟨(hXm j).aemeasurable, (hXm 0).aemeasurable, ?_⟩
    change prob.map (combination s a ∘ row j) = prob.map (combination s a ∘ row 0)
    rw [← Measure.map_map (combination_meas s a) (row_meas j),
      ← Measure.map_map (combination_meas s a) (row_meas 0),
      (row_law j).map_eq, (row_law 0).map_eq]
  have hXL (j : ℕ) : MemLp (X j) 2 prob := by
    exact memLp_finsetSum s fun k _ ↦ (coord_memLp k j).const_mul (a k)
  have hmean : ∫ ω, X 0 ω ∂prob = 0 := by
    change (∫ ω, ∑ k ∈ s, a k * value k 0 ω ∂prob) = 0
    rw [integral_finsetSum s]
    · simp [integral_const_mul, centered]
    · exact fun k _ ↦ (value_int k 0 id measurable_id).const_mul _
  have hvar : (variance (X 0) prob).toNNReal = finvar s a := by
    have h_ind : iIndepFun (fun k ω ↦ a k * value k 0 ω) prob := by
      have hl : iIndepFun (fun k (x : Obs) ↦ a k * x k) law :=
        iIndepFun_infinitePi (X := fun k x ↦ a k * x) (by fun_prop)
      have hmeas : ∀ k, Measurable (fun x : Obs ↦ a k * x k) :=
        fun k ↦ (coord_meas k).const_mul _
      change iIndepFun (fun k ↦ (fun x : Obs ↦ a k * x k) ∘ row 0) prob
      rw [iIndepFun_iff_map_fun_eq_infinitePi_map (fun k ↦
        (hmeas k).comp (row_meas 0))]
      change prob.map ((fun x : Obs ↦ fun k ↦ a k * x k) ∘ row 0) =
        Measure.infinitePi (fun k ↦ prob.map ((fun x : Obs ↦ a k * x k) ∘ row 0))
      rw [← Measure.map_map (measurable_pi_lambda _ hmeas) (row_meas 0), (row_law 0).map_eq]
      simp_rw [← Measure.map_map (hmeas _) (row_meas 0), (row_law 0).map_eq]
      exact hl.map_fun_eq_infinitePi_map hmeas
    have heq : X 0 = ∑ k ∈ s, (fun ω ↦ a k * value k 0 ω) := by
      ext ω; simp [X, combination, row, value]
    rw [heq, IndepFun.variance_sum
      (fun k _ ↦ (coord_memLp k 0).const_mul (a k)) (fun _ _ _ _ h ↦ h_ind.indepFun h)]
    simp_rw [variance_const_mul, individual_variance]
    apply NNReal.eq
    have hv (k : ℕ) : 0 ≤ v k := div_nonneg (root_pos k).le (by positivity)
    rw [Real.coe_toNNReal _ (Finset.sum_nonneg fun k _ ↦ mul_nonneg (sq_nonneg _) (hv k))]
    simp [finvar, NNReal.coe_mul, hv, sq_nonneg]
  have hY : HasLaw id (gaussianReal 0 (variance (X 0) prob).toNNReal)
      (gaussianReal 0 (finvar s a)) := by
    rw [hvar]; exact ⟨measurable_id.aemeasurable, Measure.map_id⟩
  have hCLT := tendstoInDistribution_inv_sqrt_mul_sum_sub hY (hXL 0) hXi hXd
  convert hCLT using 3
  rename_i n ω
  rw [hmean, mul_zero, sub_zero]
  simp only [X, combination, psum, value, row, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro _ _
  apply Finset.sum_congr rfl
  intro _ _
  ring

-- A weighted supremum bound puts the normalized processes in compact boxes.
private def scale (k : ℕ) : ℝ := ((k : ℝ) + 1) ^ (1 / 16 : ℝ)
private def varianceTail (k : ℕ) : ℝ := ((k : ℝ) + 1) ^ (-5 / 4 : ℝ)

private theorem scale_ge_one (k : ℕ) : 1 ≤ scale k :=
  Real.one_le_rpow (by exact le_add_of_nonneg_left (Nat.cast_nonneg k)) (by norm_num)

private theorem root_rpow (k : ℕ) : root k = ((k : ℝ) + 1) ^ (1 / 4 : ℝ) := by
  unfold root
  rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]
  norm_num

private theorem scale_four (k : ℕ) : scale k ^ 4 = root k := by
  rw [scale, root_rpow, ← Real.rpow_mul_natCast (by positivity)]
  norm_num

private theorem scaled_variance (k : ℕ) : scale k ^ 4 * (v k)^2 = varianceTail k := by
  have h : 0 < (k : ℝ) + 1 := by positivity
  rw [scale_four, v, root_rpow, varianceTail, div_pow, ← Real.rpow_mul_natCast h.le,
    ← mul_div_assoc, ← Real.rpow_add h, ← Real.rpow_natCast ((k : ℝ) + 1) 2, ← Real.rpow_sub h]
  norm_num

private theorem varianceTail_summable : Summable varianceTail := by
  change Summable (fun k : ℕ ↦ ((k : ℝ) + 1) ^ (-5 / 4 : ℝ))
  simpa [Nat.cast_add] using (summable_nat_add_iff (f := fun n : ℕ ↦
    (n : ℝ) ^ (-5 / 4 : ℝ)) 1).2 (Real.summable_nat_rpow.2 (by norm_num))

private def box (M : ℝ) : Set (ℕ → ℝ) := Set.pi Set.univ fun k ↦ Icc (-(M / scale k)) (M / scale k)

private theorem box_mem (M : ℝ) (x : ℕ → ℝ) : x ∈ box M ↔ ∀ k, |x k| ≤ M / scale k := by
  simp [box, abs_le, Pi.le_def, forall_and]

private def boxLift (M : ℝ) (hM : 0 ≤ M) (x : box M) : lp (fun _ : ℕ ↦ ℝ) ∞ :=
  ⟨x.1, memℓp_infty ⟨M, fun _ ⟨k, hk⟩ ↦ hk ▸
    ((box_mem M x.1).1 x.2 k).trans (div_le_self hM (scale_ge_one k))⟩⟩

private theorem box_compact (M : ℝ) (hM : 0 ≤ M) :
    IsCompact (Set.range (boxLift M hM)) := by
  have hb : IsCompact (box M) := isCompact_univ_pi fun _ ↦ isCompact_Icc
  let hcompact : CompactSpace (box M) := isCompact_iff_compactSpace.1 hb
  apply isCompact_range
  rw [continuous_iff_continuousAt]
  intro x
  rw [Metric.continuousAt_iff']
  intro ε hε
  have hscale : Tendsto scale atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp
      (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  have hsmall := (hscale.const_div_atTop M).eventually
      (gt_mem_nhds (show 0 < ε / 4 by positivity))
  obtain ⟨N, hN⟩ := eventually_atTop.1 hsmall
  have hcoord (k : ℕ) : Continuous (fun y : box M ↦ y.1 k) :=
    (continuous_apply k).comp continuous_subtype_val
  have hev : ∀ᶠ y in 𝓝 x, ∀ k ∈ Finset.range N, |y.1 k - x.1 k| < ε/2 := by
    rw [eventually_all_finset]
    intro k _
    have hc : Tendsto (fun y : box M ↦ |y.1 k - x.1 k|) (𝓝 x) (𝓝 0) := by
      have ht := ((hcoord k).continuousAt (x := x)).sub
        (continuousAt_const (x := x) (y := x.1 k))
      have ht := ht.abs
      simpa only [ContinuousAt, Pi.sub_apply, sub_self, abs_zero] using ht
    exact hc.eventually (gt_mem_nhds (show 0 < ε / 2 by positivity))
  filter_upwards [hev] with y hy
  rw [dist_eq_norm]
  refine (lp.norm_le_of_forall_le' (ε / 2) fun k ↦ ?_).trans_lt (by linarith)
  change |(y.1 k) - (x.1 k)| ≤ ε / 2
  by_cases hk : k < N
  · exact (hy k (Finset.mem_range.2 hk)).le
  · have hs : M / scale k < ε / 4 := hN k (Nat.le_of_not_gt hk)
    have h1 := (box_mem M _).1 x.2 k
    have h2 := (box_mem M _).1 y.2 k
    have ht : |y.1 k - x.1 k| ≤ |y.1 k| + |x.1 k| := by
      simpa using abs_sub_le (y.1 k) 0 (x.1 k)
    linarith

private def bad (M : ℝ) (n k : ℕ) : Set Space :=
  {ω | M < |(Real.sqrt n)⁻¹ * psum k n ω| * scale k}

private theorem small_bound (M : ℝ) (hM : 0 < M) (n : ℕ) (hn : 0 < n) (k : ℕ) :
    prob (bad M n k) ≤ ENNReal.ofReal ((size k / n + 3 * varianceTail k) / M^4) := by
  let f (ω : Space) := ((Real.sqrt n)⁻¹ * psum k n ω * scale k)^4
  have hpsum := psum_meas k n
  have hf : Measurable f := by fun_prop
  have hfn (ω : Space) : 0 ≤ f ω := by dsimp [f]; positivity
  have heq : f = fun ω ↦ (((Real.sqrt n)⁻¹)^4 * scale k ^ 4) * (psum k n ω)^4 := by
    funext ω; dsimp [f]; ring
  have hfi : Integrable f prob := by rw [heq]; exact (psum_integrable_pow k n 4).const_mul _
  have hset : bad M n k ⊆ {ω | ENNReal.ofReal (M^4) ≤ ENNReal.ofReal (f ω)} := by
    intro ω hw
    change ENNReal.ofReal _ ≤ ENNReal.ofReal _
    apply ENNReal.ofReal_le_ofReal
    have hsc : 0 ≤ scale k := (zero_le_one.trans (scale_ge_one k))
    have h := pow_le_pow_left₀ hM.le (show M ≤ _ from (show M < _ from hw).le) 4
    simpa only [f, mul_pow, (show Even (4 : ℕ) by decide).pow_abs] using h
  refine (measure_mono hset).trans ((meas_ge_le_lintegral_div
    ((hf.ennreal_ofReal).aemeasurable) (ε := ENNReal.ofReal (M ^ 4))
      (ne_of_gt (ENNReal.ofReal_pos.2 (pow_pos hM _))) ENNReal.ofReal_ne_top).trans ?_)
  rw [← ofReal_integral_eq_lintegral_ofReal hfi (ae_of_all _ hfn), ← ENNReal.ofReal_div_of_pos
    (pow_pos hM _)]
  apply ENNReal.ofReal_le_ofReal
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [heq, integral_const_mul]
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have hs : ((Real.sqrt n)⁻¹)^4 = ((n : ℝ)^2)⁻¹ := by
    rw [inv_pow, show (Real.sqrt n)^4 = ((Real.sqrt n)^2)^2 by ring,
      Real.sq_sqrt hnR.le]
  rw [hs]
  refine (mul_le_mul_of_nonneg_left (psum_fourth k n) (by positivity)).trans ?_
  have hr : root k ≤ Real.sqrt (k+1) := by
    rw [root_rpow, Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le (by exact le_add_of_nonneg_left (Nat.cast_nonneg k)) (by norm_num)
  calc
    _ = size k / n * (scale k ^ 4 / Real.sqrt (k+1)) +
        3 * (scale k ^ 4 * (v k)^2) := by field_simp
    _ ≤ _ := by
      rw [scaled_variance, scale_four]
      have h : root k / Real.sqrt (k+1) ≤ 1 :=
        (div_le_one (by positivity)).2 hr
      nlinarith [mul_le_mul_of_nonneg_left h (div_nonneg (size_pos k).le (Nat.cast_nonneg n))]

private theorem large_bound (M : ℝ) (hM : 0 ≤ M) (n k : ℕ) :
    prob (bad M n k) ≤ ENNReal.ofReal (n * (size k)⁻¹) := by
  have hset : bad M n k ⊆ ⋃ j ∈ Finset.range n, {ω | value k j ω ≠ 0} := by
    intro ω hw
    by_contra! h
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_not] at h
    have : psum k n ω = 0 := Finset.sum_eq_zero h
    simp [bad, this, not_lt.mpr hM] at hw
  refine (measure_mono hset).trans ((measure_biUnion_finset_le _ _).trans ?_)
  have hm (j : ℕ) : prob {ω | value k j ω ≠ 0} = weight k := by
    rw [(value_law k j).measure_eq (show MeasurableSet {x : ℝ | x ≠ 0} from
      (measurableSet_singleton (0 : ℝ)).compl), spike_nonzero]
  simp_rw [hm]
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [coe_weight, mul_inv]
  have h : ((k : ℝ) + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀
    (le_add_of_nonneg_left (Nat.cast_nonneg k))
  simpa using mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left h (inv_nonneg.2 (size_pos k).le)) (Nat.cast_nonneg n)

-- Fourth moments control small-amplitude coordinates. A union bound controls large spikes.
private theorem uniform_bound (M : ℕ) (hM : 0 < M) (n : ℕ) (hn : 0 < n) :
    prob (⋃ k, bad M n k) ≤ ENNReal.ofReal
      ((2 * M + 3 * (∑' k, varianceTail k)) / (M : ℝ)^4 + 2 / M) := by
  let m := Nat.log 4 (n * M)
  have hm1 : size m ≤ (n : ℝ) * M := by
    unfold size m
    exact_mod_cast Nat.pow_log_le_self 4 (Nat.mul_ne_zero hn.ne' hM.ne')
  have hm2 : (n : ℝ) * M < size (m + 1) := by
    unfold size m
    exact_mod_cast Nat.lt_pow_succ_log_self (by decide : 1 < 4) (n * M)
  have hMr : 0 < (M : ℝ) := by exact_mod_cast hM
  have hnr : 0 < (n : ℝ) := by exact_mod_cast hn
  have hunion : (⋃ k, bad M n k) ⊆
      (⋃ k ∈ Finset.range (m+1), bad M n k) ∪ (⋃ k, bad M n (m+1+k)) := by
    intro ω hω
    obtain ⟨k, hk⟩ := Set.mem_iUnion.1 hω
    by_cases h : k < m + 1
    · exact Or.inl (Set.mem_iUnion.2 ⟨k, Set.mem_iUnion.2 ⟨Finset.mem_range.2 h, hk⟩⟩)
    · exact Or.inr (Set.mem_iUnion.2 ⟨k - (m+1), by
      rw [Nat.add_sub_of_le (show m + 1 ≤ k by omega)]; exact hk⟩)
  have hlow : prob (⋃ k ∈ Finset.range (m+1), bad M n k) ≤
      ENNReal.ofReal ((2 * M + 3 * (∑' k, varianceTail k)) / (M : ℝ)^4) := by
    refine (measure_biUnion_finset_le _ _).trans ((Finset.sum_le_sum fun k _ ↦
      small_bound M hMr n hn k).trans ?_)
    rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ ↦ by
      have hs := (size_pos k).le
      unfold varianceTail
      positivity)]
    apply ENNReal.ofReal_le_ofReal
    rw [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.mul_sum]
    apply div_le_div_of_nonneg_right _ (by positivity)
    have hsize : ∑ k ∈ Finset.range (m+1), size k ≤ 2 * size m := by
      simp only [size]
      rw [geom_sum_eq (by norm_num : (4 : ℝ) ≠ 1), pow_succ]
      linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 4) m]
    have hvar := varianceTail_summable.sum_le_tsum (Finset.range (m+1))
      (fun _ _ ↦ by unfold varianceTail; positivity)
    have hs : (∑ k ∈ Finset.range (m+1), size k) / n ≤ 2 * M := by
      apply (div_le_iff₀ hnr).2
      linarith [hsize.trans (mul_le_mul_of_nonneg_left hm1 (by norm_num : (0 : ℝ) ≤ 2))]
    linarith
  have hhigh : prob (⋃ k, bad M n (m+1+k)) ≤ ENNReal.ofReal (2 / M) := by
    refine (measure_iUnion_le _).trans ((ENNReal.tsum_le_tsum fun k ↦
      large_bound M hMr.le n (m+1+k)).trans ?_)
    have eqterm (k : ℕ) : (n : ℝ) * (size (m + 1 + k))⁻¹ =
        ((n : ℝ) / size (m+1)) * ((4:ℝ)⁻¹)^k := by
      simp only [size, pow_add, div_eq_mul_inv, mul_inv, inv_pow]
      ring
    simp_rw [eqterm]
    have hm := (size_pos (m+1)).le
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity)
      ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _)]
    apply ENNReal.ofReal_le_ofReal
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    have hdiv : (n : ℝ) / size (m+1) ≤ 1 / M := by
      apply (div_le_div_iff₀ (size_pos _) hMr).2
      simpa using hm2.le
    have hinv : 0 ≤ (1 : ℝ) / M := by positivity
    have he : ((1 : ℝ) - 4⁻¹)⁻¹ = 4 / 3 := by norm_num
    rw [he]
    calc
      _ ≤ (1 / (M : ℝ)) * (4 / 3) := mul_le_mul_of_nonneg_right hdiv (by norm_num)
      _ ≤ _ := by
        rw [show (2 : ℝ) / M = (1 / (M : ℝ)) * 2 by ring]
        exact mul_le_mul_of_nonneg_left (by norm_num) hinv
  refine (measure_mono hunion).trans ((measure_union_le _ _).trans ((add_le_add hlow hhigh).trans ?_))
  have ht : 0 ≤ ∑' k, varianceTail k := tsum_nonneg fun _ ↦ by unfold varianceTail; positivity
  have hL : 0 ≤ (2 * M + 3 * (∑' k, varianceTail k)) / (M : ℝ)^4 :=
    div_nonneg (add_nonneg (by positivity) (mul_nonneg (by norm_num) ht)) (by positivity)
  have hU : 0 ≤ 2 / (M : ℝ) := by positivity
  rw [ENNReal.ofReal_add hL hU]

private theorem genuine_tight :
    ∀ ε : ℝ≥0∞, 0 < ε → ∃ K : Set (lp (fun _ : ℕ ↦ ℝ) ∞), IsCompact K ∧
    ∀ n : ℕ, 1 ≤ n → prob {ω | ¬ ∃ g ∈ K, ∀ i, g i = (Real.sqrt n)⁻¹ * psum i n ω} < ε := by
  intro ε hε
  obtain ⟨δ, _, hδ, hδε⟩ := ENNReal.lt_iff_exists_real_btwn.1 hε
  have hδr : 0 < δ := ENNReal.ofReal_pos.1 hδ
  let C : ℝ := 3 * ∑' k, varianceTail k
  have hlim : Tendsto (fun M : ℕ ↦ (2 * M + C) / (M : ℝ)^4 + 2 / M) atTop (𝓝 0) := by
    have h1 := tendsto_const_div_atTop_nhds_zero_nat (𝕜 := ℝ) (2 : ℝ)
    have h3 := h1.comp (tendsto_pow_atTop (by decide : 3 ≠ 0))
    have h4 := (tendsto_const_div_atTop_nhds_zero_nat C).comp
      (tendsto_pow_atTop (by decide : 4 ≠ 0))
    have ht := (h3.add h4).add h1
    simp only [Function.comp_apply, Nat.cast_pow, zero_add] at ht
    refine ht.congr' ((eventually_ge_atTop 1).mono fun m hm ↦ ?_)
    have hn : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
    field_simp [hn]
  obtain ⟨M, hMpos, hMt⟩ : ∃ M : ℕ, 0 < M ∧ (2 * M + C) / (M : ℝ)^4 + 2 / M < δ := by
    exact ((eventually_gt_atTop 0).and (hlim.eventually (gt_mem_nhds hδr))).exists
  have hM : 0 ≤ (M : ℝ) := by positivity
  refine ⟨Set.range (boxLift M hM), box_compact M hM, fun n hn ↦ ?_⟩
  have hsub : {ω | ¬ ∃ g ∈ Set.range (boxLift M hM),
        ∀ i, g i = (Real.sqrt n)⁻¹ * psum i n ω} ⊆ ⋃ k, bad M n k := by
    intro ω hω
    by_contra! hb
    let x (k : ℕ) := (Real.sqrt n)⁻¹ * psum k n ω
    have hx : x ∈ box M := by
      refine (box_mem M _).2 fun k ↦ (le_div_iff₀ ?_).2 ?_
      · exact zero_lt_one.trans_le (scale_ge_one k)
      · exact le_of_not_gt (fun hk ↦ hb (Set.mem_iUnion.2 ⟨k, hk⟩))
    exact hω ⟨boxLift M hM ⟨x, hx⟩, Set.mem_range_self _, fun _ ↦ rfl⟩
  refine ((measure_mono hsub).trans (uniform_bound M hMpos n hn)).trans_lt ?_
  exact (ENNReal.ofReal_lt_ofReal_iff hδr).2 hMt |>.trans hδε

-- Disjoint coordinates give independent events that a spike occurs in a time block.
private def blockSize (k : ℕ) : ℕ := 4^k
private def blockBad (k : ℕ) : Set Space :=
  {ω | ∃ j < blockSize k, value k (j+3) ω ≠ 0}

private theorem block_meas (k : ℕ) : MeasurableSet (blockBad k) := by
  have heq : blockBad k = ⋃ j ∈ Finset.range (blockSize k), {ω | value k (j+3) ω ≠ 0} := by
    ext ω; simp [blockBad]
  rw [heq]
  exact Finset.measurableSet_biUnion _ fun j _ ↦ (value_meas k (j+3)) (measurableSet_singleton (0 : ℝ)).compl

private def columnLaw (k : ℕ) : Measure Obs := Measure.infinitePi fun _ ↦ spike k
private instance (k : ℕ) : IsProbabilityMeasure (columnLaw k) := by
  unfold columnLaw; infer_instance

private def transpose (ω : Space) (k j : ℕ) : ℝ := ω j k
private theorem transpose_meas : Measurable transpose := by
  exact measurable_pi_lambda _ fun k ↦ measurable_pi_lambda _ fun j ↦ value_meas k j

private theorem transpose_map : prob.map transpose = Measure.infinitePi columnLaw := by
  let uncurry := (MeasurableEquiv.curry ℕ ℕ ℝ).symm
  let swap := MeasurableEquiv.piCongrLeft (fun _ : ℕ × ℕ ↦ ℝ) (Equiv.prodComm ℕ ℕ)
  let curry := MeasurableEquiv.curry ℕ ℕ ℝ
  have heq : transpose = curry ∘ swap ∘ uncurry := rfl
  rw [heq, ← Measure.map_map curry.measurable (swap.measurable.comp uncurry.measurable),
    ← Measure.map_map swap.measurable uncurry.measurable]
  change Measure.map curry (Measure.map swap
    (Measure.map uncurry (Measure.infinitePi fun _ ↦ Measure.infinitePi spike))) = _
  rw [Measure.infinitePi_map_curry_symm (fun _ j ↦ spike j)]
  have hswap := Measure.infinitePi_map_piCongrLeft (μ := fun p : ℕ × ℕ ↦ spike p.1)
    (Equiv.prodComm ℕ ℕ)
  change Measure.map swap (Measure.infinitePi fun p : ℕ × ℕ ↦ spike p.2) = _ at hswap
  rw [hswap]
  exact Measure.infinitePi_map_curry (fun k _ ↦ spike k)

private theorem shifted_column_law (k : ℕ) :
    HasLaw (fun (ω : Space) j ↦ value k (j+3) ω) (columnLaw k) prob := by
  have h : HasLaw (fun ω ↦ transpose ω k) (columnLaw k) prob := by
    refine ⟨(measurable_pi_lambda _ fun j ↦ value_meas k j).aemeasurable, ?_⟩
    change prob.map ((fun g : Space ↦ g k) ∘ transpose) = _
    rw [← Measure.map_map (measurable_pi_apply k) transpose_meas, transpose_map,
      Measure.infinitePi_map_eval]
  have hshift : HasLaw (fun g : Obs ↦ fun j : ℕ ↦ g (j+3)) (columnLaw k) (columnLaw k) :=
    ⟨(measurable_pi_lambda _ fun _ ↦ measurable_pi_apply _).aemeasurable,
      Measure.map_infinitePi_infinitePi_of_inj (f := fun j : ℕ ↦ j+3) (by intro a b h; dsimp at h; omega)⟩
  exact hshift.comp h

private theorem block_indep : iIndepSet (fun k ↦ (blockBad k)ᶜ) prob := by
  let B (k : ℕ) : Set Obs := {g | ∃ j < blockSize k, g (j+3) ≠ 0}
  have hB (k : ℕ) : MeasurableSet (B k) := by
    have eq (k : ℕ) : B k = ⋃ j ∈ Finset.range (blockSize k), {g : Obs | g (j+3) ≠ 0} := by
      ext g; simp [B]
    rw [eq]
    exact Finset.measurableSet_biUnion _ fun j _ ↦ (coord_meas (j+3)) (measurableSet_singleton (0 : ℝ)).compl
  have hi : iIndepFun (fun k ω ↦ transpose ω k) prob := by
    change iIndepFun (fun k ↦ (fun g : Space ↦ g k) ∘ transpose) prob
    rw [iIndepFun_iff_map_fun_eq_infinitePi_map (fun k ↦ (measurable_pi_apply k).comp transpose_meas)]
    change prob.map transpose = _
    rw [transpose_map]
    congrm Measure.infinitePi fun k ↦ ?_
    change _ = prob.map ((fun g : Space ↦ g k) ∘ transpose)
    rw [← Measure.map_map (measurable_pi_apply k) transpose_meas, transpose_map,
      Measure.infinitePi_map_eval]
  apply (iIndepSet_iff_meas_biInter (fun k ↦ (block_meas k).compl)).2
  intro s
  exact hi.measure_inter_preimage_eq_mul s (sets := fun k ↦ (B k)ᶜ) (fun k _ ↦ (hB k).compl)

private theorem block_compl (k : ℕ) :
    prob (blockBad k)ᶜ = ENNReal.ofReal ((1 - (weight k : ℝ)) ^ blockSize k) := by
  let s : Finset ℕ := Finset.range (blockSize k)
  have heq : (blockBad k)ᶜ =
      (fun (ω : Space) j ↦ value k (j+3) ω) ⁻¹' ((s : Set ℕ).pi fun _ ↦ {0}) := by
    ext ω; simp [blockBad, s, Set.mem_pi]
  have hs : MeasurableSet ((s : Set ℕ).pi fun _ ↦ ({0} : Set ℝ)) :=
    MeasurableSet.pi s.countable_toSet fun _ _ ↦ measurableSet_singleton _
  have hm := (shifted_column_law k).measure_eq
    (p := fun x ↦ x ∈ ((s : Set ℕ).pi fun _ ↦ ({0} : Set ℝ))) hs
  change prob ((fun (ω : Space) j ↦ value k (j+3) ω) ⁻¹' _) = _ at hm
  rw [heq, hm, columnLaw]
  change (Measure.infinitePi (fun _ : ℕ ↦ spike k)) ((s : Set ℕ).pi (fun _ ↦ {0})) = _
  rw [Measure.infinitePi_pi _ (fun _ _ ↦ measurableSet_singleton (0 : ℝ))]
  have hz : spike k {0} = ↑(1 - weight k) := by
    have h := (amp_pos k).ne'
    simp [spike, h]
  simp only [hz, Finset.prod_const, Finset.card_range, s, ← ENNReal.coe_pow]
  rw [← ENNReal.ofReal_coe_nnreal]
  simp [NNReal.coe_sub (weight_le_one k)]

private theorem block_mass (k : ℕ) : ENNReal.ofReal (1 / (k + 2 : ℝ)) ≤ prob (blockBad k) := by
  let q : ℝ := weight k
  let N : ℕ := blockSize k
  have hq : 0 ≤ q := by positivity
  have hq1 : q ≤ 1 := by exact_mod_cast weight_le_one k
  have hqN : (N : ℝ) * q = 1 / ((k : ℝ) + 1) := by
    change ((blockSize k : ℕ) : ℝ) * (weight k : ℝ) = _
    rw [coe_weight, blockSize]
    push_cast
    change size k * (size k * ((k : ℝ) + 1))⁻¹ = _
    field_simp [(size_pos k).ne']
  have hPow : (1 - q) ^ N ≤ (1 + (N : ℝ) * q)⁻¹ := by
    have hab : 1 - q ≤ (1 + q)⁻¹ := by
      rw [← one_div]
      apply (le_div_iff₀ (show 0 < 1+q by linarith)).2
      nlinarith [sq_nonneg q]
    calc
      _ ≤ ((1 + q)⁻¹)^N := pow_le_pow_left₀ (by linarith) hab _
      _ ≤ _ := by rw [inv_pow]; exact inv_anti₀ (by positivity) (one_add_mul_le_pow (by linarith) N)
  have heq : (1 + (N : ℝ) * q)⁻¹ = 1 - 1 / (k + 2 : ℝ) := by
    rw [hqN]
    field_simp; ring
  rw [heq] at hPow
  have hcompl := block_compl k
  have hsum : prob (blockBad k) + prob (blockBad k)ᶜ = 1 := by
    rw [← measure_union disjoint_compl_right (block_meas k).compl, Set.union_compl_self, measure_univ]
  have hsumR := congrArg ENNReal.toReal hsum
  rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), hcompl,
    ENNReal.toReal_ofReal (pow_nonneg (sub_nonneg.2 hq1) _), ENNReal.toReal_one] at hsumR
  apply (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).2
  linarith

private theorem block_compl_real_bound (k : ℕ) :
    (prob (blockBad k)ᶜ).toReal ≤ ((k : ℝ) + 1) / (k + 2) := by
  have hsum : prob (blockBad k) + prob (blockBad k)ᶜ = 1 := by
    rw [← measure_union disjoint_compl_right (block_meas k).compl, Set.union_compl_self, measure_univ]
  have hsumR := congrArg ENNReal.toReal hsum
  rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), ENNReal.toReal_one] at hsumR
  have hm := (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).1 (block_mass k)
  rw [show ((k : ℝ) + 1) / (k + 2) = 1 - 1 / (k + 2) by field_simp; ring]
  linarith

-- The probabilities of avoiding all spikes in successive blocks are bounded by a
-- telescoping product that tends to zero.
private theorem blocks_frequently : ∀ᵐ ω ∂prob, ∃ᶠ k in atTop, ω ∈ blockBad k := by
  simp only [frequently_atTop]
  refine ae_all_iff.2 fun K ↦ ae_iff.2 ?_
  let S : Set Space := {ω | ¬ ∃ k, K ≤ k ∧ ω ∈ blockBad k}
  change prob S = 0
  have hprob (n : ℕ) : (prob S).toReal ≤
      ∏ i ∈ Finset.range n, (((K + i : ℕ) : ℝ) + 1) / (((K + i : ℕ) : ℝ) + 2) := by
    have hs : S ⊆ ⋂ i ∈ Finset.range n, (blockBad (K+i))ᶜ := by
      intro ω hw
      simp only [Set.mem_iInter, Set.mem_compl_iff]
      exact fun i _ hi ↦ hw ⟨K+i, by omega, hi⟩
    have h := ENNReal.toReal_mono (measure_ne_top prob _) (measure_mono (μ := prob) hs)
    have hi := block_indep.precomp (g := fun i ↦ K+i) (by intro a b h; dsimp at h; omega)
    rw [show (⋂ i ∈ Finset.range n, (blockBad (K+i))ᶜ) =
      ⋂ i ∈ Finset.range n, ((fun k ↦ (blockBad k)ᶜ) ∘ (fun i ↦ K+i)) i from rfl,
      hi.meas_biInter, ENNReal.toReal_prod] at h
    exact h.trans (Finset.prod_le_prod (fun _ _ ↦ ENNReal.toReal_nonneg)
      (fun i _ ↦ block_compl_real_bound (K+i)))
  have telescopes (n : ℕ) :
      (∏ i ∈ Finset.range n, (((K + i : ℕ) : ℝ) + 1) / (((K + i : ℕ) : ℝ) + 2)) =
        ((K : ℝ) + 1) / ((K : ℝ) + n + 1) := by
    induction n with
    | zero => simp [div_self (show ((K : ℝ) + 1) ≠ 0 by positivity)]
    | succ n ih =>
      rw [Finset.prod_range_succ, ih]
      push_cast
      field_simp
      ring
  have hlim : Tendsto (fun n : ℕ ↦ ((K : ℝ)+1) / ((K : ℝ)+n+1)) atTop (𝓝 0) := by
    apply Filter.Tendsto.const_div_atTop
    apply tendsto_atTop_add_const_right
    exact tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop
  have hn : (prob S).toReal ≤ 0 := ge_of_tendsto hlim
    (Eventually.of_forall fun n ↦ (telescopes n) ▸ hprob n)
  exact ((ENNReal.toReal_eq_zero_iff _).1 (le_antisymm hn ENNReal.toReal_nonneg)).resolve_right
    (measure_ne_top _ _)

private def lilDenom (n : ℝ) : ℝ := Real.sqrt (2 * n * Real.log (Real.log n))

private theorem lil_log_pos {n : ℝ} (hn : 3 ≤ n) : 0 < Real.log (Real.log n) := by
  apply Real.log_pos
  exact (Real.lt_log_iff_exp_lt (by linarith)).2 (Real.exp_one_lt_three.trans_le hn)

private theorem lilDenom_pos {n : ℝ} (hn : 3 ≤ n) : 0 < lilDenom n :=
  Real.sqrt_pos.2 (mul_pos (by linarith) (lil_log_pos hn))

private theorem lilDenom_mono {n m : ℝ} (hn : 3 ≤ n) (hm : n ≤ m) :
    lilDenom n ≤ lilDenom m := by
  have hn0 : 0 < n := by linarith
  have hl : 0 < Real.log n := Real.log_pos (by linarith)
  unfold lilDenom
  apply Real.sqrt_le_sqrt
  exact mul_le_mul (mul_le_mul_of_nonneg_left hm (by norm_num))
    (Real.log_le_log hl (Real.log_le_log hn0 hm)) (lil_log_pos hn).le (by linarith)

private theorem spikes_dominate (D : ℝ) (hD : 0 < D) :
    ∀ᶠ k in atTop, 2 * D * lilDenom (4 * size k) < amp k := by
  have hroot : Tendsto root atTop atTop := by
    change Tendsto (fun k : ℕ ↦ root k) atTop atTop
    simp_rw [root_rpow]
    exact (tendsto_rpow_atTop (by norm_num)).comp
      (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  let A : ℝ := 32 * D^2
  have hA : 0 < A := by dsimp [A]; positivity
  have hLog := (isLittleO_log_rpow_atTop (r := 1/4) (by norm_num)).comp_tendsto
    (tendsto_atTop_add_const_right _ 1 (tendsto_natCast_atTop_atTop (R := ℝ)))
  have hLog2 := Asymptotics.isLittleO_iff.1 hLog (show 0 < 1 / (3*A) by positivity)
  have hconst := (tendsto_atTop.1 hroot) (3 * A * |Real.log (Real.log 4)|)
  filter_upwards [hLog2, hconst] with k hk hc
  change ‖Real.log ((k : ℝ) + 1)‖ ≤ 1 / (3 * A) * ‖((k : ℝ) + 1) ^ (1/4 : ℝ)‖ at hk
  rw [← root_rpow, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (root_pos k)] at hk
  have hsmall : A * |Real.log ((k : ℝ)+1)| ≤ root k / 3 := by
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 3)).2
    rw [one_div, inv_mul_eq_div] at hk
    have he := (le_div_iff₀ (show 0 < 3*A by positivity)).1 hk
    linarith
  have hsmall' : A * |Real.log (Real.log 4)| ≤ root k / 3 := by
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 3)).2
    linarith
  have hlogeq : Real.log (Real.log (4 * size k)) =
      Real.log ((k : ℝ) + 1) + Real.log (Real.log 4) := by
    rw [show 4 * size k = (4:ℝ)^(k+1) from by simp [size, pow_succ, mul_comm], Real.log_pow,
      Real.log_mul (by positivity) (Real.log_pos (by norm_num) |>.ne')]
    push_cast; rfl
  have hsmall'' : A * Real.log (Real.log (4 * size k)) < root k := by
    rw [hlogeq, mul_add]
    linarith [mul_le_mul_of_nonneg_left (le_abs_self (Real.log ((k : ℝ)+1))) hA.le,
      mul_le_mul_of_nonneg_left (le_abs_self (Real.log (Real.log 4))) hA.le, root_pos k]
  have hm : (3 : ℝ) ≤ 4 * size k := by
    have h : 1 ≤ size k := one_le_pow₀ (by norm_num)
    linarith
  have hs : 0 ≤ 2 * (4 * size k) * Real.log (Real.log (4 * size k)) :=
    mul_nonneg (by positivity) (lil_log_pos hm).le
  apply (sq_lt_sq₀ (mul_nonneg (by positivity) (Real.sqrt_nonneg _)) (amp_pos k).le).1
  change (2 * D * Real.sqrt (2 * (4 * size k) * Real.log (Real.log (4 * size k)))) ^ 2 < amp k ^ 2
  rw [amp_sq, mul_pow, Real.sq_sqrt hs]
  have hj := mul_lt_mul_of_pos_left hsmall'' (size_pos k)
  dsimp [A] at hj
  linarith

-- A bound on partial sums would bound each individual increment by two such sums.
private theorem too_large (ω : Space) (hsupport : ∀ k j,
    value k j ω = amp k ∨ value k j ω = -amp k ∨ value k j ω = 0)
    (hfreq : ∃ᶠ k in atTop, ω ∈ blockBad k) :
    ¬ ∃ C : ℝ, ∀ n : ℕ, 3 ≤ n → ∀ k, |psum k n ω| / lilDenom n ≤ C := by
  rintro ⟨C, hC⟩
  let D := |C| + 1
  have hD : 0 < D := by dsimp [D]; positivity
  have hCD : C ≤ D := by dsimp [D]; linarith [le_abs_self C]
  obtain ⟨k, hk, hg⟩ := (hfreq.and_eventually (spikes_dominate D hD)).exists
  obtain ⟨j, hj, hv⟩ := hk
  let n := j + 3
  have hn : 3 ≤ n := by dsimp [n]; omega
  have hn1 : 3 ≤ n + 1 := by omega
  have hsz : 1 ≤ blockSize k := by unfold blockSize; exact one_le_pow₀ (by decide)
  have hnsize : n+1 ≤ 4 * blockSize k := by dsimp [n]; omega
  have hnmax : ((n + 1 : ℕ) : ℝ) ≤ 4 * size k := by
    unfold size; exact_mod_cast hnsize
  have hnR : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hn1R : (3 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast hn1
  have hb (r : ℕ) (hr : 3 ≤ r) (hrmax : (r : ℝ) ≤ 4 * size k) :
      |psum k r ω| ≤ D * lilDenom (4 * size k) := by
    have hrR : (3 : ℝ) ≤ r := by exact_mod_cast hr
    calc
      _ ≤ C * lilDenom r := (div_le_iff₀ (lilDenom_pos hrR)).1 (hC r hr k)
      _ ≤ D * lilDenom r := mul_le_mul_of_nonneg_right hCD (lilDenom_pos hrR).le
      _ ≤ _ := mul_le_mul_of_nonneg_left (lilDenom_mono hrR hrmax) hD.le
  have he : value k n ω = psum k (n+1) ω - psum k n ω := by
    simp [psum, Finset.sum_range_succ]
  have htotal : |value k n ω| ≤ 2 * D * lilDenom (4 * size k) := by
    rw [he, sub_eq_add_neg]
    have ht := abs_add_le (psum k (n+1) ω) (-psum k n ω)
    rw [abs_neg] at ht
    have hbn := hb n hn (le_trans (by exact_mod_cast Nat.le_succ n) hnmax)
    have hbn1 := hb (n+1) hn1 hnmax
    linarith
  rcases hsupport k n with heq | heq | heq
  · rw [heq, abs_of_pos (amp_pos k)] at htotal
    exact hg.not_ge htotal
  · rw [heq, abs_neg, abs_of_pos (amp_pos k)] at htotal
    exact hg.not_ge htotal
  · exact hv heq

private theorem empirical_eq (n : ℕ) (ω : Space) (k : ℕ) :
    empiricalSum law coord row n ω k = psum k n ω := by
  simp only [empiricalSum, coord_mean, sub_zero]
  rfl

private theorem counterexample : ¬ (type_of% @main) := by
  intro h
  have hD : IsDonsker prob (empiricalSum law coord row) := by
    unfold IsDonsker
    simp_rw [empirical_eq]
    exact ⟨genuine_tight, Measure.infinitePi (fun k ↦ gaussianReal 0 (v k).toNNReal),
      inferInstance, fun s a ↦ ⟨finvar s a, gaussian_combo s a, finite_laws s a⟩⟩
  have result := h law prob coord row coord_integrable row_indep row_law hD
  simp_rw [empirical_eq] at result
  have hsup : ∀ᵐ ω ∂prob, ∀ k j,
      value k j ω = amp k ∨ value k j ω = -amp k ∨ value k j ω = 0 :=
    ae_all_iff.2 fun k ↦ ae_all_iff.2 (value_support k)
  have hfalse : ∀ᵐ ω ∂prob, False := by
    filter_upwards [result, hsup, blocks_frequently] with ω hω hs hf
    exact too_large ω hs hf hω
  exact (IsProbabilityMeasure.ne_zero (μ := prob)) (by simpa using hfalse)

end

end OMA.S_mo_402829

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_402829.main) :=
  OMA.S_mo_402829.counterexample
