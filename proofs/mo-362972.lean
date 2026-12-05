import OMAStatements.S_mo_362972
import Mathlib

/-!
The square-root data on zero and the nodes `4⁻ᵏ` have uniformly bounded
one-half Hölder norm. The sum of the increments from zero, weighted by `2ᵏ`,
equals the number of scales. The corresponding Fourier kernel has squared
weighted integral bounded linearly in that number.
-/

open MeasureTheory Set
open scoped BigOperators

namespace OMA.Mo362972

noncomputable section

private abbrev E := EuclideanSpace ℝ (Fin 1)

private def coord : ℝ ≃ₗᵢ[ℝ] E :=
  (OrthonormalBasis.singleton (Fin 1) ℝ).repr

private def scale (k : ℕ) : ℝ := 2 ^ k

private lemma scale_pos (k : ℕ) : 0 < scale k := by
  unfold scale
  positivity

private lemma one_le_scale (k : ℕ) : 1 ≤ scale k :=
  one_le_pow₀ (by norm_num) (n := k)

private lemma scale_succ (k : ℕ) : scale (k + 1) = 2 * scale k := by
  simp [scale, pow_succ, mul_comm]

private def node (k : ℕ) : ℝ := ((scale k)⁻¹) ^ 2

private lemma node_mem (k : ℕ) : node k ∈ Icc (0 : ℝ) 1 := by
  refine ⟨sq_nonneg _, ?_⟩
  have h := (inv_le_one₀ (scale_pos k)).2 (one_le_scale k)
  simpa [node] using pow_le_pow_left₀ (inv_nonneg.mpr (scale_pos k).le) h 2

private lemma sqrt_node (k : ℕ) : Real.sqrt (node k) = (scale k)⁻¹ := by
  rw [node, Real.sqrt_sq (by positivity [scale_pos k])]

private def data (x : E) : ℝ := Real.sqrt (coord.symm x)

private def nodes (N : ℕ) : Finset E :=
  insert (coord 0) ((Finset.range N).image (fun k => coord (node k)))

private lemma mem_nodes (N : ℕ) {y : E} (hy : y ∈ nodes N) :
    coord.symm y ∈ Icc (0 : ℝ) 1 := by
  classical
  rcases Finset.mem_insert.mp hy with rfl | hy
  · simp
  · rcases Finset.mem_image.mp hy with ⟨k, _, rfl⟩
    simpa using node_mem k

private lemma sqrt_holder {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |Real.sqrt x - Real.sqrt y| ≤ Real.sqrt |x - y| := by
  wlog h : y ≤ x generalizing x y
  · rw [abs_sub_comm (Real.sqrt x), abs_sub_comm x]
    exact this hy hx (le_of_not_ge h)
  rw [abs_of_nonneg (sub_nonneg.mpr (Real.sqrt_le_sqrt h)),
    abs_of_nonneg (sub_nonneg.mpr h)]
  have hm := Real.sqrt_le_sqrt h
  apply (Real.le_sqrt (sub_nonneg.mpr hm) (sub_nonneg.mpr h)).2
  have hp := mul_nonneg (Real.sqrt_nonneg y) (sub_nonneg.mpr hm)
  nlinarith [Real.sq_sqrt hx, Real.sq_sqrt hy]

private lemma holder_nodes (N : ℕ) :
    OMA.S_mo_362972.HolderNormLe (1 / 2) (nodes N) data 2 := by
  refine ⟨1, 1, by norm_num, by norm_num, by norm_num, ?_, ?_⟩
  · intro y hy
    rw [data, abs_of_nonneg (Real.sqrt_nonneg _)]
    simpa using Real.sqrt_le_sqrt (mem_nodes N hy).2
  · intro y hy z hz hne
    rw [← Real.sqrt_eq_rpow]
    apply (div_le_iff₀ (Real.sqrt_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne)))).2
    rw [one_mul, ← coord.symm.norm_map (y - z), map_sub, Real.norm_eq_abs]
    exact sqrt_holder (mem_nodes N hy).1 (mem_nodes N hz).1

private def amplitude (k : ℕ) (t : ℝ) : ℝ :=
  min (scale k) (t / scale k)

private lemma amplitude_nonneg (k : ℕ) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ amplitude k t :=
  le_min (scale_pos k).le (div_nonneg ht (scale_pos k).le)

private lemma amplitude_zero (t : ℝ) : amplitude 0 t = min 1 t := by
  simp [amplitude, scale]

private lemma amplitude_succ (k : ℕ) (t : ℝ) : amplitude (k + 1) t = 2 * amplitude k (t / 4) := by
  rw [amplitude, amplitude, scale_succ, mul_min_of_nonneg _ _ (by norm_num)]
  congr 1
  field_simp
  ring

private lemma sum_amplitude_succ (N : ℕ) (t : ℝ) :
    (∑ k ∈ Finset.range (N + 1), amplitude k t) =
      min 1 t + 2 * ∑ k ∈ Finset.range N, amplitude k (t / 4) := by
  rw [Finset.sum_range_succ', Finset.mul_sum]
  simp only [amplitude_succ, amplitude_zero, add_comm]

private lemma sum_amplitude_le_of_nonneg (N : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    (∑ k ∈ Finset.range N, amplitude k t) ≤ 2 * t := by
  induction N generalizing t with
  | zero => simp [ht]
  | succ N ih =>
    rw [sum_amplitude_succ]
    have h := ih (t := t / 4) (by positivity)
    linarith [min_le_right (1 : ℝ) t]

/-- At each frequency the geometric increase and decrease bound the entire sum
by a constant times one of its terms. -/
private lemma sum_amplitude_le_term (N : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    ∃ k < N + 1, (∑ i ∈ Finset.range (N + 1), amplitude i t) ≤ 6 * amplitude k t - min 1 t := by
  induction N generalizing t with
  | zero =>
    refine ⟨0, by omega, ?_⟩
    simp only [Nat.zero_add, Finset.range_one, Finset.sum_singleton, amplitude_zero]
    linarith [le_min (by norm_num : (0 : ℝ) ≤ 1) ht]
  | succ N ih =>
    by_cases h : t ≤ 1
    · refine ⟨0, by omega, ?_⟩
      rw [amplitude_zero, min_eq_right h]
      linarith [sum_amplitude_le_of_nonneg (N + 1 + 1) ht]
    · have h1 : min 1 t = 1 := min_eq_left (le_of_not_ge h)
      by_cases h4 : t ≤ 4
      · refine ⟨0, by omega, ?_⟩
        rw [sum_amplitude_succ, amplitude_zero, h1]
        have hsum := sum_amplitude_le_of_nonneg (N + 1) (t := t / 4) (by positivity)
        linarith
      · rcases ih (t := t / 4) (by positivity) with ⟨k, hk, hsum⟩
        refine ⟨k + 1, by omega, ?_⟩
        rw [min_eq_left (by linarith : 1 ≤ t / 4)] at hsum
        rw [sum_amplitude_succ, amplitude_succ, h1]
        linarith

private lemma sum_amplitude_sq_le (N : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    (∑ i ∈ Finset.range N, amplitude i t) ^ 2 ≤ 36 * ∑ i ∈ Finset.range N, amplitude i t ^ 2 := by
  cases N with
  | zero => simp
  | succ N =>
    obtain ⟨k, hk, h⟩ := sum_amplitude_le_term N ht
    have ha : 0 ≤ min 1 t := le_min (by norm_num) ht
    have hsum : 0 ≤ ∑ i ∈ Finset.range (N + 1), amplitude i t :=
      Finset.sum_nonneg fun i _ => amplitude_nonneg i ht
    have hsq := pow_le_pow_left₀ hsum (show (∑ i ∈ Finset.range (N + 1), amplitude i t) ≤
      6 * amplitude k t by linarith) 2
    have hterm : amplitude k t ^ 2 ≤ ∑ i ∈ Finset.range (N + 1), amplitude i t ^ 2 :=
      Finset.single_le_sum (f := fun i => amplitude i t ^ 2) (fun i _ => sq_nonneg _)
        (Finset.mem_range.mpr hk)
    nlinarith

private def character (x t : ℝ) : ℂ :=
  Complex.exp (Complex.I * ((2 * Real.pi * x * t : ℝ) : ℂ))

private lemma norm_character (x t : ℝ) : ‖character x t‖ = 1 :=
  Complex.norm_exp_I_mul_ofReal _

private lemma continuous_character (x : ℝ) : Continuous (character x) := by
  unfold character
  fun_prop

private def kernel (N : ℕ) (t : ℝ) : ℂ :=
  ∑ k ∈ Finset.range N, (scale k : ℂ) * (character (node k) t - 1)

private lemma norm_kernel_term (k : ℕ) (t : ℝ) :
    ‖(scale k : ℂ) * (character (node k) t - 1)‖ ≤ 8 * amplitude k |t| := by
  have hk := scale_pos k
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hk.le, amplitude,
    mul_min_of_nonneg _ _ (by norm_num)]
  refine le_min ?_ ?_
  · have h := norm_sub_le (character (node k) t) (1 : ℂ)
    rw [norm_character, norm_one] at h
    calc
      _ ≤ scale k * (1 + 1) := mul_le_mul_of_nonneg_left h hk.le
      _ ≤ 8 * scale k := by linarith
  · have h := Real.norm_exp_I_mul_ofReal_sub_one_le (x := 2 * Real.pi * node k * t)
    have h' : ‖character (node k) t - 1‖ ≤ 2 * Real.pi * node k * |t| := by
      simpa only [character, Real.norm_eq_abs, abs_mul, abs_of_nonneg Real.pi_pos.le,
        abs_of_nonneg (node_mem k).1, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] using h
    calc
      _ ≤ scale k * (2 * Real.pi * node k * |t|) :=
        mul_le_mul_of_nonneg_left h' hk.le
      _ = (2 * Real.pi) * (|t| / scale k) := by
        unfold node
        field_simp [hk.ne']
      _ ≤ 8 * (|t| / scale k) :=
        mul_le_mul_of_nonneg_right (by linarith [Real.pi_lt_four]) (by positivity)

private def weight (t : ℝ) : ℝ := 1 + t ^ 2

private lemma weight_pos (t : ℝ) : 0 < weight t := by
  unfold weight
  positivity

private def density (b t : ℝ) : ℝ := b / (b ^ 2 + t ^ 2)

private lemma density_eq {b : ℝ} (hb : 0 < b) (t : ℝ) :
    density b t = b⁻¹ * (1 + (t / b) ^ 2)⁻¹ := by
  have hd : 0 < b ^ 2 + t ^ 2 := by positivity
  have hd' : 0 < 1 + (t / b) ^ 2 := by positivity
  unfold density
  field_simp [hb.ne', hd.ne', hd'.ne']

private lemma density_integrable {b : ℝ} (hb : 0 < b) : Integrable (density b) := by
  change Integrable (fun t => density b t)
  simp_rw [density_eq hb]
  exact (integrable_inv_one_add_sq.comp_div hb.ne').const_mul b⁻¹

private lemma integral_density {b : ℝ} (hb : 0 < b) : ∫ t : ℝ, density b t = Real.pi := by
  simp_rw [density_eq hb]
  rw [integral_const_mul,
    Measure.integral_comp_div (fun t : ℝ => (1 + t ^ 2)⁻¹),
    integral_univ_inv_one_add_sq, abs_of_pos hb, smul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ hb.ne', one_mul]

private lemma amplitude_sq_div_weight (k : ℕ) (t : ℝ) :
    amplitude k |t| ^ 2 / weight t ≤ 2 * density (scale k ^ 2) t := by
  have hk := scale_pos k
  have ha := amplitude_nonneg k (abs_nonneg t)
  have h₁ : amplitude k |t| ^ 2 ≤ scale k ^ 2 := pow_le_pow_left₀ ha (min_le_left _ _) 2
  have h₂ : amplitude k |t| ^ 2 * scale k ^ 2 ≤ t ^ 2 := by
    rw [← mul_pow, ← sq_abs t]
    exact pow_le_pow_left₀ (mul_nonneg ha hk.le)
      ((le_div_iff₀ hk).mp (min_le_right _ _)) 2
  unfold density
  rw [← mul_div_assoc, div_le_div_iff₀ (weight_pos t) (by positivity)]
  have h₃ := mul_le_mul_of_nonneg_right h₁ (sq_nonneg t)
  have h₄ := mul_le_mul_of_nonneg_right h₂ (sq_nonneg (scale k))
  unfold weight
  nlinarith [sq_nonneg (scale k)]

private def kernelEnergy (N : ℕ) (t : ℝ) : ℝ :=
  ‖kernel N t‖ ^ 2 / weight t

/-- The weighted squared Fourier kernel has an integral bounded linearly in the
number of prescribed nodes. Each scale contributes a rescaled Cauchy density. -/
private lemma kernelEnergy_le (N : ℕ) (t : ℝ) :
    kernelEnergy N t ≤ 4608 * ∑ k ∈ Finset.range N, density (scale k ^ 2) t := by
  have hsum : ‖kernel N t‖ ≤ 8 * ∑ k ∈ Finset.range N, amplitude k |t| := by
    unfold kernel
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun k _ => norm_kernel_term k t
  have hs := pow_le_pow_left₀ (norm_nonneg _) hsum 2
  have hsq := sum_amplitude_sq_le N (abs_nonneg t)
  calc
    kernelEnergy N t ≤ (2304 * ∑ k ∈ Finset.range N, amplitude k |t| ^ 2) / weight t :=
      (div_le_div_iff_of_pos_right (weight_pos t)).2 (by nlinarith)
    _ = 2304 * ∑ k ∈ Finset.range N, amplitude k |t| ^ 2 / weight t := by
      rw [mul_div_assoc, Finset.sum_div]
    _ ≤ 2304 * ∑ k ∈ Finset.range N, 2 * density (scale k ^ 2) t := by
      gcongr with k
      exact amplitude_sq_div_weight k t
    _ = _ := by rw [← Finset.mul_sum]; ring

private lemma kernelEnergy_bound (N : ℕ) :
    Integrable (kernelEnergy N) ∧ (∫ t, kernelEnergy N t) ≤ 4608 * Real.pi * N := by
  have hd (k : ℕ) : 0 < scale k ^ 2 := pow_pos (scale_pos k) _
  have hsum : Integrable (fun t => ∑ k ∈ Finset.range N, density (scale k ^ 2) t) :=
    integrable_finsetSum _ fun k _ => density_integrable (hd k)
  have hmajor := hsum.const_mul (4608 : ℝ)
  have hcont : Continuous (kernel N) := by
    unfold kernel
    exact continuous_finsetSum _ fun k _ => continuous_const.mul
      ((continuous_character _).sub continuous_const)
  have hcont' : Continuous (kernelEnergy N) := by
    unfold kernelEnergy
    exact (hcont.norm.pow 2).div (by unfold weight; fun_prop) fun t => (weight_pos t).ne'
  have hnonneg (t : ℝ) : 0 ≤ kernelEnergy N t :=
    div_nonneg (sq_nonneg _) (weight_pos t).le
  have hi := hmajor.mono' hcont'.aestronglyMeasurable
    (Filter.Eventually.of_forall fun t => by
      simpa only [Real.norm_of_nonneg (hnonneg t)] using kernelEnergy_le N t)
  refine ⟨hi, (integral_mono hi hmajor (kernelEnergy_le N)).trans_eq ?_⟩
  rw [integral_const_mul, integral_finsetSum _ (fun k _ => density_integrable (hd k))]
  simp_rw [integral_density (hd _)]
  simp [mul_comm, mul_assoc, mul_left_comm]

private lemma integrable_character_mul {v : ℝ → ℂ} (hv : Integrable v) (x : ℝ) :
    Integrable (fun t => character x t * v t) := by
  refine hv.norm.mono' ((continuous_character x).aestronglyMeasurable.mul
    hv.aestronglyMeasurable) (Filter.Eventually.of_forall fun t => ?_)
  rw [norm_mul, norm_character, one_mul]

private lemma kernel_integral {v : ℝ → ℂ} (hv : Integrable v) (N : ℕ)
    (hzero : (∫ t, v t) = 0)
    (hnodes : ∀ k ∈ Finset.range N, (∫ t, character (node k) t * v t) = ↑((scale k)⁻¹)) :
    (∫ t, kernel N t * v t) = (N : ℂ) ∧ Integrable (fun t => kernel N t * v t) := by
  have hint (k : ℕ) :
      Integrable (fun t => (scale k : ℂ) * (character (node k) t - 1) * v t) := by
    simp_rw [mul_assoc, sub_mul, one_mul]
    exact ((integrable_character_mul hv (node k)).sub hv).const_mul _
  have heq (k : ℕ) (hk : k ∈ Finset.range N) :
      (∫ t, (scale k : ℂ) * (character (node k) t - 1) * v t) = 1 := by
    simp_rw [mul_assoc, sub_mul, one_mul]
    rw [integral_const_mul, integral_sub (integrable_character_mul hv _) hv, hnodes k hk,
      hzero, sub_zero, Complex.ofReal_inv, mul_inv_cancel₀]
    simpa using (scale_pos k).ne'
  simp_rw [kernel, Finset.sum_mul]
  refine ⟨?_, integrable_finsetSum _ (fun k _ => hint k)⟩
  rw [integral_finsetSum _ (fun k _ => hint k)]
  calc
    _ = ∑ _k ∈ Finset.range N, (1 : ℂ) := Finset.sum_congr rfl heq
    _ = _ := by simp

private lemma energy_lower_bound (N : ℕ) (C : ℝ) (u : E → ℝ)
    (hinter : ∀ y ∈ nodes N, u y = data y)
    (hs : OMA.S_mo_362972.HasSobolevNormLe 1 C u) :
    (N : ℝ) ≤ (4608 * Real.pi + 1) * C ^ 2 := by
  obtain ⟨uhat, hmeas, hint, hbound, hu⟩ := hs
  let v : ℝ → ℂ := uhat ∘ coord
  have hm : AEStronglyMeasurable v volume := hmeas.comp_measurePreserving coord.measurePreserving
  have henergy : Integrable (fun t => weight t * ‖v t‖ ^ 2) := by
    have hcomp := (integrable_comp coord _).2 hint
    change Integrable (fun t : ℝ =>
      (1 + ‖coord t‖ ^ 2) ^ (1 : ℝ) * ‖uhat (coord t)‖ ^ 2) at hcomp
    simpa only [Function.comp_apply, Real.rpow_one, coord.norm_map, Real.norm_eq_abs, sq_abs,
      weight, v] using hcomp
  have henergyBound : (∫ t, weight t * ‖v t‖ ^ 2) ≤ C ^ 2 := by
    rw [← integral_comp coord] at hbound
    simpa only [Real.rpow_one, coord.norm_map, Real.norm_eq_abs, sq_abs, weight, v,
      Function.comp_apply] using hbound
  have hrepr (x : ℝ) : (u (coord x) : ℂ) = ∫ t, character x t * v t := by
    rw [hu, ← integral_comp coord]
    congr 1
    funext t
    rw [coord.inner_map_map, Real.inner_apply]
    unfold character v
    push_cast
    congr 2
    ring
  have hv : Integrable v := by
    have hi : Integrable (fun t => (weight t)⁻¹) := integrable_inv_one_add_sq
    refine ((henergy.add hi).div_const 2).mono' hm (Filter.Eventually.of_forall fun t => ?_)
    change ‖v t‖ ≤ (weight t * ‖v t‖ ^ 2 + (weight t)⁻¹) / 2
    have hy := two_mul_le_add_mul_sq (a := ‖v t‖) (b := (1 : ℝ)) (weight_pos t)
    simp only [mul_one, one_pow] at hy
    linarith
  have hz : u (coord 0) = 0 := by
    rw [hinter _ (Finset.mem_insert_self _ _), data, coord.symm_apply_apply, Real.sqrt_zero]
  have hzero : (∫ t, v t) = 0 := by
    have h₀ := hrepr 0
    rw [hz] at h₀
    simpa [character] using h₀.symm
  have hnodes (k : ℕ) (hk : k ∈ Finset.range N) :
      (∫ t, character (node k) t * v t) = ↑((scale k)⁻¹) := by
    have hy : coord (node k) ∈ nodes N :=
      Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hk)
    rw [← hrepr, hinter _ hy, data, coord.symm_apply_apply, sqrt_node]
  obtain ⟨hK, hKi⟩ := kernel_integral hv N hzero hnodes
  have hnorm := norm_integral_le_integral_norm (μ := volume) (fun t => kernel N t * v t)
  rw [hK, Complex.norm_natCast] at hnorm
  obtain ⟨hMass, hMassBound⟩ := kernelEnergy_bound N
  let q : ℝ := 4608 * Real.pi + 1
  have hq : 0 < q := by dsimp [q]; positivity
  have hmajor (t : ℝ) :
      2 * ‖kernel N t * v t‖ ≤ q * (weight t * ‖v t‖ ^ 2) + kernelEnergy N t / q := by
    calc
      2 * ‖kernel N t * v t‖ = 2 * ‖v t‖ * ‖kernel N t‖ := by rw [norm_mul]; ring
      _ ≤ (q * weight t) * ‖v t‖ ^ 2 + (q * weight t)⁻¹ * ‖kernel N t‖ ^ 2 :=
        two_mul_le_add_mul_sq (mul_pos hq (weight_pos t))
      _ = _ := by
        rw [kernelEnergy, div_div, mul_comm (weight t) q, div_eq_mul_inv]
        ring
  have hle := integral_mono (hKi.norm.const_mul (2 : ℝ))
    ((henergy.const_mul q).add (hMass.div_const q)) hmajor
  rw [integral_const_mul, integral_add' (henergy.const_mul q) (hMass.div_const q),
    integral_const_mul, integral_div] at hle
  have h₁ := mul_le_mul_of_nonneg_left henergyBound hq.le
  have h₂ : (∫ t, kernelEnergy N t) / q ≤ (N : ℝ) := (div_le_iff₀ hq).2
    (by dsimp [q]; nlinarith [Nat.cast_nonneg (α := ℝ) N])
  change (N : ℝ) ≤ q * C ^ 2
  linarith

end

end OMA.Mo362972

open OMA.Mo362972 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_362972.main) := by
  intro h
  let Ω : Set E := coord '' Ioo (-1 : ℝ) 2
  have hΩopen : IsOpen Ω := coord.toHomeomorph.isOpenMap _ isOpen_Ioo
  have hΩconn : IsConnected Ω := (isConnected_Ioo (by norm_num : (-1 : ℝ) < 2)).image
    coord coord.continuous.continuousOn
  have hΩbdd : Bornology.IsBounded Ω :=
    coord.isometry.lipschitz.isBounded_image (Metric.isBounded_Ioo (-1 : ℝ) 2)
  obtain ⟨C, _, hC⟩ := h 1 (by norm_num) (1 / 2) (by norm_num) (by norm_num)
    Ω hΩopen hΩconn hΩbdd 2 (by norm_num)
  obtain ⟨N, hN⟩ := exists_nat_gt ((4608 * Real.pi + 1) * C ^ 2)
  have hsub : (↑(nodes N) : Set E) ⊆ Ω := by
    intro y hy
    have hmem := mem_nodes N (Finset.mem_coe.mp hy)
    exact ⟨coord.symm y, ⟨by linarith [hmem.1], by linarith [hmem.2]⟩, coord.apply_symm_apply y⟩
  obtain ⟨u, hu, hs⟩ := hC (nodes N) hsub data (holder_nodes N)
  have hs' : OMA.S_mo_362972.HasSobolevNormLe 1 C u := by norm_num at hs ⊢; exact hs
  exact (not_lt_of_ge (energy_lower_bound N C u hu hs')) hN
