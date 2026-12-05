import OMAStatements.S_mo_512309
import Mathlib

noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace JumpVolumeProof

private def bits : ℕ → ℕ
  | 0 => 0
  | n+1 => bits n + (n+2) * (bits n+1)
private def step (n : ℕ) := (n+2) * (bits n+1)
private lemma bits_succ (n : ℕ) : bits (n+1) = bits n + step n := rfl
private lemma step_pos (n : ℕ) : 0 < step n := by unfold step; positivity
private lemma bits_ge (n : ℕ) : n ≤ bits n := by
  induction n with
  | zero => simp [bits]
  | succ k ih => rw [bits_succ]; have := step_pos k; omega

private abbrev Letter (n : ℕ) := Fin (2 ^ step n)
private abbrev X := (n : ℕ) → Letter n
local instance : MetricSpace X := PiNat.metricSpace
private def coin (n : ℕ) : Measure (Letter n) := (PMF.uniformOfFintype _).toMeasure
local instance (n : ℕ) : IsProbabilityMeasure (coin n) := by unfold coin; infer_instance
private def μ : Measure X := Measure.infinitePi coin
local instance : IsProbabilityMeasure μ := by unfold μ; infer_instance

private def mass (n : ℕ) : ℝ := (2:ℝ) ^ (-(bits n : ℝ))

private lemma cylinder_meas (x : X) (n : ℕ) : MeasurableSet (PiNat.cylinder x n) := by
  rw [PiNat.cylinder_eq_pi]
  exact .pi (Finset.finite_toSet _).countable fun _ _ => measurableSet_singleton _

private lemma cylinder_mass (x : X) (n : ℕ) :
    μ (PiNat.cylinder x n) = ENNReal.ofReal (mass n) := by
  classical
  have coin_val (i : ℕ) : coin i {x i} = ENNReal.ofReal ((2:ℝ)^(-(step i : ℝ))) := by
    rw [coin, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), PMF.uniformOfFintype_apply]
    simp [Letter, Real.rpow_neg (by norm_num : (0:ℝ)≤2), ENNReal.ofReal_inv_of_pos,
      ENNReal.ofReal_pow (by norm_num : (0:ℝ)≤2)]
  rw [PiNat.cylinder_eq_pi, μ, Measure.infinitePi_pi _ (fun _ _ => measurableSet_singleton _)]
  simp only [coin_val]
  induction n with
  | zero => simp [mass, bits]
  | succ n ih =>
    rw [Finset.prod_range_succ,ih,← ENNReal.ofReal_mul (by unfold mass; positivity)]
    congr 1
    simp only [mass,bits_succ,Nat.cast_add,neg_add,Real.rpow_add (by norm_num : (0:ℝ)<2)]

private lemma ball_eq (x : X) (n : ℕ) :
    Metric.ball x ((1/2:ℝ)^n) = PiNat.cylinder x (n+1) := by
  ext y
  constructor
  · intro h i hi
    exact PiNat.apply_eq_of_dist_lt h (by omega)
  · intro h
    have hc := PiNat.mem_cylinder_iff_dist_le.mp h
    exact lt_of_le_of_lt hc (pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) (Nat.lt_succ_self n))

private def shell (x : X) (n : ℕ) := PiNat.cylinder x n \ PiNat.cylinder x (n+1)

private lemma shell_meas (x : X) (n : ℕ) : MeasurableSet (shell x n) :=
  (cylinder_meas x n).diff (cylinder_meas x (n+1))

private lemma shell_mass (x : X) (n : ℕ) :
    μ (shell x n) = ENNReal.ofReal (mass n - mass (n+1)) := by
  rw [shell,measure_sdiff (PiNat.cylinder_anti _ (by omega)) (cylinder_meas _ _).nullMeasurableSet
    (measure_ne_top _ _),cylinder_mass,cylinder_mass, ENNReal.ofReal_sub _ (by unfold mass; positivity)]

private lemma shell_element {x y : X} {n : ℕ} (hy : y ∈ shell x n) :
    x ≠ y ∧ dist x y = (1/2:ℝ)^n := by
  obtain ⟨hy,hy'⟩ := hy
  have hxy : x ≠ y := by rintro rfl; exact hy' (PiNat.self_mem_cylinder _ _)
  have h1 := (PiNat.mem_cylinder_iff_le_firstDiff hxy.symm n).mp hy
  have h2 : ¬ n+1 ≤ PiNat.firstDiff y x :=
    fun h => hy' ((PiNat.mem_cylinder_iff_le_firstDiff hxy.symm (n+1)).mpr h)
  have hk : PiNat.firstDiff y x = n := by omega
  exact ⟨hxy, by rw [dist_comm]; exact (PiNat.dist_eq_of_ne hxy.symm).trans (by rw [hk])⟩

private lemma atomic (x : X) : μ {x} = 0 := by
  have hm (n : ℕ) : mass n ≤ (1/2:ℝ)^n := by
    calc
      _ ≤ (2:ℝ)^(-(n:ℝ)) := by
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        exact neg_le_neg (by exact_mod_cast bits_ge n)
      _ = _ := by simp [Real.rpow_neg (by norm_num : (0:ℝ)≤2),one_div]
  have hu (n : ℕ) : μ {x} ≤ ENNReal.ofReal ((1/2:ℝ)^n) := by
    calc
      _ ≤ μ (PiNat.cylinder x n) := measure_mono (Set.singleton_subset_iff.mpr (PiNat.self_mem_cylinder x n))
      _ = _ := cylinder_mass x n
      _ ≤ _ := ENNReal.ofReal_le_ofReal (hm n)
  apply le_antisymm _ bot_le
  have lim : Tendsto (fun n : ℕ => ENNReal.ofReal ((1/2:ℝ)^n)) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num))
  exact ge_of_tendsto lim (Filter.Eventually.of_forall hu)

local instance : NullSingletonClass μ := ⟨atomic⟩

private lemma half_mass (n : ℕ) : mass n / 2 ≤ mass n - mass (n+1) := by
  have hs : (2:ℝ)^(-(step n:ℝ)) ≤ 1/2 := by
    calc
      _ ≤ (2:ℝ)^(-1:ℝ) := by
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        have h : 1 ≤ step n := step_pos n
        exact neg_le_neg (by exact_mod_cast h)
      _ = _ := by norm_num
  have hp : 0 ≤ mass n := by unfold mass; positivity
  have h : mass (n+1) = mass n * (2:ℝ)^(-(step n:ℝ)) := by
    simp [mass,bits_succ,Real.rpow_add (by norm_num : (0:ℝ)<2),mul_comm]
  rw [h]
  nlinarith [mul_le_mul_of_nonneg_left hs hp]

open OMA.S_mo_512309

private lemma kernel_shell (q : ℝ) (x : X) (n : ℕ) {y : X} (hy : y ∈ shell x n) :
    kernel μ q x y = ENNReal.ofReal ((2:ℝ) ^ ((bits (n+1):ℝ)*q)) := by
  obtain ⟨hne,hd⟩ := shell_element hy
  rw [kernel,if_neg hne,hd,ball_eq,cylinder_mass,ENNReal.ofReal_rpow_of_pos (by unfold mass; positivity)]
  simp only [mass,← Real.rpow_mul (by norm_num : (0:ℝ)≤2),neg_mul_neg]

private lemma lower (q : ℝ) (x : X) (n : ℕ) :
    ENNReal.ofReal ((2:ℝ)^((bits (n+1):ℝ)*q - bits n - 1)) ≤ ∫⁻ y, kernel μ q x y ∂μ := by
  let k := (2:ℝ)^((bits (n+1):ℝ)*q)
  have hk : 0 ≤ k := by dsimp [k]; positivity
  calc
    _ = ENNReal.ofReal (k * (mass n / 2)) := by
      congr 1
      simp [k,mass,sub_eq_add_neg,Real.rpow_add (by norm_num : (0:ℝ)<2)]
      ring
    _ ≤ ENNReal.ofReal (k * (mass n - mass (n+1))) :=
      ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (half_mass n) hk)
    _ = ∫⁻ y in shell x n, (ENNReal.ofReal k) ∂μ := by
      rw [setLIntegral_const, shell_mass, ENNReal.ofReal_mul hk]
    _ = ∫⁻ y in shell x n, kernel μ q x y ∂μ := by
      apply setLIntegral_congr_fun (shell_meas x n)
      intro y hy; exact (kernel_shell q x n hy).symm
    _ ≤ _ := setLIntegral_le_lintegral _ _

private lemma infinite_row (q : ℝ) (hq : 0 < q) (x : X) :
    (∫⁻ y, kernel μ q x y ∂μ) = ⊤ := by
  apply ENNReal.eq_top_of_forall_nnreal_le
  intro M
  obtain ⟨n, hn⟩ := exists_nat_gt ((M:ℝ)+2/q)
  have hM : (M:ℝ) ≤ n := by linarith [show 0 < 2/q by positivity]
  have hq' : 2 ≤ (n:ℝ)*q := by
    have h : 2/q < (n:ℝ) := by linarith [M.coe_nonneg]
    linarith [(div_lt_iff₀ hq).mp h]
  have hge : (n:ℝ) ≤ bits n := by exact_mod_cast bits_ge n
  have exp_bound : (n:ℝ) ≤ (bits (n+1):ℝ)*q - bits n - 1 := by
    simp only [bits_succ,step,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
    have hbit : 0 ≤ (bits n:ℝ) := Nat.cast_nonneg _
    nlinarith [mul_le_mul_of_nonneg_right hq' (add_nonneg hbit (by norm_num : (0:ℝ)≤1)),
      mul_nonneg hbit hq.le]
  calc
    (M:ℝ≥0∞) = ENNReal.ofReal (M:ℝ) := by simp
    _ ≤ ENNReal.ofReal ((2:ℝ)^(n:ℝ)) := by
      apply ENNReal.ofReal_le_ofReal
      rw [Real.rpow_natCast]
      exact hM.trans (by exact_mod_cast Nat.le_of_lt (Nat.lt_two_pow_self (n := n)))
    _ ≤ _ := ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_le (by norm_num) exp_bound)
    _ ≤ _ := lower q x n

/-- Without an upper bound on the branching, every positive exponent can fail
on a single compact atomless metric probability space. -/
theorem disproves_all_exponents : ∀ q : ℝ, 0 < q → (∫⁻ x, ∫⁻ y, kernel μ q x y ∂μ ∂μ) = ⊤ := by
  intro q hq
  simp [infinite_row q hq]

/-- At a support point with arbitrarily small positive ball masses, exponent
one and every larger exponent already give infinite row mass in any space. -/
theorem critical_row {Y : Type} [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (m : Measure Y) [IsProbabilityMeasure m] [NullSingletonClass m] (x : Y)
    (hsmall : ∀ δ : ℝ≥0∞, 0 < δ → ∃ r : ℝ, 0 < m (Metric.ball x r) ∧ m (Metric.ball x r) < δ)
    (q : ℝ) (hq : 1 ≤ q) : (∫⁻ y, kernel m q x y ∂m) = ⊤ := by
  by_contra hfin
  obtain ⟨δ,hδ,hac⟩ := exists_pos_setLIntegral_lt_of_measure_lt hfin (one_ne_zero : (1:ℝ≥0∞) ≠ 0)
  obtain ⟨r,hr,hlt⟩ := hsmall δ hδ
  let S := Metric.ball x r
  have hle : 1 ≤ ∫⁻ y in S, kernel m q x y ∂m := by
    calc
      1 = (m S)⁻¹ * m S := (ENNReal.inv_mul_cancel hr.ne' (measure_ne_top _ _)).symm
      _ = ∫⁻ _ in S, (m S)⁻¹ ∂m := (setLIntegral_const _ _).symm
      _ ≤ _ := by
        apply lintegral_mono_ae
        rw [ae_restrict_iff' Metric.isOpen_ball.measurableSet]
        filter_upwards [m.ae_ne x] with y hne hy
        have sub : Metric.ball x (dist x y) ⊆ S := Metric.ball_subset_ball (by
          rw [dist_comm]; exact (Metric.mem_ball.mp hy).le)
        have hprob : m (Metric.ball x (dist x y)) ≤ 1 := prob_le_one
        rw [kernel,if_neg hne.symm]
        calc
          _ ≤ (m (Metric.ball x (dist x y)))⁻¹ := ENNReal.inv_le_inv.mpr (measure_mono sub)
          _ = (m (Metric.ball x (dist x y)))^(-1:ℝ) := (ENNReal.rpow_neg_one _).symm
          _ ≤ _ := ENNReal.rpow_le_rpow_of_exponent_ge hprob (by linarith)
  exact (not_lt_of_ge hle) (hac S hlt)

/-- An increasing reparametrization of the distance leaves all open balls
evaluated at interpoint distances, hence the jump kernel, exactly unchanged. -/
theorem rank_kernel_invariance {Y : Type} [MeasurableSpace Y]
    (d₁ d₂ : MetricSpace Y) (m : Measure Y) (q : ℝ) (φ : ℝ → ℝ) (hφ : StrictMono φ)
    (hd : ∀ u v, @dist Y d₂.toDist u v = φ (@dist Y d₁.toDist u v)) (x y : Y) :
    @kernel Y d₁ _ m q x y = @kernel Y d₂ _ m q x y := by
  classical
  unfold kernel
  split_ifs
  · rfl
  · congr 2
    ext z
    change @dist Y d₁.toDist z x < @dist Y d₁.toDist x y ↔
      @dist Y d₂.toDist z x < @dist Y d₂.toDist x y
    rw [hd,hd]
    exact hφ.lt_iff_lt.symm

private theorem no_uniform_exponent : ¬ (type_of% @OMA.S_mo_512309.main) := by
  rintro ⟨q,hq,h⟩
  have claim := h X μ
  rw [disproves_all_exponents q hq] at claim
  exact lt_irrefl _ claim
end JumpVolumeProof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_512309.main) :=
  JumpVolumeProof.no_uniform_exponent
