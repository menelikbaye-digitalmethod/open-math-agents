import OMAStatements.S_mo_132243

namespace OMA.P_mo_132243

open OMA.S_mo_132243 MeasureTheory Filter Topology Set
open scoped ENNReal

/-- Auxiliary telescoping sum `∑' k, 1 / (k + 2)^2 ≤ 1` and its summability. -/
private lemma q1 :
    HasSum (fun k : ℕ => 1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2)) 1 := by
  have hnn : ∀ k : ℕ, 0 ≤ 1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2) := by
    intro k
    have h1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have h2 : (k : ℝ) + 1 ≤ (k : ℝ) + 2 := by linarith
    have hle : 1 / ((k : ℝ) + 2) ≤ 1 / ((k : ℝ) + 1) := one_div_le_one_div_of_le h1 h2
    linarith
  rw [hasSum_iff_tendsto_nat_of_nonneg hnn]
  have hsum : ∀ n : ℕ,
      ∑ k ∈ Finset.range n, (1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2)) =
        1 - 1 / ((n : ℝ) + 1) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
        rw [Finset.sum_range_succ, ih]
        push_cast
        ring
  simp_rw [hsum]
  have ht : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (nhds 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  simpa using tendsto_const_nhds.sub ht

private lemma q2 (k : ℕ) :
    1 / ((k : ℝ) + 2) ^ 2 ≤ 1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2) := by
  have h1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have h2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
  have hdiff : 1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2) =
      1 / (((k : ℝ) + 1) * ((k : ℝ) + 2)) := by
    field_simp
    ring
  rw [hdiff]
  refine one_div_le_one_div_of_le (mul_pos h1 h2) ?_
  nlinarith

private lemma q3 :
    Summable (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 2) ^ 2) :=
  Summable.of_nonneg_of_le (fun _ => by positivity) q2
    q1.summable

private lemma q4 :
    ∑' k : ℕ, (1 : ℝ) / ((k : ℝ) + 2) ^ 2 ≤ 1 := by
  calc ∑' k : ℕ, (1 : ℝ) / ((k : ℝ) + 2) ^ 2
      ≤ ∑' k : ℕ, (1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2)) :=
        q3.tsum_le_tsum q2
          q1.summable
    _ = 1 := q1.tsum_eq

/-- Normalized Fejér-type exponential sum `N⁻¹ ∑_{j < N} exp(i j w)`. -/
private noncomputable def q5 (N : ℕ) (w : ℂ) : ℂ :=
  ((N : ℂ))⁻¹ * ∑ j ∈ Finset.range N, Complex.exp (Complex.I * (j : ℂ) * w)

/-- Individual entire building block centered at `x k` with frequency scale `N k`. -/
private noncomputable def q6 (N x : ℕ → ℕ) (k : ℕ) (z : ℂ) : ℂ :=
  ((Real.sqrt (N k) / ((k : ℝ) + 2) ^ 2 : ℝ) : ℂ) *
    Complex.exp (-((z - (x k : ℂ)) ^ 2)) *
    q5 (N k) (z - (x k : ℂ))

private lemma q7 (N : ℕ) : Differentiable ℂ (q5 N) := by
  unfold q5
  fun_prop

private lemma q8 (N x : ℕ → ℕ) (k : ℕ) : Differentiable ℂ (q6 N x k) := by
  unfold q6
  have h1 : Differentiable ℂ (fun z : ℂ => Complex.exp (-((z - (x k : ℂ)) ^ 2))) := by fun_prop
  have h2 : Differentiable ℂ (fun z : ℂ => q5 (N k) (z - (x k : ℂ))) :=
    (q7 (N k)).comp (by fun_prop)
  exact (differentiable_const _ |>.mul h1).mul h2

private lemma q9 (w : ℂ) :
    ‖Complex.exp (-(w ^ 2))‖ = Real.exp (w.im ^ 2 - w.re ^ 2) := by
  rw [Complex.norm_exp]
  congr 1
  simp [sq, Complex.mul_re]

private lemma q10 {N : ℕ} (hN : 1 ≤ N) {w : ℂ} {R : ℝ} (hR : 0 ≤ R)
    (hw : -R ≤ w.im) :
    ‖q5 N w‖ ≤ Real.exp ((N : ℝ) * R) := by
  unfold q5
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hN)
  rw [norm_mul, norm_inv, Complex.norm_natCast]
  have hsum : ‖∑ j ∈ Finset.range N, Complex.exp (Complex.I * (j : ℂ) * w)‖ ≤
      (N : ℝ) * Real.exp ((N : ℝ) * R) := by
    calc ‖∑ j ∈ Finset.range N, Complex.exp (Complex.I * (j : ℂ) * w)‖
        ≤ ∑ j ∈ Finset.range N, ‖Complex.exp (Complex.I * (j : ℂ) * w)‖ := norm_sum_le _ _
      _ ≤ ∑ _j ∈ Finset.range N, Real.exp ((N : ℝ) * R) := by
          refine Finset.sum_le_sum fun j hj => ?_
          rw [Complex.norm_exp]
          have hre : (Complex.I * (j : ℂ) * w).re = -((j : ℝ) * w.im) := by
            simp [Complex.mul_re, Complex.mul_im]
          rw [hre]
          apply Real.exp_le_exp.mpr
          have hj_le : (j : ℝ) ≤ (N : ℝ) := by
            exact_mod_cast (Finset.mem_range.mp hj).le
          nlinarith
      _ = (N : ℝ) * Real.exp ((N : ℝ) * R) := by simp
  calc (N : ℝ)⁻¹ * ‖∑ j ∈ Finset.range N, Complex.exp (Complex.I * (j : ℂ) * w)‖
      ≤ (N : ℝ)⁻¹ * ((N : ℝ) * Real.exp ((N : ℝ) * R)) := by gcongr
    _ = Real.exp ((N : ℝ) * R) := by field_simp

private lemma q11 {N : ℕ} (hN : 1 ≤ N) {w : ℂ} (hw : 0 ≤ w.im) :
    ‖q5 N w‖ ≤ 1 := by
  simpa using q10 hN le_rfl (by linarith)

private lemma q12 (N : ℕ) (w : ℂ) (m : ℤ) :
    q5 N (w + (2 * Real.pi * (m : ℝ) : ℝ)) = q5 N w := by
  unfold q5
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  have harg : Complex.I * (j : ℂ) * (w + ((2 * Real.pi * (m : ℝ) : ℝ) : ℂ)) =
      Complex.I * (j : ℂ) * w + ((j : ℤ) * m : ℤ) * (2 * Real.pi * Complex.I) := by
    push_cast
    ring
  rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private lemma q13 (n : ℤ) :
    ∫ x in (0 : ℝ)..(2 * Real.pi), Complex.exp (Complex.I * (n : ℂ) * (x : ℂ)) =
      if n = 0 then (2 * Real.pi : ℂ) else 0 := by
  by_cases hn : n = 0
  · subst hn
    simp
  · rw [if_neg hn]
    have hc : Complex.I * (n : ℂ) ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr hn)
    rw [integral_exp_mul_complex hc]
    have h2pi : Complex.exp (Complex.I * (n : ℂ) * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
      have : Complex.I * (n : ℂ) * ((2 * Real.pi : ℝ) : ℂ) =
          (n : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
      rw [this]
      exact Complex.exp_int_mul_two_pi_mul_I n
    rw [h2pi]
    simp

private lemma q14 {N : ℕ} (hN : 1 ≤ N) {y : ℝ} (hy : 0 ≤ y) :
    ∫ x in (0 : ℝ)..(2 * Real.pi), ‖q5 N ((x : ℂ) + Complex.I * (y : ℂ))‖ ^ 2 ≤
      2 * Real.pi / (N : ℝ) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hN)
  set S : ℝ → ℂ := fun x =>
    ∑ j ∈ Finset.range N, Complex.exp (Complex.I * (j : ℂ) * ((x : ℂ) + Complex.I * (y : ℂ)))
  have hS_norm_sq : ∀ x : ℝ,
      ((‖S x‖ ^ 2 : ℝ) : ℂ) =
        ∑ j ∈ Finset.range N, ∑ l ∈ Finset.range N,
          Complex.exp (-(((j : ℝ) + (l : ℝ)) * y : ℝ) : ℂ) *
            Complex.exp (Complex.I * (((j : ℤ) - (l : ℤ) : ℤ) : ℂ) * (x : ℂ)) := by
    intro x
    rw [Complex.ofReal_pow, ← Complex.mul_conj', map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← Complex.exp_conj, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    simp only [map_mul, map_add, Complex.conj_I, map_natCast, Complex.conj_ofReal]
    push_cast
    ring_nf
    rw [Complex.I_sq]
    ring
  have hIntC :
      ∫ x in (0 : ℝ)..(2 * Real.pi), ((‖S x‖ ^ 2 : ℝ) : ℂ) =
        ∑ j ∈ Finset.range N, Complex.exp (-((2 * (j : ℝ) * y : ℝ) : ℂ)) * (2 * Real.pi : ℂ) := by
    simp_rw [hS_norm_sq]
    rw [intervalIntegral.integral_finsetSum]
    · refine Finset.sum_congr rfl fun j hj => ?_
      rw [intervalIntegral.integral_finsetSum]
      · have hinner : ∀ l ∈ Finset.range N,
            (∫ x in (0 : ℝ)..(2 * Real.pi),
              Complex.exp (-(((j : ℝ) + (l : ℝ)) * y : ℝ) : ℂ) *
                Complex.exp (Complex.I * (((j : ℤ) - (l : ℤ) : ℤ) : ℂ) * (x : ℂ))) =
              if l = j then
                Complex.exp (-((2 * (j : ℝ) * y : ℝ) : ℂ)) * (2 * Real.pi : ℂ)
              else 0 := by
          intro l _
          rw [intervalIntegral.integral_const_mul, q13]
          by_cases hlj : l = j
          · subst hlj
            simp only [sub_self, ↓reduceIte]
            congr 2
            push_cast
            ring
          · have hne : (j : ℤ) - (l : ℤ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast Ne.symm hlj)
            simp [hlj, hne]
        rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq' _ _ _]
        simp [hj]
      · intro l _
        exact (Continuous.intervalIntegrable (by fun_prop) _ _)
    · intro j _
      exact (Continuous.intervalIntegrable (by fun_prop) _ _)
  have hIntR :
      ∫ x in (0 : ℝ)..(2 * Real.pi), ‖S x‖ ^ 2 =
        ∑ j ∈ Finset.range N, Real.exp (-(2 * (j : ℝ) * y)) * (2 * Real.pi) := by
    have hre := congrArg Complex.re hIntC
    rw [intervalIntegral.integral_ofReal, Complex.ofReal_re] at hre
    rw [hre, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Complex.mul_re, ← Complex.ofReal_neg, ← Complex.ofReal_exp,
      Complex.ofReal_re, Complex.ofReal_im]
    simp
  have hS_le : ∫ x in (0 : ℝ)..(2 * Real.pi), ‖S x‖ ^ 2 ≤ (N : ℝ) * (2 * Real.pi) := by
    rw [hIntR]
    calc ∑ j ∈ Finset.range N, Real.exp (-(2 * (j : ℝ) * y)) * (2 * Real.pi)
        ≤ ∑ _j ∈ Finset.range N, 1 * (2 * Real.pi) := by
          refine Finset.sum_le_sum fun j _ => ?_
          have h1 : Real.exp (-(2 * (j : ℝ) * y)) ≤ 1 :=
            Real.exp_le_one_iff.mpr (by nlinarith)
          nlinarith [Real.pi_pos]
      _ = (N : ℝ) * (2 * Real.pi) := by simp
  have hpoint : ∀ x : ℝ,
      ‖q5 N ((x : ℂ) + Complex.I * (y : ℂ))‖ ^ 2 = ((N : ℝ) ^ 2)⁻¹ * ‖S x‖ ^ 2 := by
    intro x
    unfold q5
    rw [norm_mul, norm_inv, Complex.norm_natCast, mul_pow, inv_pow]
  simp_rw [hpoint]
  rw [intervalIntegral.integral_const_mul]
  calc ((N : ℝ) ^ 2)⁻¹ * ∫ x in (0 : ℝ)..(2 * Real.pi), ‖S x‖ ^ 2
      ≤ ((N : ℝ) ^ 2)⁻¹ * ((N : ℝ) * (2 * Real.pi)) := by gcongr
    _ = 2 * Real.pi / (N : ℝ) := by field_simp

private lemma q15 {N : ℕ} (hN : 1 ≤ N) {y : ℝ} (hy : 0 ≤ y) :
    ∫⁻ x in Set.Ico (0 : ℝ) (2 * Real.pi),
        ‖q5 N ((x : ℂ) + Complex.I * (y : ℂ))‖ₑ ^ (2 : ℕ) ≤
      ENNReal.ofReal (2 * Real.pi / (N : ℝ)) := by
  have hcont : Continuous (fun x : ℝ => ‖q5 N ((x : ℂ) + Complex.I * (y : ℂ))‖ ^ 2) := by
    have h1 : Continuous (fun x : ℝ => q5 N ((x : ℂ) + Complex.I * (y : ℂ))) :=
      (q7 N).continuous.comp (by fun_prop)
    exact h1.norm.pow 2
  have hint_on : IntegrableOn (fun x : ℝ => ‖q5 N ((x : ℂ) + Complex.I * (y : ℂ))‖ ^ 2)
      (Set.Ioc 0 (2 * Real.pi)) volume :=
    hcont.integrableOn_Ioc
  have heq : ∫⁻ x in Set.Ico (0 : ℝ) (2 * Real.pi),
        ‖q5 N ((x : ℂ) + Complex.I * (y : ℂ))‖ₑ ^ (2 : ℕ) =
      ENNReal.ofReal (∫ x in (0 : ℝ)..(2 * Real.pi),
        ‖q5 N ((x : ℂ) + Complex.I * (y : ℂ))‖ ^ 2) := by
    rw [Measure.restrict_congr_set Ico_ae_eq_Ioc,
      intervalIntegral.integral_of_le Real.two_pi_pos.le,
      ofReal_integral_eq_lintegral_ofReal hint_on (Eventually.of_forall fun _ => sq_nonneg _)]
    refine setLIntegral_congr_fun measurableSet_Ioc fun x _ => ?_
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  rw [heq]
  exact ENNReal.ofReal_le_ofReal (q14 hN hy)

private lemma q16 (m : ℤ) {x : ℝ}
    (hx : x ∈ Set.Ico (2 * Real.pi * (m : ℝ)) (2 * Real.pi * ((m : ℝ) + 1))) :
    (m.natAbs : ℝ) - 1 ≤ x ^ 2 := by
  have h2pi : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
  rcases hx with ⟨hlo, hhi⟩
  by_cases hm0 : m = 0
  · subst hm0
    simp only [Int.natAbs_zero, Nat.cast_zero, zero_sub]
    nlinarith [sq_nonneg x]
  · by_cases hmpos : 0 < m
    · have hnat : (m.natAbs : ℝ) = (m : ℝ) := by
        rw [← Int.cast_natCast, Int.natAbs_of_nonneg hmpos.le]
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hmpos
      have hxge : (m : ℝ) ≤ x := by nlinarith
      rw [hnat]
      nlinarith
    · by_cases hm1 : m = -1
      · subst hm1; simp; positivity
      · have hnat : (m.natAbs : ℝ) = -(m : ℝ) := by
          rw [← Int.cast_natCast, Int.ofNat_natAbs_of_nonpos (by omega), Int.cast_neg]
        have hr1 : (1 : ℝ) ≤ -(m : ℝ) - 1 := by
          have : (2 : ℝ) ≤ -(m : ℝ) := by exact_mod_cast (show (2 : ℤ) ≤ -m by omega)
          linarith
        have hxle : x ≤ -(-(m : ℝ) - 1) := by nlinarith
        rw [hnat]
        nlinarith

private noncomputable def q17 : ℝ≥0∞ :=
  (∑' m : ℤ, ENNReal.ofReal (Real.exp (4 - 2 * (m.natAbs : ℝ)))) *
    ENNReal.ofReal (2 * Real.pi)

private lemma q18 :
    Summable (fun m : ℤ => Real.exp (4 - 2 * (m.natAbs : ℝ))) := by
  have hgeom : Summable (fun k : ℕ => Real.exp 4 * (Real.exp (-2)) ^ k) :=
    (summable_geometric_of_lt_one (Real.exp_nonneg _)
      (Real.exp_lt_one_iff.mpr (by norm_num))).mul_left _
  have hnat : Summable (fun k : ℕ => Real.exp (4 - 2 * (k : ℝ))) := by
    refine hgeom.congr fun k => ?_
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    ring
  rw [summable_int_iff_summable_nat_and_neg]
  refine ⟨hnat.congr fun k => by simp, hnat.congr fun k => by simp⟩

private lemma q19 : q17 ≠ ⊤ := by
  unfold q17
  refine ENNReal.mul_ne_top ?_ ENNReal.ofReal_ne_top
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => Real.exp_nonneg _)
    q18]
  exact ENNReal.ofReal_ne_top

private lemma q20 {N : ℕ} (hN : 1 ≤ N) (x₀ : ℝ)
    {y : ℝ} (hy0 : 0 < y) (hy1 : y < 1) :
    ∫⁻ t : ℝ,
        ‖Complex.exp (-(((t : ℂ) + Complex.I * (y : ℂ) - (x₀ : ℂ)) ^ 2)) *
          q5 N ((t : ℂ) + Complex.I * (y : ℂ) - (x₀ : ℂ))‖ₑ ^ (2 : ℕ) ≤
      q17 * ENNReal.ofReal (1 / (N : ℝ)) := by
  set F : ℝ → ℝ≥0∞ := fun t =>
    ‖Complex.exp (-(((t : ℂ) + Complex.I * (y : ℂ)) ^ 2)) *
      q5 N ((t : ℂ) + Complex.I * (y : ℂ))‖ₑ ^ (2 : ℕ)
  have hshift :
      (∫⁻ t : ℝ,
          ‖Complex.exp (-(((t : ℂ) + Complex.I * (y : ℂ) - (x₀ : ℂ)) ^ 2)) *
            q5 N ((t : ℂ) + Complex.I * (y : ℂ) - (x₀ : ℂ))‖ₑ ^ (2 : ℕ)) =
        ∫⁻ t : ℝ, F t := by
    have hfun : (fun t : ℝ =>
        ‖Complex.exp (-(((t : ℂ) + Complex.I * (y : ℂ) - (x₀ : ℂ)) ^ 2)) *
          q5 N ((t : ℂ) + Complex.I * (y : ℂ) - (x₀ : ℂ))‖ₑ ^ (2 : ℕ)) =
        fun t : ℝ => F (t - x₀) := by
      funext t
      simp only [F]
      have harg : (t : ℂ) + Complex.I * (y : ℂ) - (x₀ : ℂ) =
          ((t - x₀ : ℝ) : ℂ) + Complex.I * (y : ℂ) := by push_cast; ring
      rw [harg]
    rw [hfun, lintegral_sub_right_eq_self F x₀]
  rw [hshift]
  set I : ℤ → Set ℝ := fun m =>
    Set.Ico (2 * Real.pi * (m : ℝ)) (2 * Real.pi * ((m : ℝ) + 1))
  have hI_meas : ∀ m : ℤ, MeasurableSet (I m) := fun _ => measurableSet_Ico
  have hI_disj : Pairwise fun m₁ m₂ => Disjoint (I m₁) (I m₂) := by
    intro m₁ m₂ hne
    rw [Set.disjoint_left]
    intro t ht₁ ht₂
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle : (m₁ : ℝ) + 1 ≤ (m₂ : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hlt
      have : 2 * Real.pi * ((m₁ : ℝ) + 1) ≤ 2 * Real.pi * (m₂ : ℝ) := by
        nlinarith [Real.pi_pos]
      linarith [ht₁.2, ht₂.1]
    · have hle : (m₂ : ℝ) + 1 ≤ (m₁ : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hgt
      have : 2 * Real.pi * ((m₂ : ℝ) + 1) ≤ 2 * Real.pi * (m₁ : ℝ) := by
        nlinarith [Real.pi_pos]
      linarith [ht₂.2, ht₁.1]
  have hI_union : ⋃ m : ℤ, I m = Set.univ := by
    ext t
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    refine ⟨⌊t / (2 * Real.pi)⌋, ?_, ?_⟩
    · have h1 := Int.floor_le (t / (2 * Real.pi))
      exact (le_div_iff₀' Real.two_pi_pos).mp h1
    · have h2 := Int.lt_floor_add_one (t / (2 * Real.pi))
      exact (div_lt_iff₀' Real.two_pi_pos).mp h2
  have hpart : ∫⁻ t : ℝ, F t = ∑' m : ℤ, ∫⁻ t in I m, F t := by
    rw [← setLIntegral_univ, ← hI_union, lintegral_iUnion hI_meas hI_disj]
  rw [hpart]
  have hpiece : ∀ m : ℤ,
      ∫⁻ t in I m, F t ≤
        ENNReal.ofReal (Real.exp (4 - 2 * (m.natAbs : ℝ))) *
          ENNReal.ofReal (2 * Real.pi / (N : ℝ)) := by
    intro m
    have hbound : ∀ t ∈ I m,
        F t ≤ ENNReal.ofReal (Real.exp (4 - 2 * (m.natAbs : ℝ))) *
          ‖q5 N ((t : ℂ) + Complex.I * (y : ℂ))‖ₑ ^ (2 : ℕ) := by
      intro t ht
      simp only [F]
      rw [enorm_mul, mul_pow]
      gcongr
      rw [← ofReal_norm, q9, ← ENNReal.ofReal_pow (Real.exp_nonneg _),
        ← Real.exp_nat_mul]
      refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
      have hre : ((t : ℂ) + Complex.I * (y : ℂ)).re = t := by simp
      have him : ((t : ℂ) + Complex.I * (y : ℂ)).im = y := by simp
      rw [hre, him]
      have hxsq := q16 m ht
      have hysq : y ^ 2 ≤ 1 := by nlinarith
      push_cast
      linarith
    have h1 : ∫⁻ t in I m, F t ≤
        ENNReal.ofReal (Real.exp (4 - 2 * (m.natAbs : ℝ))) *
          ∫⁻ t in I m, ‖q5 N ((t : ℂ) + Complex.I * (y : ℂ))‖ₑ ^ (2 : ℕ) := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact setLIntegral_mono_ae' (hI_meas m) (Eventually.of_forall hbound)
    have h2 : ∫⁻ t in I m, ‖q5 N ((t : ℂ) + Complex.I * (y : ℂ))‖ₑ ^ (2 : ℕ) =
        ∫⁻ t in Set.Ico (0 : ℝ) (2 * Real.pi),
          ‖q5 N ((t : ℂ) + Complex.I * (y : ℂ))‖ₑ ^ (2 : ℕ) := by
      rw [← lintegral_indicator (hI_meas m), ← lintegral_indicator measurableSet_Ico,
        ← lintegral_add_right_eq_self _ (2 * Real.pi * (m : ℝ))]
      congr 1
      funext t
      by_cases ht : t ∈ Set.Ico (0 : ℝ) (2 * Real.pi)
      · have ht' : t + 2 * Real.pi * (m : ℝ) ∈ I m := by
          rcases ht with ⟨h0, h1⟩
          refine ⟨by linarith, by linarith⟩
        rw [Set.indicator_of_mem ht', Set.indicator_of_mem ht]
        have harg : ((t + 2 * Real.pi * (m : ℝ) : ℝ) : ℂ) + Complex.I * (y : ℂ) =
            ((t : ℂ) + Complex.I * (y : ℂ)) + ((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) := by
          push_cast; ring
        rw [harg, q12]
      · have ht' : t + 2 * Real.pi * (m : ℝ) ∉ I m := by
          intro hmem
          apply ht
          rcases hmem with ⟨h0, h1⟩
          exact ⟨by linarith, by linarith⟩
        rw [Set.indicator_of_notMem ht', Set.indicator_of_notMem ht]
    calc ∫⁻ t in I m, F t
        ≤ ENNReal.ofReal (Real.exp (4 - 2 * (m.natAbs : ℝ))) *
            ∫⁻ t in I m, ‖q5 N ((t : ℂ) + Complex.I * (y : ℂ))‖ₑ ^ (2 : ℕ) := h1
      _ = ENNReal.ofReal (Real.exp (4 - 2 * (m.natAbs : ℝ))) *
            ∫⁻ t in Set.Ico (0 : ℝ) (2 * Real.pi),
              ‖q5 N ((t : ℂ) + Complex.I * (y : ℂ))‖ₑ ^ (2 : ℕ) := by rw [h2]
      _ ≤ ENNReal.ofReal (Real.exp (4 - 2 * (m.natAbs : ℝ))) *
            ENNReal.ofReal (2 * Real.pi / (N : ℝ)) := by
          gcongr
          exact q15 hN hy0.le
  calc ∑' m : ℤ, ∫⁻ t in I m, F t
      ≤ ∑' m : ℤ,
          ENNReal.ofReal (Real.exp (4 - 2 * (m.natAbs : ℝ))) *
            ENNReal.ofReal (2 * Real.pi / (N : ℝ)) := ENNReal.tsum_le_tsum hpiece
    _ = (∑' m : ℤ, ENNReal.ofReal (Real.exp (4 - 2 * (m.natAbs : ℝ)))) *
          ENNReal.ofReal (2 * Real.pi / (N : ℝ)) := ENNReal.tsum_mul_right
    _ = q17 * ENNReal.ofReal (1 / (N : ℝ)) := by
        unfold q17
        rw [mul_assoc, ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
        congr 2
        ring

private lemma q21 {N x : ℕ → ℕ} (hN : ∀ k, 1 ≤ N k) (k : ℕ)
    {y : ℝ} (hy0 : 0 < y) (hy1 : y < 1) :
    eLpNorm (fun t : ℝ => q6 N x k ((t : ℂ) + Complex.I * (y : ℂ))) 2 volume ≤
      q17 ^ ((1 : ℝ) / 2) * ENNReal.ofReal (1 / ((k : ℝ) + 2) ^ 2) := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
  simp only [ENNReal.toReal_ofNat]
  have hNpos : (0 : ℝ) < (N k : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one (hN k))
  set c : ℝ := Real.sqrt (N k) / ((k : ℝ) + 2) ^ 2
  have hc_nn : 0 ≤ c := by positivity
  have hlint :
      ∫⁻ t : ℝ, ‖q6 N x k ((t : ℂ) + Complex.I * (y : ℂ))‖ₑ ^ (2 : ℝ) ≤
        q17 * ENNReal.ofReal (1 / ((k : ℝ) + 2) ^ 4) := by
    have hfun : ∀ t : ℝ,
        ‖q6 N x k ((t : ℂ) + Complex.I * (y : ℂ))‖ₑ ^ (2 : ℝ) =
          ENNReal.ofReal (c ^ 2) *
            ‖Complex.exp (-(((t : ℂ) + Complex.I * (y : ℂ) - (x k : ℂ)) ^ 2)) *
              q5 (N k) ((t : ℂ) + Complex.I * (y : ℂ) - (x k : ℂ))‖ₑ ^ (2 : ℕ) := by
      intro t
      rw [ENNReal.rpow_two]
      unfold q6
      rw [mul_assoc, enorm_mul, mul_pow]
      congr 1
      rw [← ofReal_norm, Complex.norm_of_nonneg hc_nn, ENNReal.ofReal_pow hc_nn]
    simp_rw [hfun]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    calc ENNReal.ofReal (c ^ 2) *
          ∫⁻ t : ℝ,
            ‖Complex.exp (-(((t : ℂ) + Complex.I * (y : ℂ) - (x k : ℂ)) ^ 2)) *
              q5 (N k) ((t : ℂ) + Complex.I * (y : ℂ) - (x k : ℂ))‖ₑ ^ (2 : ℕ)
        ≤ ENNReal.ofReal (c ^ 2) * (q17 * ENNReal.ofReal (1 / (N k : ℝ))) := by
            gcongr
            exact q20 (hN k) (x k : ℝ) hy0 hy1
      _ = q17 * (ENNReal.ofReal (c ^ 2) * ENNReal.ofReal (1 / (N k : ℝ))) := by
            ring
      _ = q17 * ENNReal.ofReal (1 / ((k : ℝ) + 2) ^ 4) := by
            rw [← ENNReal.ofReal_mul (sq_nonneg c)]
            congr 2
            dsimp only [c]
            rw [div_pow, Real.sq_sqrt hNpos.le]
            field_simp
  calc (∫⁻ t : ℝ, ‖q6 N x k ((t : ℂ) + Complex.I * (y : ℂ))‖ₑ ^ (2 : ℝ)) ^ (1 / (2 : ℝ))
      ≤ (q17 * ENNReal.ofReal (1 / ((k : ℝ) + 2) ^ 4)) ^ ((1 : ℝ) / 2) :=
        ENNReal.rpow_le_rpow hlint (by norm_num)
    _ = q17 ^ ((1 : ℝ) / 2) *
          (ENNReal.ofReal (1 / ((k : ℝ) + 2) ^ 4)) ^ ((1 : ℝ) / 2) :=
        ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)
    _ = q17 ^ ((1 : ℝ) / 2) * ENNReal.ofReal (1 / ((k : ℝ) + 2) ^ 2) := by
        congr 1
        have hsq : (1 / ((k : ℝ) + 2) ^ 2) ^ 2 = 1 / ((k : ℝ) + 2) ^ 4 := by field_simp
        have hreal : (1 / ((k : ℝ) + 2) ^ 4) ^ ((1 : ℝ) / 2) = 1 / ((k : ℝ) + 2) ^ 2 := by
          rw [← Real.sqrt_eq_rpow, ← hsq, Real.sqrt_sq (by positivity)]
        rw [← hreal, ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num)]

private lemma q22 {N x : ℕ → ℕ}
    (hN : ∀ k, 1 ≤ N k) (hx : ∀ k, N k + k + 2 ≤ x k)
    {R : ℝ} (hR : 0 ≤ R) {k : ℕ} (hk : 4 * R + 4 ≤ (x k : ℝ))
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) R) :
    ‖q6 N x k z‖ ≤ 1 / ((k : ℝ) + 2) ^ 2 := by
  have hz_lt : ‖z‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hz
  have hre_abs : |z.re| < R := (Complex.abs_re_le_norm z).trans_lt hz_lt
  have him_abs : |z.im| < R := (Complex.abs_im_le_norm z).trans_lt hz_lt
  have him_lo : -R ≤ (z - (x k : ℂ)).im := by
    simp only [Complex.sub_im, Complex.natCast_im, sub_zero]
    linarith [(abs_lt.mp him_abs).1]
  have him_sq : (z - (x k : ℂ)).im ^ 2 ≤ R ^ 2 := by
    simp only [Complex.sub_im, Complex.natCast_im, sub_zero]
    nlinarith [(abs_lt.mp him_abs).1, (abs_lt.mp him_abs).2]
  have hre_diff : (x k : ℝ) - R ≤ -(z - (x k : ℂ)).re := by
    simp only [Complex.sub_re, Complex.natCast_re]
    linarith [(abs_lt.mp hre_abs).2]
  have hNk_le_xk : (N k : ℝ) + (k : ℝ) + 2 ≤ (x k : ℝ) := by exact_mod_cast hx k
  have hre_sq : ((x k : ℝ) - R) ^ 2 ≤ (z - (x k : ℂ)).re ^ 2 := by
    have hnn : 0 ≤ (x k : ℝ) - R := by linarith
    nlinarith
  have hexp_le : (z - (x k : ℂ)).im ^ 2 - (z - (x k : ℂ)).re ^ 2 + (N k : ℝ) * R ≤
      -(N k : ℝ) := by
    have h1 : (z - (x k : ℂ)).im ^ 2 - (z - (x k : ℂ)).re ^ 2 + (N k : ℝ) * R ≤
        R ^ 2 - ((x k : ℝ) - R) ^ 2 + (x k : ℝ) * R := by nlinarith
    have h2 : R ^ 2 - ((x k : ℝ) - R) ^ 2 + (x k : ℝ) * R =
        -(x k : ℝ) * ((x k : ℝ) - 3 * R) := by ring
    have h3 : 4 ≤ (x k : ℝ) - 3 * R := by linarith
    nlinarith
  have hsqrt_le : Real.sqrt (N k) * Real.exp (-(N k : ℝ)) ≤ 1 := by
    have hNnn : (0 : ℝ) ≤ (N k : ℝ) := Nat.cast_nonneg _
    have h1 : Real.sqrt (N k) ≤ (N k : ℝ) := by
      have hN1 : (1 : ℝ) ≤ (N k : ℝ) := by exact_mod_cast hN k
      rw [Real.sqrt_le_left hNnn]
      nlinarith
    have h2 : (N k : ℝ) ≤ Real.exp (N k : ℝ) := by linarith [Real.add_one_le_exp (N k : ℝ)]
    have h3 : (N k : ℝ) * Real.exp (-(N k : ℝ)) ≤ 1 := by
      rw [Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos _), one_mul]
      exact h2
    calc Real.sqrt (N k) * Real.exp (-(N k : ℝ))
        ≤ (N k : ℝ) * Real.exp (-(N k : ℝ)) := by gcongr
      _ ≤ 1 := h3
  unfold q6
  have hc_nn : 0 ≤ Real.sqrt (N k) / ((k : ℝ) + 2) ^ 2 := by positivity
  rw [norm_mul, norm_mul, Complex.norm_of_nonneg hc_nn, q9]
  calc (Real.sqrt (N k) / ((k : ℝ) + 2) ^ 2) *
        Real.exp ((z - (x k : ℂ)).im ^ 2 - (z - (x k : ℂ)).re ^ 2) *
        ‖q5 (N k) (z - (x k : ℂ))‖
      ≤ (Real.sqrt (N k) / ((k : ℝ) + 2) ^ 2) *
          Real.exp ((z - (x k : ℂ)).im ^ 2 - (z - (x k : ℂ)).re ^ 2) *
          Real.exp ((N k : ℝ) * R) := by
        gcongr
        exact q10 (hN k) hR him_lo
    _ = (1 / ((k : ℝ) + 2) ^ 2) *
          (Real.sqrt (N k) *
            Real.exp ((z - (x k : ℂ)).im ^ 2 - (z - (x k : ℂ)).re ^ 2 + (N k : ℝ) * R)) := by
        rw [Real.exp_add]
        ring
    _ ≤ (1 / ((k : ℝ) + 2) ^ 2) * (Real.sqrt (N k) * Real.exp (-(N k : ℝ))) := by
        gcongr
    _ ≤ (1 / ((k : ℝ) + 2) ^ 2) * 1 := by gcongr
    _ = 1 / ((k : ℝ) + 2) ^ 2 := mul_one _

private lemma q23 {N x : ℕ → ℕ}
    (hN : ∀ k, 1 ≤ N k) (hx : ∀ k, N k + k + 2 ≤ x k) {R : ℝ} (hR : 0 ≤ R) :
    ∃ u : ℕ → ℝ, Summable u ∧ ∀ k z, z ∈ Metric.ball (0 : ℂ) R → ‖q6 N x k z‖ ≤ u k := by
  obtain ⟨K, hK⟩ := exists_nat_gt (4 * R + 4)
  set u : ℕ → ℝ := fun k =>
    if k < K then
      (Real.sqrt (N k) / ((k : ℝ) + 2) ^ 2) * Real.exp (R ^ 2 + (N k : ℝ) * R)
    else
      1 / ((k : ℝ) + 2) ^ 2
  have hu_sum : Summable u := by
    refine q3.congr_cofinite ?_
    rw [Filter.EventuallyEq, Filter.eventually_cofinite]
    refine (Set.finite_lt_nat K).subset fun k hk => ?_
    by_contra hge
    have hge' : ¬ k < K := hge
    exact hk (by simp [u, hge'])
  refine ⟨u, hu_sum, fun k z hz => ?_⟩
  by_cases hlt : k < K
  · simp only [u, if_pos hlt]
    have hz_lt : ‖z‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hz
    have him_abs : |z.im| < R := (Complex.abs_im_le_norm z).trans_lt hz_lt
    have him_lo : -R ≤ (z - (x k : ℂ)).im := by
      simp only [Complex.sub_im, Complex.natCast_im, sub_zero]
      linarith [(abs_lt.mp him_abs).1]
    have him_sq : (z - (x k : ℂ)).im ^ 2 ≤ R ^ 2 := by
      simp only [Complex.sub_im, Complex.natCast_im, sub_zero]
      nlinarith [(abs_lt.mp him_abs).1, (abs_lt.mp him_abs).2]
    unfold q6
    have hc_nn : 0 ≤ Real.sqrt (N k) / ((k : ℝ) + 2) ^ 2 := by positivity
    rw [norm_mul, norm_mul, Complex.norm_of_nonneg hc_nn, q9]
    calc (Real.sqrt (N k) / ((k : ℝ) + 2) ^ 2) *
          Real.exp ((z - (x k : ℂ)).im ^ 2 - (z - (x k : ℂ)).re ^ 2) *
          ‖q5 (N k) (z - (x k : ℂ))‖
        ≤ (Real.sqrt (N k) / ((k : ℝ) + 2) ^ 2) *
            Real.exp (R ^ 2) * Real.exp ((N k : ℝ) * R) := by
          gcongr
          · nlinarith [sq_nonneg (z - (x k : ℂ)).re]
          · exact q10 (hN k) hR him_lo
      _ = (Real.sqrt (N k) / ((k : ℝ) + 2) ^ 2) * Real.exp (R ^ 2 + (N k : ℝ) * R) := by
          rw [Real.exp_add]; ring
  · simp only [u, if_neg hlt]
    have hk_ge : (K : ℝ) ≤ (k : ℝ) := by exact_mod_cast not_lt.mp hlt
    have hxk : 4 * R + 4 ≤ (x k : ℝ) := by
      have : (N k : ℝ) + (k : ℝ) + 2 ≤ (x k : ℝ) := by exact_mod_cast hx k
      linarith
    exact q22 hN hx hR hxk hz

private lemma q24 {N x : ℕ → ℕ}
    (hN : ∀ k, 1 ≤ N k) (hx : ∀ k, N k + k + 2 ≤ x k) (z : ℂ) :
    Summable (fun k => q6 N x k z) := by
  set R := ‖z‖ + 1
  obtain ⟨u, hu, hle⟩ := q23 hN hx (by positivity : (0 : ℝ) ≤ R)
  have hz : z ∈ Metric.ball (0 : ℂ) R := by simp [Metric.mem_ball, dist_zero_right, R]
  exact Summable.of_norm_bounded hu fun k => hle k z hz

private lemma q25 {N x : ℕ → ℕ}
    (hN : ∀ k, 1 ≤ N k) (hx : ∀ k, N k + k + 2 ≤ x k) :
    Differentiable ℂ (fun z => ∑' k, q6 N x k z) := by
  intro z₀
  set R := ‖z₀‖ + 1
  obtain ⟨u, hu, hle⟩ := q23 hN hx (by positivity : (0 : ℝ) ≤ R)
  have hdiff : DifferentiableOn ℂ (fun z => ∑' k, q6 N x k z) (Metric.ball 0 R) :=
    Complex.differentiableOn_tsum_of_summable_norm hu
      (fun k => (q8 N x k).differentiableOn) Metric.isOpen_ball hle
  have hz₀ : z₀ ∈ Metric.ball (0 : ℂ) R := by simp [Metric.mem_ball, dist_zero_right, R]
  exact hdiff.differentiableAt (Metric.isOpen_ball.mem_nhds hz₀)

private lemma q26 {N x : ℕ → ℕ}
    (hN : ∀ k, 1 ≤ N k) (hx : ∀ k, N k + k + 2 ≤ x k) :
    InH2Strip (fun z => ∑' k, q6 N x k z) := by
  refine ⟨(q25 hN hx).differentiableOn, ?_⟩
  set B : ℝ≥0∞ := q17 ^ ((1 : ℝ) / 2)
  have hB_lt_top : B < ⊤ := by
    exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) q19
  refine lt_of_le_of_lt (iSup_le fun y => ?_) hB_lt_top
  rcases y with ⟨y, hy0, hy1⟩
  set f_y : ℝ → ℂ := fun t => ∑' k, q6 N x k ((t : ℂ) + Complex.I * (y : ℂ))
  set S : ℕ → ℝ → ℂ := fun M t =>
    ∑ k ∈ Finset.range M, q6 N x k ((t : ℂ) + Complex.I * (y : ℂ))
  have hS_cont : ∀ M, Continuous (S M) := fun M =>
    continuous_finsetSum _ fun k _ =>
      (q8 N x k).continuous.comp (by fun_prop)
  have hS_eLp : ∀ M : ℕ, eLpNorm (S M) 2 volume ≤ B := by
    have hsum_le : ∀ M : ℕ,
        eLpNorm (S M) 2 volume ≤
          ∑ k ∈ Finset.range M,
            eLpNorm (fun t : ℝ => q6 N x k ((t : ℂ) + Complex.I * (y : ℂ))) 2 volume := by
      intro M
      induction M with
      | zero => simp [S]
      | succ M ih =>
          have hadd : S (M + 1) =
              S M + fun t : ℝ => q6 N x M ((t : ℂ) + Complex.I * (y : ℂ)) := by
            funext t
            simp [S, Finset.sum_range_succ]
          rw [hadd, Finset.sum_range_succ]
          have h1 : AEStronglyMeasurable (S M) volume := (hS_cont M).aestronglyMeasurable
          have h2 : AEStronglyMeasurable
              (fun t : ℝ => q6 N x M ((t : ℂ) + Complex.I * (y : ℂ))) volume :=
            ((q8 N x M).continuous.comp (by fun_prop)).aestronglyMeasurable
          exact (eLpNorm_add_le h1 h2 (by norm_num)).trans (add_le_add ih le_rfl)
    intro M
    calc eLpNorm (S M) 2 volume
        ≤ ∑ k ∈ Finset.range M,
            eLpNorm (fun t : ℝ => q6 N x k ((t : ℂ) + Complex.I * (y : ℂ))) 2 volume :=
          hsum_le M
      _ ≤ ∑ k ∈ Finset.range M,
            B * ENNReal.ofReal (1 / ((k : ℝ) + 2) ^ 2) :=
          Finset.sum_le_sum fun k _ => q21 hN k hy0 hy1
      _ = B * ∑ k ∈ Finset.range M, ENNReal.ofReal (1 / ((k : ℝ) + 2) ^ 2) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ B * ∑' k : ℕ, ENNReal.ofReal (1 / ((k : ℝ) + 2) ^ 2) := by
          gcongr
          exact ENNReal.sum_le_tsum _
      _ = B * ENNReal.ofReal (∑' k : ℕ, (1 : ℝ) / ((k : ℝ) + 2) ^ 2) := by
          rw [ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) q3]
      _ ≤ B * ENNReal.ofReal 1 := by
          gcongr
          exact q4
      _ = B := by simp
  have hS_lint : ∀ M : ℕ, ∫⁻ t : ℝ, ‖S M t‖ₑ ^ (2 : ℕ) ≤ B ^ (2 : ℝ) := by
    intro M
    have h1 := hS_eLp M
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)] at h1
    simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two] at h1
    have h2 := ENNReal.rpow_le_rpow h1 (by norm_num : (0 : ℝ) ≤ 2)
    rw [← ENNReal.rpow_mul] at h2
    simpa using h2
  have hcont_enorm_sq : Continuous (fun z : ℂ => ‖z‖ₑ ^ (2 : ℕ)) := by
    have heq : (fun z : ℂ => ‖z‖ₑ ^ (2 : ℕ)) = fun z : ℂ => ENNReal.ofReal (‖z‖ ^ 2) := by
      funext z
      rw [ENNReal.ofReal_pow (norm_nonneg z), ofReal_norm]
    rw [heq]
    exact ENNReal.continuous_ofReal.comp (continuous_norm.pow 2)
  have hlim : ∀ t : ℝ,
      ‖f_y t‖ₑ ^ (2 : ℕ) = liminf (fun M => ‖S M t‖ₑ ^ (2 : ℕ)) atTop := by
    intro t
    have hts : Tendsto (fun M => S M t) atTop (nhds (f_y t)) :=
      (q24 hN hx ((t : ℂ) + Complex.I * (y : ℂ))).hasSum.tendsto_sum_nat
    exact ((hcont_enorm_sq.continuousAt.tendsto.comp hts).liminf_eq).symm
  have hfatou : ∫⁻ t : ℝ, ‖f_y t‖ₑ ^ (2 : ℕ) ≤ B ^ (2 : ℝ) := by
    simp_rw [hlim]
    calc ∫⁻ t : ℝ, liminf (fun M => ‖S M t‖ₑ ^ (2 : ℕ)) atTop
        ≤ liminf (fun M => ∫⁻ t : ℝ, ‖S M t‖ₑ ^ (2 : ℕ)) atTop :=
          lintegral_liminf_le' fun M =>
            (hcont_enorm_sq.comp (hS_cont M)).measurable.aemeasurable
      _ ≤ liminf (fun _ : ℕ => B ^ (2 : ℝ)) atTop :=
          liminf_le_liminf (Eventually.of_forall hS_lint)
      _ = B ^ (2 : ℝ) := liminf_const _
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two]
  calc (∫⁻ t : ℝ, ‖f_y t‖ₑ ^ (2 : ℕ)) ^ (1 / (2 : ℝ))
      ≤ (B ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) := ENNReal.rpow_le_rpow hfatou (by norm_num)
    _ = B := by rw [← ENNReal.rpow_mul]; norm_num

private lemma q27 {N x : ℕ → ℕ} (hN : ∀ k, 1 ≤ N k) (m : ℕ) :
    Real.sqrt (N m) / (3 * ((m : ℝ) + 2) ^ 2) ≤
      ‖q6 N x m ((x m : ℂ) + Complex.I * ((1 / (N m : ℝ) : ℝ) : ℂ))‖ := by
  have hNpos : (0 : ℝ) < (N m : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one (hN m))
  set y : ℝ := 1 / (N m : ℝ)
  set w : ℂ := Complex.I * (y : ℂ)
  have hsub : ((x m : ℂ) + Complex.I * (y : ℂ)) - (x m : ℂ) = w := by ring
  unfold q6
  rw [hsub]
  have hc_nn : 0 ≤ Real.sqrt (N m) / ((m : ℝ) + 2) ^ 2 := by positivity
  rw [norm_mul, norm_mul, Complex.norm_of_nonneg hc_nn, q9]
  have hexp_ge : 1 ≤ Real.exp (w.im ^ 2 - w.re ^ 2) := by
    have hre : w.re = 0 := by simp [w]
    have him : w.im = y := by simp [w]
    rw [hre, him]
    exact Real.one_le_exp (by nlinarith)
  have htrig_ge : 1 / (3 : ℝ) ≤ ‖q5 (N m) w‖ := by
    unfold q5
    have hterm_eq : ∀ j ∈ Finset.range (N m),
        Complex.exp (Complex.I * (j : ℂ) * w) = ((Real.exp (-((j : ℝ) / (N m : ℝ))) : ℝ) : ℂ) := by
      intro j _
      rw [Complex.ofReal_exp]
      congr 1
      have : Complex.I * (j : ℂ) * (Complex.I * (y : ℂ)) = -(((j : ℝ) * y : ℝ) : ℂ) := by
        have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
        calc Complex.I * (j : ℂ) * (Complex.I * (y : ℂ))
            = (Complex.I * Complex.I) * ((j : ℂ) * (y : ℂ)) := by ring
          _ = (-1) * ((j : ℂ) * (y : ℂ)) := by rw [hI]
          _ = -(((j : ℝ) * y : ℝ) : ℂ) := by push_cast; ring
      rw [this]
      simp [y, div_eq_mul_inv]
    rw [Finset.sum_congr rfl hterm_eq, ← Complex.ofReal_sum, ← Complex.ofReal_natCast,
      ← Complex.ofReal_inv, ← Complex.ofReal_mul]
    have hsum_nn : 0 ≤ (N m : ℝ)⁻¹ * ∑ j ∈ Finset.range (N m), Real.exp (-((j : ℝ) / (N m : ℝ))) :=
      mul_nonneg (inv_nonneg.mpr hNpos.le) (Finset.sum_nonneg fun _ _ => Real.exp_nonneg _)
    rw [Complex.norm_of_nonneg hsum_nn]
    have hge_exp : Real.exp (-1) ≤
        (N m : ℝ)⁻¹ * ∑ j ∈ Finset.range (N m), Real.exp (-((j : ℝ) / (N m : ℝ))) := by
      have h1 : (N m : ℝ) * Real.exp (-1) ≤
          ∑ j ∈ Finset.range (N m), Real.exp (-((j : ℝ) / (N m : ℝ))) := by
        calc (N m : ℝ) * Real.exp (-1)
            = ∑ _j ∈ Finset.range (N m), Real.exp (-1) := by simp
          _ ≤ ∑ j ∈ Finset.range (N m), Real.exp (-((j : ℝ) / (N m : ℝ))) := by
              refine Finset.sum_le_sum fun j hj => Real.exp_le_exp.mpr ?_
              have hj_le : (j : ℝ) ≤ (N m : ℝ) := by
                exact_mod_cast (Finset.mem_range.mp hj).le
              have hdiv : (j : ℝ) / (N m : ℝ) ≤ 1 := (div_le_one hNpos).mpr hj_le
              linarith
      calc Real.exp (-1) = (N m : ℝ)⁻¹ * ((N m : ℝ) * Real.exp (-1)) := by field_simp
        _ ≤ (N m : ℝ)⁻¹ * ∑ j ∈ Finset.range (N m), Real.exp (-((j : ℝ) / (N m : ℝ))) := by
            gcongr
    have hexp_third : (1 : ℝ) / 3 ≤ Real.exp (-1) := by
      rw [Real.exp_neg, one_div]
      exact inv_anti₀ (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
    exact hexp_third.trans hge_exp
  calc Real.sqrt (N m) / (3 * ((m : ℝ) + 2) ^ 2)
      = (Real.sqrt (N m) / ((m : ℝ) + 2) ^ 2) * 1 * (1 / 3) := by field_simp
    _ ≤ (Real.sqrt (N m) / ((m : ℝ) + 2) ^ 2) * Real.exp (w.im ^ 2 - w.re ^ 2) *
          ‖q5 (N m) w‖ := by gcongr

private lemma q28 {N x : ℕ → ℕ}
    (hN : ∀ k, 1 ≤ N k) (hsep : ∀ k m, k ≠ m → (N k : ℝ) + 2 ≤ |(x m : ℝ) - (x k : ℝ)|)
    {k m : ℕ} (hkm : k ≠ m) {y : ℝ} (hy0 : 0 < y) (hy1 : y < 1) :
    ‖q6 N x k ((x m : ℂ) + Complex.I * (y : ℂ))‖ ≤ 1 / ((k : ℝ) + 2) ^ 2 := by
  set w : ℂ := ((x m : ℂ) + Complex.I * (y : ℂ)) - (x k : ℂ)
  have hre : w.re = (x m : ℝ) - (x k : ℝ) := by simp [w]
  have him : w.im = y := by simp [w]
  have hdist : (N k : ℝ) + 2 ≤ |w.re| := by rw [hre]; exact hsep k m hkm
  have hN1 : (1 : ℝ) ≤ (N k : ℝ) := by exact_mod_cast hN k
  have hre_sq : (N k : ℝ) + 1 ≤ w.re ^ 2 := by
    have : ((N k : ℝ) + 2) ^ 2 ≤ w.re ^ 2 := by
      rw [← sq_abs w.re]
      nlinarith
    nlinarith
  have hexp_le : w.im ^ 2 - w.re ^ 2 ≤ -(N k : ℝ) := by
    rw [him]
    nlinarith
  have hsqrt_le : Real.sqrt (N k) * Real.exp (-(N k : ℝ)) ≤ 1 := by
    have h1 : Real.sqrt (N k) ≤ (N k : ℝ) := by
      rw [Real.sqrt_le_left (Nat.cast_nonneg _)]
      nlinarith
    have h2 : (N k : ℝ) * Real.exp (-(N k : ℝ)) ≤ 1 := by
      rw [Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos _), one_mul]
      linarith [Real.add_one_le_exp (N k : ℝ)]
    exact (mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg _)).trans h2
  unfold q6
  change ‖((Real.sqrt (N k) / ((k : ℝ) + 2) ^ 2 : ℝ) : ℂ) *
      Complex.exp (-(w ^ 2)) * q5 (N k) w‖ ≤ _
  have hc_nn : 0 ≤ Real.sqrt (N k) / ((k : ℝ) + 2) ^ 2 := by positivity
  rw [norm_mul, norm_mul, Complex.norm_of_nonneg hc_nn, q9]
  calc (Real.sqrt (N k) / ((k : ℝ) + 2) ^ 2) * Real.exp (w.im ^ 2 - w.re ^ 2) * ‖q5 (N k) w‖
      ≤ (Real.sqrt (N k) / ((k : ℝ) + 2) ^ 2) * Real.exp (-(N k : ℝ)) * 1 := by
        gcongr
        exact q11 (hN k) (by rw [him]; exact hy0.le)
    _ = (1 / ((k : ℝ) + 2) ^ 2) * (Real.sqrt (N k) * Real.exp (-(N k : ℝ))) := by ring
    _ ≤ (1 / ((k : ℝ) + 2) ^ 2) * 1 := by gcongr
    _ = 1 / ((k : ℝ) + 2) ^ 2 := mul_one _

private lemma q29 (w : ℝ → ℝ)
    (hw : Tendsto w (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)) :
    ∃ N x : ℕ → ℕ,
      (∀ k : ℕ, ((k : ℝ) + 2) ^ 6 ≤ (N k : ℝ)) ∧
      (∀ k : ℕ, |w (1 / (N k : ℝ))| ≤ 1 / ((k : ℝ) + 2) ^ 4) ∧
      (∀ k : ℕ, N k + k + 2 ≤ x k) ∧
      (∀ k m : ℕ, k ≠ m → (N k : ℝ) + 2 ≤ |(x m : ℝ) - (x k : ℝ)|) := by
  have hex_M : ∀ k : ℕ, ∃ M : ℕ, 2 ≤ M ∧ ∀ n : ℕ, M ≤ n →
      |w (1 / (n : ℝ))| ≤ 1 / ((k : ℝ) + 2) ^ 4 := by
    intro k
    have hε : (0 : ℝ) < 1 / ((k : ℝ) + 2) ^ 4 := by positivity
    rw [Metric.tendsto_nhdsWithin_nhds] at hw
    obtain ⟨δ, hδ, hδ_prop⟩ := hw (1 / ((k : ℝ) + 2) ^ 4) hε
    obtain ⟨M₀, hM₀⟩ := exists_nat_gt (1 / δ)
    refine ⟨max M₀ 2, le_max_right _ _, fun n hn => ?_⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) := by
      have : (2 : ℕ) ≤ n := (le_max_right M₀ 2).trans hn
      exact_mod_cast (by omega : 0 < n)
    have hn_gt : 1 / δ < (n : ℝ) := hM₀.trans_le (by exact_mod_cast (le_max_left M₀ 2).trans hn)
    have hlt_δ : 1 / (n : ℝ) < δ := by
      rw [div_lt_iff₀ hn_pos]
      have h1 : 1 < (n : ℝ) * δ := by
        have := (div_lt_iff₀ hδ).mp hn_gt
        linarith
      linarith
    have hmem : 1 / (n : ℝ) ∈ Set.Ioi (0 : ℝ) := div_pos zero_lt_one hn_pos
    have hdist : dist (1 / (n : ℝ)) 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hmem]
      exact hlt_δ
    have hres := hδ_prop hmem hdist
    rw [Real.dist_eq, sub_zero] at hres
    exact hres.le
  choose M hM2 hM_prop using hex_M
  let N : ℕ → ℕ := Nat.rec (max (M 0) (2 ^ 6)) fun k prev =>
    max (prev + 1) (max (M (k + 1)) ((k + 3) ^ 6))
  have hN_mono : StrictMono N := strictMono_nat_of_lt_succ fun k => by
    show N k < max (N k + 1) (max (M (k + 1)) ((k + 3) ^ 6))
    omega
  have hN_ge_M : ∀ k, M k ≤ N k := by
    intro k
    cases k with
    | zero => exact le_max_left _ _
    | succ k => exact (le_max_left _ _).trans (le_max_right _ _)
  have hN_ge_pow_nat : ∀ k : ℕ, (k + 2) ^ 6 ≤ N k := by
    intro k
    cases k with
    | zero => exact le_max_right _ _
    | succ k => exact (le_max_right _ _).trans (le_max_right _ _)
  have hN_ge_pow : ∀ k : ℕ, ((k : ℝ) + 2) ^ 6 ≤ Nat.cast (N k) := by
    intro k
    have h : (((k + 2) ^ 6 : ℕ) : ℝ) ≤ Nat.cast (N k) := by exact_mod_cast hN_ge_pow_nat k
    simpa using h
  let x : ℕ → ℕ := Nat.rec (N 0 + 3) fun k prev => prev + N (k + 1) + k + 3
  have hx_step : ∀ k, x (k + 1) = x k + N (k + 1) + k + 3 := fun _ => rfl
  have hx_mono : StrictMono x := strictMono_nat_of_lt_succ fun k => by
    rw [hx_step]; omega
  have hx_ge : ∀ k, N k + k + 2 ≤ x k := by
    intro k
    cases k with
    | zero => show N 0 + 0 + 2 ≤ N 0 + 3; omega
    | succ k => rw [hx_step]; omega
  have hsep : ∀ k m : ℕ, k ≠ m →
      (Nat.cast (N k) : ℝ) + 2 ≤ |(Nat.cast (x m) : ℝ) - (Nat.cast (x k) : ℝ)| := by
    intro k m hkm
    rcases lt_or_gt_of_ne hkm with hlt | hgt
    · have h1 : x (k + 1) ≤ x m := hx_mono.monotone (Nat.succ_le_of_lt hlt)
      have h2 : N k < N (k + 1) := hN_mono (Nat.lt_succ_self k)
      have hnat : x k + N k + 2 ≤ x m := by
        rw [hx_step] at h1
        omega
      have hreal : (Nat.cast (x k) : ℝ) + (Nat.cast (N k) : ℝ) + 2 ≤ (Nat.cast (x m) : ℝ) := by
        exact_mod_cast hnat
      rw [abs_of_nonneg (by linarith)]
      linarith
    · cases k with
      | zero => omega
      | succ j =>
          have h1 : x m ≤ x j := hx_mono.monotone (Nat.le_of_lt_succ hgt)
          have hnat : x m + N (j + 1) + 2 ≤ x (j + 1) := by
            rw [hx_step]
            omega
          have hreal : (Nat.cast (x m) : ℝ) + (Nat.cast (N (j + 1)) : ℝ) + 2 ≤
              (Nat.cast (x (j + 1)) : ℝ) := by
            exact_mod_cast hnat
          rw [abs_of_nonpos (by linarith)]
          linarith
  exact ⟨N, x, hN_ge_pow, fun k => hM_prop k (N k) (hN_ge_M k), hx_ge, hsep⟩

private lemma q30 (w : ℝ → ℝ)
    (hw : Tendsto w (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)) :
    ∃ f : ℂ → ℂ, Differentiable ℂ f ∧ InH2Strip f ∧
      ∀ C : ℝ, ∃ z : ℂ, 0 < z.im ∧ z.im < 1 ∧
        C * |w (min z.im (1 - z.im))| * (min z.im (1 - z.im)) ^ (-(1 : ℝ) / 2) < ‖f z‖ := by
  obtain ⟨N, x, hN_pow, hw_le, hx_ge, hsep⟩ := q29 w hw
  have hN2 : ∀ k, 2 ≤ N k := fun k => by
    have h1 : (64 : ℝ) ≤ (N k : ℝ) := by
      have : (2 : ℝ) ^ 6 ≤ ((k : ℝ) + 2) ^ 6 :=
        pow_le_pow_left₀ (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) k]) 6
      linarith [hN_pow k]
    exact_mod_cast (show (2 : ℝ) ≤ (N k : ℝ) by linarith)
  have hN1 : ∀ k, 1 ≤ N k := fun k => by have := hN2 k; omega
  refine ⟨fun z => ∑' k, q6 N x k z, q25 hN1 hx_ge,
    q26 hN1 hx_ge, ?_⟩
  intro C
  obtain ⟨m₀, hm₀⟩ := exists_nat_gt (6 * max C 0)
  set m : ℕ := max m₀ 4
  have hm4 : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (le_max_right m₀ 4)
  have hmC : 6 * max C 0 < (m : ℝ) := hm₀.trans_le (by exact_mod_cast (le_max_left m₀ 4))
  have hNm_pos : (0 : ℝ) < (N m : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one (hN1 m))
  have hNm2 : (2 : ℝ) ≤ (N m : ℝ) := by exact_mod_cast hN2 m
  set y : ℝ := 1 / (N m : ℝ)
  set z : ℂ := (x m : ℂ) + Complex.I * (y : ℂ)
  have hz_im : z.im = y := by simp [z]
  have hy0 : 0 < y := div_pos zero_lt_one hNm_pos
  have hy_half : y ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hNm2
  have hy1 : y < 1 := by linarith
  have hmin : min z.im (1 - z.im) = y := by
    rw [hz_im, min_eq_left (by linarith)]
  have hrpow : y ^ (-(1 : ℝ) / 2) = Real.sqrt (N m) := by
    dsimp only [y]
    rw [one_div, Real.inv_rpow hNm_pos.le, neg_div, Real.rpow_neg hNm_pos.le, inv_inv,
      Real.sqrt_eq_rpow]
  have hsum_z : Summable (fun k => q6 N x k z) := q24 hN1 hx_ge z
  have hsplit : ∑' k, q6 N x k z =
      q6 N x m z + ∑' k, if k = m then (0 : ℂ) else q6 N x k z :=
    hsum_z.tsum_eq_add_tsum_ite m
  have hoff_le : ‖∑' k, if k = m then (0 : ℂ) else q6 N x k z‖ ≤ 1 := by
    have hle : ∀ k, ‖if k = m then (0 : ℂ) else q6 N x k z‖ ≤ 1 / ((k : ℝ) + 2) ^ 2 := by
      intro k
      by_cases hkm : k = m
      · simp [hkm]; positivity
      · rw [if_neg hkm]
        exact q28 hN1 hsep hkm hy0 hy1
    calc ‖∑' k, if k = m then (0 : ℂ) else q6 N x k z‖
        ≤ ∑' k, ‖if k = m then (0 : ℂ) else q6 N x k z‖ :=
          norm_tsum_le_tsum_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hle
            q3)
      _ ≤ ∑' k : ℕ, (1 : ℝ) / ((k : ℝ) + 2) ^ 2 :=
          (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hle
            q3).tsum_le_tsum hle q3
      _ ≤ 1 := q4
  have hdiag : Real.sqrt (N m) / (3 * ((m : ℝ) + 2) ^ 2) ≤ ‖q6 N x m z‖ :=
    q27 hN1 m
  have hfz_ge : Real.sqrt (N m) / (6 * ((m : ℝ) + 2) ^ 2) ≤ ‖∑' k, q6 N x k z‖ := by
    have hrev : ‖q6 N x m z‖ - ‖∑' k, if k = m then (0 : ℂ) else q6 N x k z‖ ≤
        ‖∑' k, q6 N x k z‖ := by
      rw [hsplit]
      have := norm_sub_norm_le (q6 N x m z) (-(∑' k, if k = m then (0 : ℂ) else q6 N x k z))
      simpa [sub_neg_eq_add] using this
    have hsqrt_ge : ((m : ℝ) + 2) ^ 3 ≤ Real.sqrt (N m) := by
      have hsq : (((m : ℝ) + 2) ^ 3) ^ 2 = ((m : ℝ) + 2) ^ 6 := by ring
      rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ ((m : ℝ) + 2) ^ 3), hsq]
      exact Real.sqrt_le_sqrt (hN_pow m)
    have hone_le : 1 ≤ Real.sqrt (N m) / (6 * ((m : ℝ) + 2) ^ 2) := by
      rw [one_le_div (by positivity)]
      nlinarith
    have hhalf : Real.sqrt (N m) / (3 * ((m : ℝ) + 2) ^ 2) =
        2 * (Real.sqrt (N m) / (6 * ((m : ℝ) + 2) ^ 2)) := by
      field_simp
      ring
    linarith
  refine ⟨z, by rw [hz_im]; exact hy0, by rw [hz_im]; exact hy1, ?_⟩
  rw [hmin, hrpow]
  have hlhs_le : C * |w y| * Real.sqrt (N m) ≤
      max C 0 * (1 / ((m : ℝ) + 2) ^ 4) * Real.sqrt (N m) := by
    have h1 : C ≤ max C 0 := le_max_left _ _
    have h2 : |w y| ≤ 1 / ((m : ℝ) + 2) ^ 4 := hw_le m
    have h3 : 0 ≤ max C 0 := le_max_right _ _
    have h4 : 0 ≤ Real.sqrt (N m) := Real.sqrt_nonneg _
    have hCmul : C * |w y| ≤ max C 0 * (1 / ((m : ℝ) + 2) ^ 4) := by
      calc C * |w y| ≤ max C 0 * |w y| := mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
        _ ≤ max C 0 * (1 / ((m : ℝ) + 2) ^ 4) := mul_le_mul_of_nonneg_left h2 h3
    exact mul_le_mul_of_nonneg_right hCmul h4
  have hstrict : max C 0 * (1 / ((m : ℝ) + 2) ^ 4) * Real.sqrt (N m) <
      Real.sqrt (N m) / (6 * ((m : ℝ) + 2) ^ 2) := by
    have hsqrt_pos : 0 < Real.sqrt (N m) := Real.sqrt_pos.mpr hNm_pos
    have hcoef : max C 0 * (1 / ((m : ℝ) + 2) ^ 4) < 1 / (6 * ((m : ℝ) + 2) ^ 2) := by
      have hden1 : (0 : ℝ) < ((m : ℝ) + 2) ^ 4 := by positivity
      have hden2 : (0 : ℝ) < 6 * ((m : ℝ) + 2) ^ 2 := by positivity
      rw [mul_one_div, div_lt_div_iff₀ hden1 hden2]
      have h6C : 6 * max C 0 < ((m : ℝ) + 2) ^ 2 := by nlinarith
      nlinarith [sq_pos_of_pos (by positivity : (0 : ℝ) < (m : ℝ) + 2)]
    calc max C 0 * (1 / ((m : ℝ) + 2) ^ 4) * Real.sqrt (N m)
        < (1 / (6 * ((m : ℝ) + 2) ^ 2)) * Real.sqrt (N m) :=
          mul_lt_mul_of_pos_right hcoef hsqrt_pos
      _ = Real.sqrt (N m) / (6 * ((m : ℝ) + 2) ^ 2) := by ring
  exact (hlhs_le.trans_lt hstrict).trans_le hfz_ge

theorem q31 : type_of% @OMA.S_mo_132243.main := by
  refine ⟨?_, q30⟩
  have hsqrt_tendsto : Tendsto Real.sqrt (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have h := (Real.continuous_sqrt.tendsto (0 : ℝ)).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    simpa using h
  obtain ⟨f, hf_diff, hf_H2, hf_viol⟩ := q30 Real.sqrt hsqrt_tendsto
  refine ⟨f, hf_diff, hf_H2, fun M => ?_⟩
  obtain ⟨z, hz0, hz1, hz_lt⟩ := hf_viol M
  refine ⟨z, hz0, hz1, ?_⟩
  have hd_pos : 0 < min z.im (1 - z.im) := lt_min hz0 (by linarith)
  have hprod : |Real.sqrt (min z.im (1 - z.im))| *
      (min z.im (1 - z.im)) ^ (-(1 : ℝ) / 2) = 1 := by
    rw [abs_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_eq_rpow, ← Real.rpow_add hd_pos]
    norm_num
  rw [mul_assoc, hprod, mul_one] at hz_lt
  exact hz_lt

end OMA.P_mo_132243

theorem OMA.solution : type_of% @OMA.S_mo_132243.main :=
  OMA.P_mo_132243.q31
