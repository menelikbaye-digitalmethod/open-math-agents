import OMAStatements.S_mo_191551
import Mathlib


namespace Port191551
open MeasureTheory
open scoped FourierTransform ContDiff

noncomputable def b : ContDiffBump (0:ℝ) := ⟨1/8, 1/4, by norm_num, by norm_num⟩

noncomputable def psiFun (j : ℤ) : ℝ → ℂ := fun ξ => ((b (ξ - j) : ℝ) : ℂ)

lemma psiFun_zero (j : ℤ) (ξ : ℝ) (h : 1/4 ≤ |ξ - j|) : psiFun j ξ = 0 := by
  unfold psiFun
  have : b (ξ - j) = 0 := by
    apply b.zero_of_le_dist
    simpa [Real.dist_eq, b] using h
  simp [this]

lemma psiFun_contDiff (j : ℤ) : ContDiff ℝ ∞ (psiFun j) := by
  have h1 : ContDiff ℝ ∞ (fun ξ : ℝ => b (ξ - j)) := b.contDiff.comp (contDiff_id.sub contDiff_const)
  exact Complex.ofRealCLM.contDiff.comp h1

lemma psiFun_compact (j : ℤ) : HasCompactSupport (psiFun j) := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (j:ℝ) (1/4))
  intro ξ hξ
  rw [Metric.mem_closedBall, Real.dist_eq]
  by_contra h
  push Not at h
  exact hξ (psiFun_zero j ξ h.le)

noncomputable def psi (j : ℤ) : SchwartzMap ℝ ℂ :=
  (psiFun_compact j).toSchwartzMap (psiFun_contDiff j)

lemma psi_apply (j : ℤ) (ξ : ℝ) : psi j ξ = ((b (ξ - j) : ℝ) : ℂ) := rfl

noncomputable def phi (j : ℤ) : SchwartzMap ℝ ℂ := 𝓕⁻ (psi j)

lemma fourier_phi (j : ℤ) : 𝓕 (phi j) = psi j := by
  unfold phi; simp

lemma phi_mod (l : ℤ) (x : ℝ) :
    phi l x = Complex.exp (2 * Real.pi * Complex.I * l * x) * phi 0 x := by
  unfold phi
  rw [SchwartzMap.fourierInv_coe, SchwartzMap.fourierInv_coe, Real.fourierInv_eq',
    Real.fourierInv_eq', ← integral_const_mul]
  conv_rhs => rw [← integral_sub_right_eq_self _ (l:ℝ)]
  congr 1
  ext v
  simp only [psi_apply, smul_eq_mul, Int.cast_zero, sub_zero]
  rw [← mul_assoc, ← Complex.exp_add]
  congr 2
  simp
  ring

lemma phi_mul_integral (n : ℤ) :
    ∫ x, phi n x * phi 0 x = ∫ η, ((b (η - n) * b η : ℝ) : ℂ) := by
  unfold phi
  rw [SchwartzMap.integral_fourierInv_mul_eq]
  congr 1
  ext η
  rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq_fourier_neg, ← SchwartzMap.fourier_coe]
  simp [psi_apply, b.neg]

lemma b_zero (t : ℝ) (h : 1/4 ≤ |t|) : b t = 0 := by
  apply b.zero_of_le_dist
  simpa [Real.dist_eq, b] using h

lemma b_ortho (n : ℤ) (hn : n ≠ 0) (η : ℝ) : b (η - n) * b η = 0 := by
  by_cases h : 1/4 ≤ |η|
  · rw [b_zero η h, mul_zero]
  · push Not at h
    have h1 : (1:ℝ) ≤ |(n:ℝ)| := by exact_mod_cast Int.one_le_abs hn
    have h2 : |(n:ℝ)| ≤ |η - n| + |η| := by
      have := abs_sub_le (n:ℝ) η 0
      simp only [sub_zero] at this
      rw [abs_sub_comm η n]
      linarith [this]
    rw [b_zero (η - n) (by linarith), zero_mul]

noncomputable def kap : ℝ := ∫ η, b η * b η

lemma bb_integrable : Integrable (fun η : ℝ => b η * b η) := by
  have hc : Continuous (fun η : ℝ => b η * b η) := b.continuous.mul b.continuous
  apply hc.integrable_of_hasCompactSupport
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:ℝ) (1/4))
  intro ξ hξ
  rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]
  by_contra h
  push Not at h
  apply hξ
  have : b ξ = 0 := by
    apply b.zero_of_le_dist
    simpa [Real.dist_eq, b] using h.le
  simp [this]

lemma kap_pos : 0 < kap := by
  unfold kap
  have hc : Continuous (fun η : ℝ => b η * b η) := b.continuous.mul b.continuous
  have hs : Function.support (fun η : ℝ => b η * b η) = Metric.ball 0 (1/4) := by
    ext η
    simp only [Function.mem_support, ne_eq, mul_self_eq_zero]
    have h := b.support_eq
    have h2 : b.rOut = 1/4 := rfl
    rw [h2] at h
    rw [← h]
    simp
  rw [integral_pos_iff_support_of_nonneg (fun η => mul_self_nonneg _)]
  · rw [hs]
    exact Metric.measure_ball_pos _ _ (by norm_num)
  · exact bb_integrable

noncomputable def e (n : ℤ) (x : ℝ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * n * x)

lemma I1 (n : ℤ) : ∫ x, e n x * (phi 0 x * phi 0 x) = if n = 0 then (kap : ℂ) else 0 := by
  have : ∀ x, e n x * (phi 0 x * phi 0 x) = phi n x * phi 0 x := by
    intro x; rw [phi_mod n x]; unfold e; ring
  simp_rw [this]
  rw [phi_mul_integral]
  split_ifs with h
  · subst h
    unfold kap
    rw [← integral_complex_ofReal]
    simp
  · simp [b_ortho n h]

lemma rs (n : ℕ) : ∃ a c : ℕ → ℂ, (∀ m, a m ^ 2 = 1) ∧ (∀ m, c m ^ 2 = 1) ∧
    ∀ z : ℂ, ‖z‖ = 1 → ‖∑ m ∈ Finset.range (2 ^ n), a m * z ^ m‖ ^ 2 +
      ‖∑ m ∈ Finset.range (2 ^ n), c m * z ^ m‖ ^ 2 = 2 ^ (n + 1) := by
  induction n with
  | zero =>
    refine ⟨fun _ => 1, fun _ => 1, by simp, by simp, fun z hz => ?_⟩
    simp; norm_num
  | succ n ih =>
    obtain ⟨a, c, ha, hc, h⟩ := ih
    refine ⟨fun m => if m < 2 ^ n then a m else c (m - 2 ^ n),
      fun m => if m < 2 ^ n then a m else - c (m - 2 ^ n), ?_, ?_, fun z hz => ?_⟩
    · intro m; dsimp only; split_ifs <;> simp [ha, hc]
    · intro m; dsimp only; split_ifs <;> simp [ha, hc]
    · have e1 : ∑ m ∈ Finset.range (2 ^ (n + 1)),
          (if m < 2 ^ n then a m else c (m - 2 ^ n)) * z ^ m =
          (∑ m ∈ Finset.range (2 ^ n), a m * z ^ m) +
            z ^ (2 ^ n) * ∑ m ∈ Finset.range (2 ^ n), c m * z ^ m := by
        rw [pow_succ, mul_two, Finset.sum_range_add, Finset.mul_sum]
        congr 1
        · exact Finset.sum_congr rfl fun m hm => by rw [if_pos (Finset.mem_range.1 hm)]
        · exact Finset.sum_congr rfl fun m hm => by
            rw [if_neg (by omega), Nat.add_sub_cancel_left, pow_add]; ring
      have e2 : ∑ m ∈ Finset.range (2 ^ (n + 1)),
          (if m < 2 ^ n then a m else - c (m - 2 ^ n)) * z ^ m =
          (∑ m ∈ Finset.range (2 ^ n), a m * z ^ m) -
            z ^ (2 ^ n) * ∑ m ∈ Finset.range (2 ^ n), c m * z ^ m := by
        rw [pow_succ, mul_two, Finset.sum_range_add, Finset.mul_sum, sub_eq_add_neg,
          ← Finset.sum_neg_distrib]
        congr 1
        · exact Finset.sum_congr rfl fun m hm => by rw [if_pos (Finset.mem_range.1 hm)]
        · exact Finset.sum_congr rfl fun m hm => by
            rw [if_neg (by omega), Nat.add_sub_cancel_left, pow_add]; ring
      rw [e1, e2]
      have h1 : ‖z ^ (2 ^ n) * ∑ m ∈ Finset.range (2 ^ n), c m * z ^ m‖ =
          ‖∑ m ∈ Finset.range (2 ^ n), c m * z ^ m‖ := by
        rw [norm_mul, norm_pow, hz, one_pow, one_mul]
      have := parallelogram_law_with_norm ℂ (∑ m ∈ Finset.range (2 ^ n), a m * z ^ m)
        (z ^ (2 ^ n) * ∑ m ∈ Finset.range (2 ^ n), c m * z ^ m)
      rw [h1] at this
      rw [pow_succ 2 (n + 1), ← h z hz]
      nlinarith [this]

open OMA.S_mo_191551

noncomputable def fN (N : ℕ) : SchwartzMap ℝ ℂ := ∑ j ∈ Finset.range N, phi (j:ℤ)

def EE (j : ℤ) : Set ℝ := Set.Ioo ((j:ℝ) - 1/2) (j + 1/2)

def SS (N : ℕ) : Finset ℤ := (Finset.range N).map Nat.castEmbedding

noncomputable def cc (N : ℕ) (a : ℕ → ℂ) (j k : ℤ) : ℂ :=
  if j ∈ SS N ∧ k ∈ SS N then a (j + k).toNat / 2 else 0

lemma fourier_fN (N : ℕ) (ξ : ℝ) :
    𝓕 (fN N : ℝ → ℂ) ξ = ∑ j ∈ Finset.range N, ((b (ξ - j) : ℝ) : ℂ) := by
  rw [← SchwartzMap.fourier_coe]
  unfold fN
  rw [FourierTransform.fourier_sum]
  simp [fourier_phi, sum_apply, psi_apply]

lemma piece_fN (N i : ℕ) (hi : i < N) : piece (fN N) (EE i) = phi i := by
  unfold piece
  have key : (EE (i:ℤ)).indicator (𝓕 (fN N : ℝ → ℂ)) = (psi i : ℝ → ℂ) := by
    ext ξ
    by_cases hξ : ξ ∈ EE i
    · rw [Set.indicator_of_mem hξ, fourier_fN, Finset.sum_eq_single i]
      · simp [psi_apply]
      · intro j _ hj
        have : b (ξ - j) = 0 := by
          apply b_zero
          simp only [EE, Set.mem_Ioo, Int.cast_natCast] at hξ
          have h1 : (1:ℝ) ≤ |(i:ℝ) - j| := by
            have : (i:ℤ) - j ≠ 0 := by omega
            exact_mod_cast Int.one_le_abs this
          have h2 : |ξ - i| < 1/2 := by rw [abs_lt]; constructor <;> linarith [hξ.1, hξ.2]
          have h3 : |(i:ℝ) - j| ≤ |ξ - i| + |ξ - j| := by
            have := abs_sub_le (i:ℝ) ξ j
            rw [abs_sub_comm (i:ℝ) ξ] at this
            exact this
          linarith
        simp [this]
      · intro h; exact absurd (Finset.mem_range.2 hi) h
    · rw [Set.indicator_of_notMem hξ, psi_apply]
      have : b (ξ - (i:ℝ)) = 0 := by
        apply b_zero
        simp only [EE, Set.mem_Ioo, not_and, not_lt, Int.cast_natCast] at hξ ⊢
        by_cases h : (i:ℝ) - 1/2 < ξ
        · have := hξ h
          rw [le_abs]; left; linarith
        · rw [le_abs]; right; push Not at h; linarith
      simp [this]
  rw [key, ← SchwartzMap.fourierInv_coe]
  rfl

lemma op_fN (N : ℕ) (a : ℕ → ℂ) (x : ℝ) :
    op EE EE (cc N a) (fN N) (fN N) x =
      ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N, a (j + k) / 2 * (phi j x * phi k x) := by
  unfold op
  rw [tsum_eq_sum (s := SS N)]
  · rw [SS, Finset.sum_map]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [tsum_eq_sum (s := SS N)]
    · rw [SS, Finset.sum_map]
      refine Finset.sum_congr rfl fun k hk => ?_
      simp only [Nat.castEmbedding_apply]
      rw [piece_fN N j (Finset.mem_range.1 hj), piece_fN N k (Finset.mem_range.1 hk)]
      have : cc N a j k = a (j+k) / 2 := by
        unfold cc
        rw [if_pos]
        · norm_cast
        · simp only [SS, Finset.mem_map, Finset.mem_range, Nat.castEmbedding_apply, Nat.cast_inj,
            exists_eq_right]
          exact ⟨Finset.mem_range.1 hj, Finset.mem_range.1 hk⟩
      rw [this]; ring
    · intro k hk; simp [cc, hk]
  · intro j hj; simp [cc, hj]

lemma e_add (m n : ℤ) (x : ℝ) : e (m + n) x = e m x * e n x := by
  unfold e; rw [← Complex.exp_add]; congr 1; push_cast; ring

lemma norm_e (n : ℤ) (x : ℝ) : ‖e n x‖ = 1 := by
  unfold e
  rw [show (2 * Real.pi * Complex.I * n * x : ℂ) = ((2 * Real.pi * n * x : ℝ) : ℂ) * Complex.I by
    push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

lemma integrable_term (n : ℤ) (C : ℂ) :
    Integrable (fun x => C * (e n x * (phi 0 x * phi 0 x))) := by
  have h : Integrable (fun x => phi n x * phi 0 x) :=
    (phi n).integrable.mul_bdd (phi 0).continuous.aestronglyMeasurable
      (Filter.Eventually.of_forall (SchwartzMap.norm_le_seminorm ℝ (phi 0)))
  have h2 : (fun x => C * (e n x * (phi 0 x * phi 0 x))) = fun x => C * (phi n x * phi 0 x) := by
    ext x; rw [phi_mod n x]; unfold e; ring
  rw [h2]; exact h.const_mul C

lemma op_fN' (N : ℕ) (a : ℕ → ℂ) (x : ℝ) :
    op EE EE (cc N a) (fN N) (fN N) x =
      ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N,
        a (j + k) / 2 * (e ((j:ℤ) + k) x * (phi 0 x * phi 0 x)) := by
  rw [op_fN]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  rw [phi_mod j x, phi_mod k x, e_add]
  unfold e
  ring

lemma op_integrable (N : ℕ) (a : ℕ → ℂ) :
    Integrable (fun x => op EE EE (cc N a) (fN N) (fN N) x) := by
  simp_rw [op_fN']
  exact integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ => integrable_term _ _

noncomputable def uu (M : ℕ) (a : ℕ → ℂ) (x : ℝ) : ℂ := ∑ m ∈ Finset.range M, a m * e (-(m:ℤ)) x

lemma uu_eq (M : ℕ) (a : ℕ → ℂ) (x : ℝ) :
    uu M a x = ∑ m ∈ Finset.range M, a m * (e (-1) x) ^ m := by
  unfold uu
  refine Finset.sum_congr rfl fun m _ => ?_
  unfold e
  rw [← Complex.exp_nat_mul]
  congr 2
  push_cast
  ring

lemma int_op_u (N M : ℕ) (a : ℕ → ℂ) (ha : ∀ m, a m ^ 2 = 1) (hM : 2 * N ≤ M) :
    ∫ x, op EE EE (cc N a) (fN N) (fN N) x * uu M a x = (N:ℂ) ^ 2 * kap / 2 := by
  have h1 : ∀ x, op EE EE (cc N a) (fN N) (fN N) x * uu M a x =
      ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N, ∑ m ∈ Finset.range M,
        (a (j + k) / 2 * a m) * (e ((j:ℤ) + k - m) x * (phi 0 x * phi 0 x)) := by
    intro x
    rw [op_fN']
    unfold uu
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [sub_eq_add_neg ((j:ℤ) + k), e_add ((j:ℤ) + k)]
    ring
  simp_rw [h1]
  rw [integral_finsetSum _ (fun j _ => integrable_finsetSum _ fun k _ =>
    integrable_finsetSum _ fun m _ => integrable_term _ _)]
  have h2 : ∀ j ∈ Finset.range N, ∫ x, ∑ k ∈ Finset.range N, ∑ m ∈ Finset.range M,
        (a (j + k) / 2 * a m) * (e ((j:ℤ) + k - m) x * (phi 0 x * phi 0 x)) =
        (N:ℂ) * kap / 2 := by
    intro j hj
    rw [integral_finsetSum _ (fun k _ => integrable_finsetSum _ fun m _ => integrable_term _ _)]
    have h3 : ∀ k ∈ Finset.range N, ∫ x, ∑ m ∈ Finset.range M,
        (a (j + k) / 2 * a m) * (e ((j:ℤ) + k - m) x * (phi 0 x * phi 0 x)) = (kap:ℂ) / 2 := by
      intro k hk
      rw [integral_finsetSum _ (fun m _ => integrable_term _ _)]
      rw [Finset.sum_eq_single (j + k)]
      · rw [integral_const_mul, I1, if_pos (by push_cast; ring)]
        have := ha (j + k)
        linear_combination (kap:ℂ) / 2 * this
      · intro m _ hm
        rw [integral_const_mul, I1, if_neg (by omega), mul_zero]
      · intro h
        exact absurd (Finset.mem_range.2 (by
          have := Finset.mem_range.1 hj; have := Finset.mem_range.1 hk; omega)) h
    rw [Finset.sum_congr rfl h3]
    simp
    ring
  rw [Finset.sum_congr rfl h2]
  simp
  ring

lemma int_fN (N : ℕ) : ∫ x, ‖fN N x‖ ^ 2 = N * kap := by
  rw [← SchwartzMap.integral_norm_sq_fourier]
  have h1 : ∀ ξ, ‖𝓕 (fN N) ξ‖ ^ 2 = ∑ j ∈ Finset.range N, b (ξ - j) * b (ξ - j) := by
    intro ξ
    rw [SchwartzMap.fourier_coe, fourier_fN, ← Complex.ofReal_sum, Complex.norm_real,
      Real.norm_eq_abs, sq_abs, sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mul_sum, Finset.sum_eq_single j]
    · intro l _ hl
      have := b_ortho ((l:ℤ) - j) (by omega) (ξ - j)
      rw [mul_comm]
      convert this using 3
      push_cast
      ring
    · intro h; exact absurd hj h
  simp_rw [h1]
  rw [integral_finsetSum (f := fun (j:ℕ) (ξ:ℝ) => b (ξ - j) * b (ξ - j)) (Finset.range N)
    (fun j _ => bb_integrable.comp_sub_right (j:ℝ))]
  have h2 : ∀ j ∈ Finset.range N, ∫ ξ, b (ξ - j) * b (ξ - j) = kap := by
    intro j _
    exact integral_sub_right_eq_self (fun η => b η * b η) (j:ℝ)
  rw [Finset.sum_congr rfl h2]
  simp

lemma EE_disj : Pairwise fun i j : ℤ => Disjoint (EE i) (EE j) := by
  intro i j hij
  rw [Set.disjoint_left]
  intro x hx hy
  simp only [EE, Set.mem_Ioo] at hx hy
  have h1 : (i:ℝ) - j < 1 := by linarith [hx.1, hx.2, hy.1, hy.2]
  have h2 : (j:ℝ) - i < 1 := by linarith [hx.1, hx.2, hy.1, hy.2]
  have h1' : i - j < 1 := by exact_mod_cast h1
  have h2' : j - i < 1 := by exact_mod_cast h2
  exact hij (by omega)

lemma cc_bound (N : ℕ) (a : ℕ → ℂ) (ha : ∀ m, a m ^ 2 = 1) (j k : ℤ) : ‖cc N a j k‖ < 1 := by
  unfold cc
  split_ifs
  · have h := ha (j+k).toNat
    have h2 : ‖a (j+k).toNat‖ = 1 := by
      have : ‖a (j+k).toNat‖ ^ 2 = 1 := by rw [← norm_pow, h, norm_one]
      nlinarith [norm_nonneg (a (j+k).toNat)]
    have h3 : ‖(2:ℂ)‖ = 2 := by simp
    rw [norm_div, h2, h3]; norm_num
  · simp

end Port191551

open Port191551 OMA.S_mo_191551 MeasureTheory

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_191551.main) := by
  rintro ⟨A, hA⟩
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt ((4 * (A:ℝ)) ^ 2) (one_lt_two)
  obtain ⟨a, c, ha, hc, h⟩ := rs (n + 1)
  have key := hA EE EE (fun j => measurableSet_Ioo) (fun j => measurableSet_Ioo) EE_disj EE_disj
    (cc (2 ^ n) a) (cc_bound _ a ha) (fN (2 ^ n)) (fN (2 ^ n))
  have hA0 : 0 ≤ (A:ℝ) := A.2
  rw [← ofReal_integral_norm_eq_lintegral_enorm (op_integrable _ a),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at key
  rw [int_fN, mul_assoc, Real.mul_self_sqrt (by have := kap_pos; positivity)] at key
  push_cast at key
  have hu : ∀ x, ‖uu (2 ^ (n + 1)) a x‖ ≤ Real.sqrt (2 ^ (n + 2)) := by
    intro x
    apply Real.le_sqrt_of_sq_le
    rw [uu_eq]
    have := h (e (-1) x) (norm_e _ _)
    nlinarith [sq_nonneg ‖∑ m ∈ Finset.range (2 ^ (n + 1)), c m * e (-1) x ^ m‖]
  have hlow : ((2:ℝ) ^ n) ^ 2 * kap / 2 ≤
      (∫ x, ‖op EE EE (cc (2 ^ n) a) (fN (2 ^ n)) (fN (2 ^ n)) x‖) * Real.sqrt (2 ^ (n + 2)) := by
    have h1 := int_op_u (2 ^ n) (2 ^ (n + 1)) a ha (by rw [pow_succ]; omega)
    have h2 : ‖∫ x, op EE EE (cc (2 ^ n) a) (fN (2 ^ n)) (fN (2 ^ n)) x * uu (2 ^ (n + 1)) a x‖
        ≤ ∫ x, ‖op EE EE (cc (2 ^ n) a) (fN (2 ^ n)) (fN (2 ^ n)) x‖ *
          Real.sqrt (2 ^ (n + 2)) := by
      refine (norm_integral_le_integral_norm _).trans ?_
      apply integral_mono_of_nonneg (Filter.Eventually.of_forall fun x => norm_nonneg _)
        ((op_integrable _ a).norm.mul_const _)
      exact Filter.Eventually.of_forall fun x => by
        simp only [norm_mul]
        exact mul_le_mul_of_nonneg_left (hu x) (norm_nonneg _)
    rw [h1, integral_mul_const] at h2
    have h3 : ‖(((2 ^ n : ℕ) : ℂ)) ^ 2 * (kap : ℂ) / 2‖ = ((2:ℝ) ^ n) ^ 2 * kap / 2 := by
      have : (((2 ^ n : ℕ) : ℂ)) ^ 2 * (kap : ℂ) / 2 = (((2:ℝ) ^ n) ^ 2 * kap / 2 : ℝ) := by
        push_cast; ring
      rw [this, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (by have := kap_pos; positivity)]
    rw [h3] at h2
    exact h2
  have hs : Real.sqrt (2 ^ (n + 2)) = 2 * Real.sqrt (2 ^ n) := by
    rw [pow_add, mul_comm, show ((2:ℝ) ^ 2) = 2 * 2 by norm_num,
      Real.sqrt_mul (by norm_num), Real.sqrt_mul_self (by norm_num)]
  have hT : (0:ℝ) < 2 ^ n := by positivity
  have hs2 : Real.sqrt (2 ^ n) * Real.sqrt (2 ^ n) = 2 ^ n := Real.mul_self_sqrt hT.le
  have hs0 : 0 < Real.sqrt (2 ^ n) := Real.sqrt_pos.2 hT
  have hk := kap_pos
  rw [hs] at hlow
  generalize Real.sqrt (2 ^ n) = s at *
  generalize (2:ℝ) ^ n = T at *
  generalize (∫ x, ‖op EE EE (cc (2 ^ n) a) (fN (2 ^ n)) (fN (2 ^ n)) x‖) = J at *
  have h5 : T ^ 2 * kap / 2 ≤ A * (T * kap) * (2 * s) :=
    hlow.trans (mul_le_mul_of_nonneg_right key (by positivity))
  have h6 : T ≤ 4 * s * A := by
    by_contra hc'
    push Not at hc'
    nlinarith [mul_pos (mul_pos hT hk) (sub_pos.2 hc')]
  have h7 : s ≤ 4 * A := by
    by_contra hc'
    push Not at hc'
    nlinarith [mul_pos hs0 (sub_pos.2 hc')]
  nlinarith
