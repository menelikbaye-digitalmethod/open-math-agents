import OMAStatements.S_mo_164456

namespace OMA.P_mo_164456

open OMA.S_mo_164456 WeakDual
open scoped TensorProduct NNReal

private abbrev D : Set ℂ := Metric.closedBall (0 : ℂ) 1

private def coord : discAlgebra :=
  ⟨⟨fun ζ => (ζ : ℂ), continuous_subtype_val⟩, ⟨id, differentiableOn_id, fun _ => rfl⟩⟩

private lemma norm_one_discAlgebra : ‖(1 : discAlgebra)‖ = 1 := by
  change ‖(1 : C(D, ℂ))‖ = 1
  exact norm_one

private lemma norm_coord : ‖coord‖ = 1 := by
  change ‖(coord : C(D, ℂ))‖ = 1
  apply le_antisymm
  · exact (ContinuousMap.norm_le _ zero_le_one).mpr fun ζ => by
      simpa [coord] using mem_closedBall_zero_iff.mp ζ.2
  · have h := ContinuousMap.norm_coe_le_norm (coord : C(D, ℂ)) ⟨1, by simp⟩
    simpa [coord] using h

private noncomputable def peak (w : ℂ) : discAlgebra :=
  (2 : ℂ)⁻¹ • (1 + star w • coord)

private lemma peak_apply (w : ℂ) (ζ : D) :
    ((peak w : discAlgebra) : C(D, ℂ)) ζ = (2 : ℂ)⁻¹ * (1 + star w * (ζ : ℂ)) :=
  rfl

private lemma norm_peak {w : ℂ} (hw : ‖w‖ = 1) : ‖peak w‖ = 1 := by
  change ‖((peak w : discAlgebra) : C(D, ℂ))‖ = 1
  apply le_antisymm
  · refine (ContinuousMap.norm_le _ zero_le_one).mpr fun ζ => ?_
    rw [peak_apply, norm_mul, norm_inv, Complex.norm_ofNat]
    have hζ : ‖(ζ : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.mp ζ.2
    have h1 : ‖(1 : ℂ) + star w * (ζ : ℂ)‖ ≤ 2 := by
      calc ‖(1 : ℂ) + star w * (ζ : ℂ)‖
          ≤ ‖(1 : ℂ)‖ + ‖star w * (ζ : ℂ)‖ := norm_add_le _ _
        _ = 1 + ‖w‖ * ‖(ζ : ℂ)‖ := by rw [norm_one, norm_mul, norm_star]
        _ ≤ 1 + 1 * 1 := by rw [hw]; linarith
        _ = 2 := by norm_num
    linarith
  · have hw_mem : w ∈ D := by simp [hw]
    have hval := ContinuousMap.norm_coe_le_norm ((peak w : discAlgebra) : C(D, ℂ)) ⟨w, hw_mem⟩
    rw [peak_apply] at hval
    have hmul : star w * w = 1 := by
      rw [RCLike.star_def, Complex.conj_mul', hw]
      norm_num
    rw [hmul] at hval
    have h1 : ‖(2 : ℂ)⁻¹ * (1 + 1)‖ = 1 := by norm_num
    rwa [h1] at hval

private lemma eq_one_of_norm_le_one_of_norm_one_add {a : ℂ}
    (ha : ‖a‖ ≤ 1) (h1a : ‖1 + a‖ = 2) : a = 1 := by
  have ha2 : a.re * a.re + a.im * a.im ≤ 1 := by
    have h : ‖a‖ ^ 2 ≤ 1 ^ 2 := sq_le_sq' (by linarith [norm_nonneg a]) ha
    rw [Complex.sq_norm, Complex.normSq_apply] at h
    linarith
  have h1a2 : (1 + a.re) * (1 + a.re) + a.im * a.im = 4 := by
    have h : ‖1 + a‖ ^ 2 = 2 ^ 2 := by rw [h1a]
    rw [Complex.sq_norm, Complex.normSq_apply] at h
    simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im, zero_add] at h
    linarith
  apply Complex.ext <;> simp only [Complex.one_re, Complex.one_im] <;> nlinarith

private lemma aeval_coord_apply (P : Polynomial ℂ) (ζ : D) :
    ((Polynomial.aeval coord P : discAlgebra) : C(D, ℂ)) ζ = P.eval (ζ : ℂ) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add, Polynomial.eval_add]
    exact congrArg₂ (· + ·) hp hq
  | monomial n a =>
    simp only [Polynomial.aeval_monomial, Polynomial.eval_monomial, Algebra.algebraMap_eq_smul_one]
    change (a • ((1 : discAlgebra) : C(D, ℂ)) * ((coord : C(D, ℂ)) ^ n)) ζ = a * (ζ : ℂ) ^ n
    simp [coord]

private lemma exists_poly_approx_radial {g : ℂ → ℂ} {p : FormalMultilinearSeries ℂ ℂ ℂ}
    (hp : HasFPowerSeriesOnBall g p 0 (1 : ℝ≥0))
    {r : ℝ≥0} (hr_lt_one : r < 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ P : Polynomial ℂ, ∀ ζ : D, ‖g (((r : ℝ) : ℂ) * (ζ : ℂ)) - P.eval (ζ : ℂ)‖ < ε := by
  have hr_lt_rad : (r : ENNReal) < p.radius :=
    lt_of_lt_of_le (ENNReal.coe_lt_coe.mpr hr_lt_one) hp.r_le
  have hsum : Summable (fun n => ‖p n‖ * (r : ℝ) ^ n) := p.summable_norm_mul_pow hr_lt_rad
  have htend := Metric.tendsto_atTop.mp hsum.hasSum.tendsto_sum_nat ε hε
  obtain ⟨N, hN⟩ := htend
  have htail : ∑' m, ‖p (m + N)‖ * (r : ℝ) ^ (m + N) < ε := by
    have hsplit := hsum.sum_add_tsum_nat_add N
    have hdist := hN N le_rfl
    rw [Real.dist_eq] at hdist
    have hnn : 0 ≤ ∑' m, ‖p (m + N)‖ * (r : ℝ) ^ (m + N) :=
      tsum_nonneg fun m => mul_nonneg (norm_nonneg _) (pow_nonneg r.2 _)
    have heq : (∑ i ∈ Finset.range N, ‖p i‖ * (r : ℝ) ^ i) - (∑' i, ‖p i‖ * (r : ℝ) ^ i) =
        -(∑' m, ‖p (m + N)‖ * (r : ℝ) ^ (m + N)) := by linarith
    rw [heq, abs_neg, abs_of_nonneg hnn] at hdist
    exact hdist
  let P : Polynomial ℂ :=
    ∑ n ∈ Finset.range N, Polynomial.C (((r : ℝ) : ℂ) ^ n * p n (fun _ => 1)) * Polynomial.X ^ n
  refine ⟨P, fun ζ => ?_⟩
  have hζ : ‖(ζ : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.mp ζ.2
  set z : ℂ := ((r : ℝ) : ℂ) * (ζ : ℂ) with hz_def
  have hz_norm : ‖z‖ ≤ (r : ℝ) := by
    rw [hz_def, norm_mul, Complex.norm_real, NNReal.norm_eq]
    nlinarith [r.2]
  have hz_eball : z ∈ Metric.eball (0 : ℂ) ((1 : ℝ≥0) : ENNReal) := by
    rw [Metric.mem_eball, edist_zero_right, enorm_eq_nnnorm, ENNReal.coe_lt_coe]
    have hr1 : (r : ℝ) < 1 := hr_lt_one
    exact show ‖z‖ < 1 from lt_of_le_of_lt hz_norm hr1
  have hz_hasSum : HasSum (fun n => p n fun _ => z) (g z) := by
    simpa using hp.hasSum hz_eball
  have hterm : ∀ n, p n (fun _ => z) = (((r : ℝ) : ℂ) ^ n * p n (fun _ => 1)) * (ζ : ℂ) ^ n := by
    intro n
    have hsmul : (fun _ : Fin n => z) = fun _ => z • (1 : ℂ) := by ext; simp
    rw [hsmul, ContinuousMultilinearMap.map_smul_univ]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, hz_def, mul_pow]
    ring
  have hPeval : P.eval (ζ : ℂ) = ∑ n ∈ Finset.range N, p n (fun _ => z) := by
    simp only [P, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, hterm]
  have hterm_norm : ∀ n, ‖p n (fun _ => z)‖ ≤ ‖p n‖ * (r : ℝ) ^ n := by
    intro n
    calc ‖p n (fun _ => z)‖
        ≤ ‖p n‖ * ∏ _i : Fin n, ‖z‖ := ContinuousMultilinearMap.le_opNorm _ _
      _ = ‖p n‖ * ‖z‖ ^ n := by simp
      _ ≤ ‖p n‖ * (r : ℝ) ^ n := by gcongr
  have hsplit := hz_hasSum.summable.sum_add_tsum_nat_add N
  rw [hz_hasSum.tsum_eq, ← hPeval] at hsplit
  have hdiff : g z - P.eval (ζ : ℂ) = ∑' m, p (m + N) (fun _ => z) := by
    rw [← hsplit]; ring
  rw [hdiff]
  have hsum_tail_bound : Summable (fun m => ‖p (m + N)‖ * (r : ℝ) ^ (m + N)) :=
    hsum.comp_injective (add_left_injective N)
  have hsum_tail_norm : Summable (fun m => ‖p (m + N) (fun _ => z)‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => hterm_norm (m + N)) hsum_tail_bound
  calc ‖∑' m, p (m + N) (fun _ => z)‖
      ≤ ∑' m, ‖p (m + N) (fun _ => z)‖ := norm_tsum_le_tsum_norm hsum_tail_norm
    _ ≤ ∑' m, ‖p (m + N)‖ * (r : ℝ) ^ (m + N) :=
        hsum_tail_norm.tsum_le_tsum (fun m => hterm_norm (m + N)) hsum_tail_bound
    _ < ε := htail

private lemma exists_poly_approx (f : discAlgebra) {ε : ℝ} (hε : 0 < ε) :
    ∃ P : Polynomial ℂ, ‖f - Polynomial.aeval coord P‖ < ε := by
  rcases f.2 with ⟨g, hg_diff, hg_eq⟩
  have hg_cont : ContinuousOn g D := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hfun : D.domRestrict g = f.1 := funext hg_eq
    rw [hfun]
    exact f.1.continuous
  have hg_dc : DiffContOnCl ℂ g (Metric.ball (0 : ℂ) (1 : ℝ≥0)) := by
    refine ⟨?_, ?_⟩
    · simpa using hg_diff
    · simpa [D, closure_ball (0 : ℂ) one_ne_zero] using hg_cont
  have huc : UniformContinuous f.1 :=
    CompactSpace.uniformContinuous_of_continuous f.1.continuous
  obtain ⟨δ, hδ, hδ_prop⟩ := Metric.uniformContinuous_iff.mp huc (ε / 3) (by linarith)
  set r : ℝ := 1 - min (1 / 2) (δ / 2)
  have hr_pos : 0 < r := by
    have : min (1 / 2 : ℝ) (δ / 2) ≤ 1 / 2 := min_le_left _ _
    linarith
  have hr_lt_one : r < 1 := by
    have : 0 < min (1 / 2 : ℝ) (δ / 2) := lt_min (by norm_num) (by linarith)
    linarith
  have h1r_lt : 1 - r < δ := by
    have : min (1 / 2 : ℝ) (δ / 2) ≤ δ / 2 := min_le_right _ _
    linarith
  let r_nn : ℝ≥0 := ⟨r, hr_pos.le⟩
  obtain ⟨P, hP⟩ := exists_poly_approx_radial (hg_dc.hasFPowerSeriesOnBall zero_lt_one)
    (show r_nn < 1 from hr_lt_one) (show 0 < ε / 3 by linarith)
  refine ⟨P, ?_⟩
  have hle : ‖f - Polynomial.aeval coord P‖ ≤ 2 * ε / 3 := by
    change ‖((f - Polynomial.aeval coord P : discAlgebra) : C(D, ℂ))‖ ≤ 2 * ε / 3
    refine (ContinuousMap.norm_le _ (by linarith)).mpr fun ζ => ?_
    have hζ : ‖(ζ : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.mp ζ.2
    set z : ℂ := (r : ℂ) * (ζ : ℂ) with hz_def
    have hz_norm : ‖z‖ ≤ r := by
      rw [hz_def, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
      nlinarith
    have hz_mem : z ∈ D := by
      rw [D, mem_closedBall_zero_iff]
      linarith
    have hdist_z : dist (⟨z, hz_mem⟩ : D) ζ < δ := by
      rw [Subtype.dist_eq, dist_eq_norm]
      have hsub : z - (ζ : ℂ) = ((r - 1 : ℝ) : ℂ) * (ζ : ℂ) := by
        rw [hz_def]; push_cast; ring
      rw [hsub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith)]
      nlinarith
    have hrad : ‖f.1 ⟨z, hz_mem⟩ - f.1 ζ‖ < ε / 3 := by
      simpa [dist_eq_norm] using hδ_prop hdist_z
    have hps : ‖g z - P.eval (ζ : ℂ)‖ < ε / 3 := hP ζ
    have heq_apply : ((f - Polynomial.aeval coord P : discAlgebra) : C(D, ℂ)) ζ =
        f.1 ζ - P.eval (ζ : ℂ) := by
      change f.1 ζ - ((Polynomial.aeval coord P : discAlgebra) : C(D, ℂ)) ζ = _
      rw [aeval_coord_apply]
    rw [heq_apply]
    have hgz : g z = f.1 ⟨z, hz_mem⟩ := hg_eq ⟨z, hz_mem⟩
    calc ‖f.1 ζ - P.eval (ζ : ℂ)‖
        = ‖(f.1 ζ - f.1 ⟨z, hz_mem⟩) + (g z - P.eval (ζ : ℂ))‖ := by rw [hgz]; ring_nf
      _ ≤ ‖f.1 ζ - f.1 ⟨z, hz_mem⟩‖ + ‖g z - P.eval (ζ : ℂ)‖ := norm_add_le _ _
      _ = ‖f.1 ⟨z, hz_mem⟩ - f.1 ζ‖ + ‖g z - P.eval (ζ : ℂ)‖ := by rw [norm_sub_rev]
      _ ≤ ε / 3 + ε / 3 := by linarith
      _ = 2 * ε / 3 := by ring
  linarith

private lemma algHom_eq_eval_of_norm_le (φ : discAlgebra →ₐ[ℂ] ℂ) (w : D)
    (hcoord : φ coord = (w : ℂ)) (hnorm : ∀ f : discAlgebra, ‖φ f‖ ≤ ‖f‖)
    (f : discAlgebra) : φ f = f.1 w := by
  have hzero : ‖φ f - f.1 w‖ = 0 := by
    apply le_antisymm _ (norm_nonneg _)
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨P, hP⟩ := exists_poly_approx f (half_pos hε)
    have hφP : φ (Polynomial.aeval coord P) = P.eval (w : ℂ) := by
      rw [← Polynomial.aeval_algHom_apply, hcoord, Polynomial.aeval_def]
      exact Polynomial.eval₂_id
    have hfeP : ((Polynomial.aeval coord P : discAlgebra) : C(D, ℂ)) w = P.eval (w : ℂ) :=
      aeval_coord_apply P w
    have h1 : ‖φ f - P.eval (w : ℂ)‖ ≤ ‖f - Polynomial.aeval coord P‖ := by
      rw [← hφP, ← map_sub]
      exact hnorm _
    have h2 : ‖P.eval (w : ℂ) - f.1 w‖ ≤ ‖f - Polynomial.aeval coord P‖ := by
      rw [norm_sub_rev, ← hfeP]
      exact ContinuousMap.norm_coe_le_norm ((f - Polynomial.aeval coord P : discAlgebra) : C(D, ℂ)) w
    calc ‖φ f - f.1 w‖
        = ‖(φ f - P.eval (w : ℂ)) + (P.eval (w : ℂ) - f.1 w)‖ := by ring_nf
      _ ≤ ‖φ f - P.eval (w : ℂ)‖ + ‖P.eval (w : ℂ) - f.1 w‖ := norm_add_le _ _
      _ ≤ ‖f - Polynomial.aeval coord P‖ + ‖f - Polynomial.aeval coord P‖ := add_le_add h1 h2
      _ ≤ 0 + ε := by linarith
  exact sub_eq_zero.mp (norm_eq_zero.mp hzero)

private noncomputable def rou (N k : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (N : ℂ))

private lemma norm_rou (N k : ℕ) : ‖rou N k‖ = 1 := by
  have h : 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) / (N : ℂ) =
      (((2 * Real.pi * (k : ℝ) / (N : ℝ) : ℝ) : ℂ)) * Complex.I := by
    push_cast; ring
  rw [rou, h, Complex.norm_exp_ofReal_mul_I]

private lemma rou_mem_D (N k : ℕ) : rou N k ∈ D := by
  simp [norm_rou]

private lemma sum_rou_pow {N m : ℕ} (hm1 : 1 ≤ m) (hmN : m < N) :
    ∑ k ∈ Finset.range N, (rou N k) ^ m = 0 := by
  have hNpos : 0 < N := lt_of_le_of_lt (Nat.zero_le _) (lt_of_lt_of_le (Nat.zero_lt_of_lt hm1) hmN.le)
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hNpos)
  set r : ℂ := Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) / (N : ℂ)) with hr_def
  have hpow : ∀ k : ℕ, (rou N k) ^ m = r ^ k := by
    intro k
    rw [rou, hr_def, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
    congr 1
    ring
  simp_rw [hpow]
  have hrN : r ^ N = 1 := by
    rw [hr_def, ← Complex.exp_nat_mul]
    have harg : (N : ℂ) * (2 * Real.pi * Complex.I * (m : ℂ) / (N : ℂ)) =
        (m : ℂ) * (2 * Real.pi * Complex.I) := by
      field_simp [hN0]
    rw [harg]
    exact Complex.exp_nat_mul_two_pi_mul_I m
  have hr_ne : r ≠ 1 := by
    intro h1
    rw [hr_def, Complex.exp_eq_one_iff] at h1
    obtain ⟨n, hn⟩ := h1
    have h2piI : (2 : ℂ) * Real.pi * Complex.I ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have hdiv : (m : ℂ) / (N : ℂ) = (n : ℂ) := by
      apply mul_left_cancel₀ h2piI
      calc (2 * (Real.pi : ℂ) * Complex.I) * ((m : ℂ) / (N : ℂ))
          = 2 * Real.pi * Complex.I * (m : ℂ) / (N : ℂ) := by ring
        _ = (n : ℂ) * (2 * Real.pi * Complex.I) := hn
        _ = (2 * Real.pi * Complex.I) * (n : ℂ) := by ring
    have hmul : (m : ℂ) = (n : ℂ) * (N : ℂ) := (div_eq_iff hN0).mp hdiv
    have hmulR : (m : ℝ) = (n : ℝ) * (N : ℝ) := by
      exact_mod_cast hmul
    have hmulZ : (m : ℤ) = n * (N : ℤ) := by
      exact_mod_cast hmulR
    have hn_pos : 0 < n := by
      by_contra hle
      push Not at hle
      have : n * (N : ℤ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hle (by positivity)
      omega
    have : (N : ℤ) ≤ n * (N : ℤ) := by nlinarith
    omega
  rw [geom_sum_eq hr_ne, hrN, sub_self, zero_div]

private lemma sum_poly_rou {P : Polynomial ℂ} {N : ℕ} (hN : P.natDegree + 1 < N) :
    ∑ k ∈ Finset.range N, P.eval (rou N k) * rou N k = 0 := by
  have h1 : ∀ k, P.eval (rou N k) * rou N k =
      ∑ j ∈ Finset.range (P.natDegree + 1), P.coeff j * (rou N k) ^ (j + 1) := by
    intro k
    rw [Polynomial.eval_eq_sum_range, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [pow_succ, mul_assoc]
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun j hj => ?_
  rw [← Finset.mul_sum]
  have hj_lt : j < P.natDegree + 1 := Finset.mem_range.mp hj
  rw [sum_rou_pow (by omega) (by omega), mul_zero]

private lemma tendsto_avg_discAlgebra (f : discAlgebra) :
    Filter.Tendsto
      (fun N : ℕ => ((N : ℂ)⁻¹) * ∑ k ∈ Finset.range N, f.1 ⟨rou N k, rou_mem_D N k⟩ * rou N k)
      Filter.atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨P, hP⟩ := exists_poly_approx f hε
  refine ⟨P.natDegree + 2, fun N hN => ?_⟩
  rw [dist_zero_right]
  have hNpos : 0 < N := by omega
  have hNposR : (0 : ℝ) < N := Nat.cast_pos.mpr hNpos
  have hP0 : ∑ k ∈ Finset.range N, P.eval (rou N k) * rou N k = 0 :=
    sum_poly_rou (by omega)
  have hsub : ∑ k ∈ Finset.range N, f.1 ⟨rou N k, rou_mem_D N k⟩ * rou N k =
      ∑ k ∈ Finset.range N, (f.1 ⟨rou N k, rou_mem_D N k⟩ - P.eval (rou N k)) * rou N k := by
    have : ∑ k ∈ Finset.range N, (f.1 ⟨rou N k, rou_mem_D N k⟩ - P.eval (rou N k)) * rou N k =
        (∑ k ∈ Finset.range N, f.1 ⟨rou N k, rou_mem_D N k⟩ * rou N k) -
        (∑ k ∈ Finset.range N, P.eval (rou N k) * rou N k) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [this, hP0, sub_zero]
  rw [hsub, norm_mul, norm_inv, Complex.norm_natCast]
  calc (N : ℝ)⁻¹ * ‖∑ k ∈ Finset.range N, (f.1 ⟨rou N k, rou_mem_D N k⟩ - P.eval (rou N k)) * rou N k‖
      ≤ (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N,
          ‖(f.1 ⟨rou N k, rou_mem_D N k⟩ - P.eval (rou N k)) * rou N k‖ := by
        gcongr
        exact norm_sum_le _ _
    _ ≤ (N : ℝ)⁻¹ * ∑ _k ∈ Finset.range N, ‖f - Polynomial.aeval coord P‖ := by
        gcongr with k _
        rw [norm_mul, norm_rou, mul_one, ← aeval_coord_apply P ⟨rou N k, rou_mem_D N k⟩]
        exact ContinuousMap.norm_coe_le_norm
          ((f - Polynomial.aeval coord P : discAlgebra) : C(D, ℂ)) ⟨rou N k, rou_mem_D N k⟩
    _ = ‖f - Polynomial.aeval coord P‖ := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
          inv_mul_cancel_left₀ (ne_of_gt hNposR)]
    _ < ε := hP

private lemma main_aux :
    ¬ ∃ (B : Type) (_ : CStarAlgebra B)
      (ι : TensorProduct ℂ discAlgebra discAlgebra →ₐ[ℂ] B),
      DenseRange ι ∧ ∀ f g : discAlgebra, ‖ι (f ⊗ₜ[ℂ] g)‖ = ‖f‖ * ‖g‖ := by
  rintro ⟨B, hCStar, ι, hι_dense, hι_cross⟩
  -- B is commutative because ι has dense range from the commutative algebra A ⊗ A
  have hcomm : ∀ a b : B, a * b = b * a := by
    have h1 : ∀ x : TensorProduct ℂ discAlgebra discAlgebra, ∀ b : B, ι x * b = b * ι x := by
      intro x
      have heq : Set.EqOn (fun b : B => ι x * b) (fun b : B => b * ι x) (Set.range ι) := by
        rintro _ ⟨y, rfl⟩
        dsimp only
        rw [← map_mul, ← map_mul, mul_comm x y]
      have hfun := (continuous_const.mul continuous_id).ext_on hι_dense
        (continuous_id.mul continuous_const) heq
      exact fun b => congrFun hfun b
    intro a b
    have heq : Set.EqOn (fun a : B => a * b) (fun a : B => b * a) (Set.range ι) := by
      rintro _ ⟨x, rfl⟩
      exact h1 x b
    have hfun := (continuous_id.mul continuous_const).ext_on hι_dense
      (continuous_const.mul continuous_id) heq
    exact congrFun hfun a
  let _ : CommCStarAlgebra B := { hCStar with mul_comm := hcomm }
  -- Nontriviality and norm of 1 in B
  have hnorm_one_B : ‖(1 : B)‖ = 1 := by
    have h1 : (1 : B) = ι ((1 : discAlgebra) ⊗ₜ[ℂ] (1 : discAlgebra)) := by
      change (1 : B) = ι 1
      exact (map_one ι).symm
    rw [h1, hι_cross, norm_one_discAlgebra, mul_one]
  have _ : Nontrivial B := nontrivial_of_ne 1 0 fun h => by
    rw [h, norm_zero] at hnorm_one_B
    norm_num at hnorm_one_B
  -- Gelfand transform gives norm-attaining characters and ‖χ a‖ ≤ ‖a‖
  have hchar_le : ∀ (χ : characterSpace ℂ B) (a : B), ‖χ a‖ ≤ ‖a‖ := by
    intro χ a
    have hiso := (gelfandTransform_isometry B).norm_map_of_map_zero (map_zero _) a
    rw [← hiso]
    exact ContinuousMap.norm_coe_le_norm (gelfandTransform ℂ B a) χ
  have hexists_char : ∀ a : B, ∃ χ : characterSpace ℂ B, ‖χ a‖ = ‖a‖ := by
    intro a
    obtain ⟨χ₀, _, hmax⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
      ((gelfandTransform ℂ B a).continuous.norm.continuousOn)
    refine ⟨χ₀, le_antisymm (hchar_le χ₀ a) ?_⟩
    have hiso := (gelfandTransform_isometry B).norm_map_of_map_zero (map_zero _) a
    rw [← hiso]
    exact (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun χ => hmax (Set.mem_univ χ)
  set u : B := ι (coord ⊗ₜ[ℂ] 1) with hu_def
  set v : B := ι (1 ⊗ₜ[ℂ] coord) with hv_def
  have hnu : ‖u‖ = 1 := by rw [hu_def, hι_cross, norm_coord, norm_one_discAlgebra, mul_one]
  have hnv : ‖v‖ = 1 := by rw [hv_def, hι_cross, norm_one_discAlgebra, norm_coord, one_mul]
  -- Peak-function argument: for every w on the unit circle, some character sends u ↦ w and v ↦ 1
  have hexists_peak : ∀ (w : ℂ), ‖w‖ = 1 →
      ∃ χ : characterSpace ℂ B, χ u = w ∧ χ v = 1 := by
    intro w hw
    have hnorm_p : ‖ι (peak w ⊗ₜ[ℂ] peak 1)‖ = 1 := by
      rw [hι_cross, norm_peak hw, norm_peak (by simp), mul_one]
    obtain ⟨χ, hχ⟩ := hexists_char (ι (peak w ⊗ₜ[ℂ] peak 1))
    rw [hnorm_p] at hχ
    have hsplit : peak w ⊗ₜ[ℂ] peak 1 =
        (peak w ⊗ₜ[ℂ] (1 : discAlgebra)) * ((1 : discAlgebra) ⊗ₜ[ℂ] peak 1) := by
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    have hχ_left : χ (ι (peak w ⊗ₜ[ℂ] (1 : discAlgebra))) = (2 : ℂ)⁻¹ * (1 + star w * χ u) := by
      have hι_left : ι (peak w ⊗ₜ[ℂ] (1 : discAlgebra)) = (2 : ℂ)⁻¹ • (1 + star w • u) := by
        change (ι.comp Algebra.TensorProduct.includeLeft) (peak w) = _
        simp only [peak, map_smul, map_add, map_one]
        rfl
      rw [hι_left, map_smul, map_add, map_one, map_smul, smul_eq_mul, smul_eq_mul]
    have hχ_right : χ (ι ((1 : discAlgebra) ⊗ₜ[ℂ] peak 1)) = (2 : ℂ)⁻¹ * (1 + χ v) := by
      have hι_right : ι ((1 : discAlgebra) ⊗ₜ[ℂ] peak 1) = (2 : ℂ)⁻¹ • (1 + v) := by
        change (ι.comp Algebra.TensorProduct.includeRight) (peak 1) = _
        simp only [peak, star_one, one_smul, map_smul, map_add, map_one]
        rfl
      rw [hι_right, map_smul, map_add, map_one, smul_eq_mul]
    have hprod : ‖(2 : ℂ)⁻¹ * (1 + star w * χ u)‖ * ‖(2 : ℂ)⁻¹ * (1 + χ v)‖ = 1 := by
      rw [hsplit, map_mul, map_mul, norm_mul, hχ_left, hχ_right] at hχ
      exact hχ
    have hχu_le : ‖χ u‖ ≤ 1 := hnu ▸ hchar_le χ u
    have hχv_le : ‖χ v‖ ≤ 1 := hnv ▸ hchar_le χ v
    have hswu_le : ‖star w * χ u‖ ≤ 1 := by
      rw [norm_mul, norm_star, hw, one_mul]; exact hχu_le
    have hL_le : ‖(2 : ℂ)⁻¹ * (1 + star w * χ u)‖ ≤ 1 := by
      rw [norm_mul, norm_inv, Complex.norm_ofNat]
      have : ‖(1 : ℂ) + star w * χ u‖ ≤ 2 := by
        calc ‖(1 : ℂ) + star w * χ u‖ ≤ ‖(1 : ℂ)‖ + ‖star w * χ u‖ := norm_add_le _ _
          _ ≤ 1 + 1 := by rw [norm_one]; linarith
          _ = 2 := by norm_num
      linarith
    have hR_le : ‖(2 : ℂ)⁻¹ * (1 + χ v)‖ ≤ 1 := by
      rw [norm_mul, norm_inv, Complex.norm_ofNat]
      have : ‖(1 : ℂ) + χ v‖ ≤ 2 := by
        calc ‖(1 : ℂ) + χ v‖ ≤ ‖(1 : ℂ)‖ + ‖χ v‖ := norm_add_le _ _
          _ ≤ 1 + 1 := by rw [norm_one]; linarith
          _ = 2 := by norm_num
      linarith
    have hL_eq : ‖(2 : ℂ)⁻¹ * (1 + star w * χ u)‖ = 1 := by
      nlinarith [norm_nonneg ((2 : ℂ)⁻¹ * (1 + star w * χ u)),
        norm_nonneg ((2 : ℂ)⁻¹ * (1 + χ v))]
    have hR_eq : ‖(2 : ℂ)⁻¹ * (1 + χ v)‖ = 1 := by
      nlinarith [norm_nonneg ((2 : ℂ)⁻¹ * (1 + star w * χ u)),
        norm_nonneg ((2 : ℂ)⁻¹ * (1 + χ v))]
    rw [norm_mul, norm_inv, Complex.norm_ofNat] at hL_eq hR_eq
    have hswu_eq : star w * χ u = 1 := eq_one_of_norm_le_one_of_norm_one_add hswu_le (by linarith)
    have hχv_eq : χ v = 1 := eq_one_of_norm_le_one_of_norm_one_add hχv_le (by linarith)
    have hχu_eq : χ u = w := by
      have hmul : w * star w = 1 := by
        rw [RCLike.star_def, Complex.mul_conj', hw]; norm_num
      calc χ u = 1 * χ u := (one_mul _).symm
        _ = (w * star w) * χ u := by rw [hmul]
        _ = w * (star w * χ u) := mul_assoc _ _ _
        _ = w * 1 := by rw [hswu_eq]
        _ = w := mul_one _
    exact ⟨χ, hχu_eq, hχv_eq⟩
  -- Choose χ_w for every w on the unit circle and evaluate χ_w on elementary tensors
  let χ_of (w : ℂ) (hw : ‖w‖ = 1) : characterSpace ℂ B :=
    Classical.choose (hexists_peak w hw)
  have hχ_of_u : ∀ (w : ℂ) (hw : ‖w‖ = 1), χ_of w hw u = w :=
    fun w hw => (Classical.choose_spec (hexists_peak w hw)).1
  have hχ_of_v : ∀ (w : ℂ) (hw : ‖w‖ = 1), χ_of w hw v = 1 :=
    fun w hw => (Classical.choose_spec (hexists_peak w hw)).2
  have hχ_of_tmul : ∀ (w : ℂ) (hw : ‖w‖ = 1) (f g : discAlgebra),
      χ_of w hw (ι (f ⊗ₜ[ℂ] g)) = f.1 ⟨w, by simp [hw]⟩ * g.1 ⟨1, by simp⟩ := by
    intro w hw f g
    let φ₁ : discAlgebra →ₐ[ℂ] ℂ :=
      (CharacterSpace.equivAlgHom (χ_of w hw)).comp (ι.comp Algebra.TensorProduct.includeLeft)
    let φ₂ : discAlgebra →ₐ[ℂ] ℂ :=
      (CharacterSpace.equivAlgHom (χ_of w hw)).comp (ι.comp Algebra.TensorProduct.includeRight)
    have hφ₁ : φ₁ f = f.1 ⟨w, by simp [hw]⟩ := by
      refine algHom_eq_eval_of_norm_le φ₁ ⟨w, by simp [hw]⟩ ?_ ?_ f
      · exact hχ_of_u w hw
      · intro h
        calc ‖φ₁ h‖ = ‖χ_of w hw (ι (h ⊗ₜ[ℂ] 1))‖ := rfl
          _ ≤ ‖ι (h ⊗ₜ[ℂ] (1 : discAlgebra))‖ := hchar_le _ _
          _ = ‖h‖ * ‖(1 : discAlgebra)‖ := hι_cross h 1
          _ = ‖h‖ := by rw [norm_one_discAlgebra, mul_one]
    have hφ₂ : φ₂ g = g.1 ⟨1, by simp⟩ := by
      refine algHom_eq_eval_of_norm_le φ₂ ⟨1, by simp⟩ ?_ ?_ g
      · exact hχ_of_v w hw
      · intro h
        calc ‖φ₂ h‖ = ‖χ_of w hw (ι (1 ⊗ₜ[ℂ] h))‖ := rfl
          _ ≤ ‖ι ((1 : discAlgebra) ⊗ₜ[ℂ] h)‖ := hchar_le _ _
          _ = ‖(1 : discAlgebra)‖ * ‖h‖ := hι_cross 1 h
          _ = ‖h‖ := by rw [norm_one_discAlgebra, one_mul]
    have hsplit : f ⊗ₜ[ℂ] g = (f ⊗ₜ[ℂ] (1 : discAlgebra)) * ((1 : discAlgebra) ⊗ₜ[ℂ] g) := by
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    rw [hsplit, map_mul, map_mul]
    exact congrArg₂ (· * ·) hφ₁ hφ₂
  -- Root-of-unity averages vanish on ι(x) for every x ∈ A ⊗ A
  let avg (a : B) (N : ℕ) : ℂ :=
    ((N : ℂ)⁻¹) * ∑ k ∈ Finset.range N, χ_of (rou N k) (norm_rou N k) a * rou N k
  have havg_tendsto : ∀ x : TensorProduct ℂ discAlgebra discAlgebra,
      Filter.Tendsto (fun N => avg (ι x) N) Filter.atTop (nhds 0) := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero =>
      have : (fun N => avg (ι 0) N) = fun _ => 0 := by
        ext N; simp [avg]
      rw [this]
      exact tendsto_const_nhds
    | tmul f g =>
      have hfun : (fun N : ℕ => avg (ι (f ⊗ₜ[ℂ] g)) N) =
          fun N : ℕ => g.1 ⟨1, by simp⟩ *
            (((N : ℂ)⁻¹) * ∑ k ∈ Finset.range N, f.1 ⟨rou N k, rou_mem_D N k⟩ * rou N k) := by
        ext N
        simp only [avg, hχ_of_tmul]
        rw [← mul_assoc, mul_comm (g.1 ⟨1, by simp⟩), mul_assoc]
        congr 1
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by ring
      rw [hfun]
      simpa using (tendsto_avg_discAlgebra f).const_mul (g.1 ⟨1, by simp⟩)
    | add x y hx hy =>
      have hfun : (fun N => avg (ι (x + y)) N) = fun N => avg (ι x) N + avg (ι y) N := by
        ext N
        simp only [avg, map_add, add_mul, Finset.sum_add_distrib, mul_add]
      rw [hfun]
      simpa using hx.add hy
  -- Contradiction on star u via DenseRange ι
  obtain ⟨x, hx⟩ := Metric.mem_closure_range_iff.mp (hι_dense (star u)) (1 / 2) (by norm_num)
  rw [dist_eq_norm] at hx
  have htx := Metric.tendsto_atTop.mp (havg_tendsto x) (1 / 4) (by norm_num)
  obtain ⟨N₀, hN₀⟩ := htx
  let N : ℕ := max N₀ 1
  have hN1 : 1 ≤ N := le_max_right _ _
  have hNposR : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hN0C : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have havg_x : ‖avg (ι x) N‖ < 1 / 4 := by
    simpa [dist_zero_right] using hN₀ N (le_max_left _ _)
  have havg_star : avg (star u) N = 1 := by
    simp only [avg]
    have hterm : ∀ k, χ_of (rou N k) (norm_rou N k) (star u) * rou N k = 1 := by
      intro k
      rw [map_star, hχ_of_u (rou N k) (norm_rou N k), RCLike.star_def, Complex.conj_mul', norm_rou]
      norm_num
    simp_rw [hterm]
    simp [Finset.sum_const, nsmul_eq_mul, inv_mul_cancel₀ hN0C]
  have havg_diff : ‖avg (star u) N - avg (ι x) N‖ ≤ ‖star u - ι x‖ := by
    have hsub : avg (star u) N - avg (ι x) N =
        ((N : ℂ)⁻¹) * ∑ k ∈ Finset.range N,
          χ_of (rou N k) (norm_rou N k) (star u - ι x) * rou N k := by
      simp only [avg, map_sub, sub_mul, Finset.sum_sub_distrib, mul_sub]
    rw [hsub, norm_mul, norm_inv, Complex.norm_natCast]
    calc (N : ℝ)⁻¹ * ‖∑ k ∈ Finset.range N,
            χ_of (rou N k) (norm_rou N k) (star u - ι x) * rou N k‖
        ≤ (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N,
            ‖χ_of (rou N k) (norm_rou N k) (star u - ι x) * rou N k‖ := by
          gcongr
          exact norm_sum_le _ _
      _ ≤ (N : ℝ)⁻¹ * ∑ _k ∈ Finset.range N, ‖star u - ι x‖ := by
          gcongr with k _
          rw [norm_mul, norm_rou, mul_one]
          exact hchar_le _ _
      _ = ‖star u - ι x‖ := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
            inv_mul_cancel_left₀ (ne_of_gt hNposR)]
  have h1_lt : (1 : ℝ) < 3 / 4 := by
    calc (1 : ℝ) = ‖(1 : ℂ)‖ := norm_one.symm
      _ = ‖avg (star u) N‖ := by rw [havg_star]
      _ = ‖(avg (star u) N - avg (ι x) N) + avg (ι x) N‖ := by ring_nf
      _ ≤ ‖avg (star u) N - avg (ι x) N‖ + ‖avg (ι x) N‖ := norm_add_le _ _
      _ < 1 / 2 + 1 / 4 := by linarith
      _ = 3 / 4 := by norm_num
  linarith

end OMA.P_mo_164456

theorem OMA.solution : type_of% @OMA.S_mo_164456.main :=
  OMA.P_mo_164456.main_aux
