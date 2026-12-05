import OMAStatements.S_mo_116682
import Mathlib

open Filter Set MeasureTheory
open scoped BigOperators Topology

namespace MO116682Proof

open OMA.S_mo_116682

/-! ### 1. Reciprocal Gamma function: smoothness, functional equation, and growth bounds -/

noncomputable def invGamma (s : ℝ) : ℝ := (Real.Gamma s)⁻¹

lemma invGamma_eq_complex_re (s : ℝ) :
    invGamma s = ((Complex.Gamma (s : ℂ))⁻¹).re := by
  unfold invGamma
  rw [Complex.Gamma_ofReal]
  have h : ((Real.Gamma s : ℂ)⁻¹) = (((Real.Gamma s)⁻¹ : ℝ) : ℂ) := by
    simp
  rw [h, Complex.ofReal_re]

lemma hasDerivAt_comp_real {g f : ℝ → ℝ} {g' f' x : ℝ}
    (hg : HasDerivAt g g' x) (hf : HasDerivAt f f' (g x)) :
    HasDerivAt (fun t => f (g t)) (f' * g') x :=
  hf.comp x hg

lemma contDiff_invGamma : ContDiff ℝ 2 invGamma := by
  have hc : ContDiff ℝ (2 : ℕ∞) (fun x : ℝ => ((Complex.Gamma (x : ℂ))⁻¹).re) :=
    (Complex.differentiable_one_div_Gamma.contDiff (n := (2 : ℕ∞))).real_of_complex
  have hfun : (fun x : ℝ => ((Complex.Gamma (x : ℂ))⁻¹).re) = invGamma :=
    funext fun x => (invGamma_eq_complex_re x).symm
  rwa [hfun] at hc

lemma differentiable_invGamma : Differentiable ℝ invGamma :=
  contDiff_invGamma.differentiable (by decide)

lemma continuous_invGamma : Continuous invGamma :=
  differentiable_invGamma.continuous

lemma continuous_deriv_invGamma : Continuous (deriv invGamma) :=
  contDiff_invGamma.continuous_deriv (by decide)

lemma invGamma_eq_mul_add_one (s : ℝ) : invGamma s = s * invGamma (s + 1) := by
  have hc := Complex.one_div_Gamma_eq_self_mul_one_div_Gamma_add_one (s : ℂ)
  have hre := congrArg Complex.re hc
  have h1 : ((Complex.Gamma (s : ℂ))⁻¹).re = invGamma s := (invGamma_eq_complex_re s).symm
  have h2 : ((s : ℂ) * (Complex.Gamma ((s : ℂ) + 1))⁻¹).re = s * invGamma (s + 1) := by
    have hs1 : ((s : ℂ) + 1) = (((s + 1 : ℝ) : ℂ)) := by push_cast; rfl
    rw [hs1, Complex.Gamma_ofReal]
    have hinv : ((Real.Gamma (s + 1) : ℂ)⁻¹) = (((Real.Gamma (s + 1))⁻¹ : ℝ) : ℂ) := by simp
    rw [hinv, ← Complex.ofReal_mul, Complex.ofReal_re]
    rfl
  rw [h1, h2] at hre
  exact hre

lemma hasDerivAt_invGamma_add_one (s : ℝ) :
    HasDerivAt (fun t : ℝ => invGamma (t + 1)) (deriv invGamma (s + 1)) s := by
  have h1 : HasDerivAt invGamma (deriv invGamma (s + 1)) (s + 1) :=
    (differentiable_invGamma (s + 1)).hasDerivAt
  have h2 : HasDerivAt (fun t : ℝ => t + 1) 1 s := (hasDerivAt_id s).add_const 1
  exact (hasDerivAt_comp_real h2 h1).congr_deriv (by ring)

lemma deriv_invGamma_eq (s : ℝ) :
    deriv invGamma s = invGamma (s + 1) + s * deriv invGamma (s + 1) := by
  have hL : HasDerivAt invGamma (deriv invGamma s) s := (differentiable_invGamma s).hasDerivAt
  have hL' : HasDerivAt (fun t : ℝ => t * invGamma (t + 1)) (deriv invGamma s) s :=
    hL.congr_of_eventuallyEq (Eventually.of_forall fun t => (invGamma_eq_mul_add_one t).symm)
  have hR : HasDerivAt (fun t : ℝ => t * invGamma (t + 1))
      (1 * invGamma (s + 1) + s * deriv invGamma (s + 1)) s :=
    (hasDerivAt_id s).mul (hasDerivAt_invGamma_add_one s)
  simpa using hL'.unique hR

lemma invGamma_bounds_Ici_one :
    ∃ M0 M1 : ℝ, 0 ≤ M0 ∧ 0 ≤ M1 ∧
      ∀ t : ℝ, 1 ≤ t → |invGamma t| ≤ M0 ∧ |deriv invGamma t| ≤ M1 + t * M0 := by
  obtain ⟨M0, hM0⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (continuous_invGamma.continuousOn (s := Set.Icc (1 : ℝ) 2))
  obtain ⟨M1, hM1⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (continuous_deriv_invGamma.continuousOn (s := Set.Icc (1 : ℝ) 2))
  have hM0_nn : 0 ≤ max M0 0 := le_max_right _ _
  have hM1_nn : 0 ≤ max M1 0 := le_max_right _ _
  refine ⟨max M0 0, max M1 0, hM0_nn, hM1_nn, ?_⟩
  have hbase : ∀ n : ℕ, ∀ r ∈ Set.Icc (1 : ℝ) 2,
      |invGamma (r + (n : ℝ))| ≤ max M0 0 ∧
      |deriv invGamma (r + (n : ℝ))| ≤ max M1 0 + (n : ℝ) * max M0 0 := by
    intro n
    induction n with
    | zero =>
      intro r hr
      simp only [Nat.cast_zero, add_zero, zero_mul]
      exact ⟨le_trans (by simpa [Real.norm_eq_abs] using hM0 r hr) (le_max_left _ _),
        le_trans (by simpa [Real.norm_eq_abs] using hM1 r hr) (le_max_left _ _)⟩
    | succ n ih =>
      intro r hr
      obtain ⟨h0, h1⟩ := ih r hr
      set u : ℝ := r + (n : ℝ)
      have hu1 : 1 ≤ u := by
        have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
        linarith [hr.1]
      have hu_pos : 0 < u := by linarith
      have hstep : r + ((n + 1 : ℕ) : ℝ) = u + 1 := by push_cast; ring
      rw [hstep]
      have hinv_eq : invGamma (u + 1) = invGamma u / u := by
        have h := invGamma_eq_mul_add_one u
        field_simp [hu_pos.ne']
        linarith
      have hder_eq : deriv invGamma (u + 1) = (deriv invGamma u - invGamma (u + 1)) / u := by
        have h := deriv_invGamma_eq u
        field_simp [hu_pos.ne']
        linarith
      have h0' : |invGamma (u + 1)| ≤ max M0 0 := by
        rw [hinv_eq, abs_div, abs_of_pos hu_pos]
        calc |invGamma u| / u ≤ |invGamma u| / 1 := by
              exact div_le_div_of_nonneg_left (abs_nonneg _) zero_lt_one hu1
          _ = |invGamma u| := div_one _
          _ ≤ max M0 0 := h0
      have h1' : |deriv invGamma (u + 1)| ≤ max M1 0 + ((n + 1 : ℕ) : ℝ) * max M0 0 := by
        rw [hder_eq, abs_div, abs_of_pos hu_pos]
        calc |deriv invGamma u - invGamma (u + 1)| / u
            ≤ |deriv invGamma u - invGamma (u + 1)| / 1 := by
              exact div_le_div_of_nonneg_left (abs_nonneg _) zero_lt_one hu1
          _ = |deriv invGamma u - invGamma (u + 1)| := div_one _
          _ ≤ |deriv invGamma u| + |invGamma (u + 1)| := abs_sub _ _
          _ ≤ (max M1 0 + (n : ℝ) * max M0 0) + max M0 0 := add_le_add h1 h0'
          _ = max M1 0 + ((n + 1 : ℕ) : ℝ) * max M0 0 := by push_cast; ring
      exact ⟨h0', h1'⟩
  intro t ht
  set n : ℕ := Nat.floor (t - 1)
  have hn_le : (n : ℝ) ≤ t - 1 := Nat.floor_le (by linarith)
  have hlt : t - 1 < (n : ℝ) + 1 := Nat.lt_floor_add_one (t - 1)
  set r : ℝ := t - (n : ℝ)
  have hr : r ∈ Set.Icc (1 : ℝ) 2 := ⟨by linarith, by linarith⟩
  have htr : r + (n : ℝ) = t := by ring
  obtain ⟨h0, h1⟩ := hbase n r hr
  rw [htr] at h0 h1
  refine ⟨h0, le_trans h1 ?_⟩
  have hn_le_t : (n : ℝ) ≤ t := by linarith
  nlinarith

lemma invGamma_bounds_shift (ν : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧
      ∀ m : ℕ, ∀ μ ∈ Set.Icc (ν - 1 / 2) (ν + 1 / 2),
        |invGamma ((m : ℝ) + μ + 1)| ≤ B ∧
        |deriv invGamma ((m : ℝ) + μ + 1)| ≤ B * ((m : ℝ) + 1) := by
  obtain ⟨M0, M1, hM0, hM1, hIci⟩ := invGamma_bounds_Ici_one
  set K : ℕ := Nat.ceil (|ν| + 1)
  have hK : |ν| + 1 ≤ (K : ℝ) := Nat.le_ceil _
  set L : ℝ := ν - 1 / 2 + 1
  set U : ℝ := (K : ℝ) + ν + 3 / 2
  obtain ⟨C0, hC0⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (continuous_invGamma.continuousOn (s := Set.Icc L U))
  obtain ⟨C1, hC1⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (continuous_deriv_invGamma.continuousOn (s := Set.Icc L U))
  set B : ℝ := max (max M0 (M1 + (|ν| + 3 / 2) * M0)) (max (max C0 0) (max C1 0))
  have hB_nn : 0 ≤ B := le_trans (le_trans hM0 (le_max_left _ _)) (le_max_left _ _)
  refine ⟨B, hB_nn, fun m μ hμ => ?_⟩
  have hμ_abs : |μ| ≤ |ν| + 1 / 2 := by
    rw [abs_le]
    have h1 := neg_abs_le ν
    have h2 := le_abs_self ν
    constructor <;> linarith [hμ.1, hμ.2]
  by_cases hmK : K ≤ m
  · have ht1 : 1 ≤ (m : ℝ) + μ + 1 := by
      have hmK' : (K : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hmK
      have h3 := neg_abs_le μ
      linarith [hK, hμ_abs]
    obtain ⟨h0, h1⟩ := hIci ((m : ℝ) + μ + 1) ht1
    have hM0_le : M0 ≤ B := le_trans (le_max_left _ _) (le_max_left _ _)
    have hM1_le : M1 + (|ν| + 3 / 2) * M0 ≤ B :=
      le_trans (le_max_right _ _) (le_max_left _ _)
    have ht_le : (m : ℝ) + μ + 1 ≤ (|ν| + 3 / 2) * ((m : ℝ) + 1) := by
      have hμ_le : μ ≤ |ν| + 1 / 2 := le_trans (le_abs_self μ) hμ_abs
      have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      have hν_nn : (0 : ℝ) ≤ |ν| := abs_nonneg ν
      nlinarith
    refine ⟨le_trans h0 hM0_le, ?_⟩
    calc |deriv invGamma ((m : ℝ) + μ + 1)|
        ≤ M1 + ((m : ℝ) + μ + 1) * M0 := h1
      _ ≤ M1 * ((m : ℝ) + 1) + ((|ν| + 3 / 2) * ((m : ℝ) + 1)) * M0 := by
          have hm1 : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) m]
          nlinarith
      _ = (M1 + (|ν| + 3 / 2) * M0) * ((m : ℝ) + 1) := by ring
      _ ≤ B * ((m : ℝ) + 1) := by
          exact mul_le_mul_of_nonneg_right hM1_le (by positivity)
  · have hm_lt : (m : ℝ) ≤ (K : ℝ) := Nat.cast_le.mpr (le_of_not_ge hmK)
    have hmem : (m : ℝ) + μ + 1 ∈ Set.Icc L U := by
      dsimp only [L, U]
      constructor
      · have : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
        linarith [hμ.1]
      · linarith [hμ.2]
    have h0 : |invGamma ((m : ℝ) + μ + 1)| ≤ C0 := by
      simpa [Real.norm_eq_abs] using hC0 _ hmem
    have h1 : |deriv invGamma ((m : ℝ) + μ + 1)| ≤ C1 := by
      simpa [Real.norm_eq_abs] using hC1 _ hmem
    have hC0_le : max C0 0 ≤ B := le_trans (le_max_left _ _) (le_max_right _ _)
    have hC1_le : max C1 0 ≤ B := le_trans (le_max_right _ _) (le_max_right _ _)
    refine ⟨le_trans (le_trans h0 (le_max_left _ _)) hC0_le, ?_⟩
    calc |deriv invGamma ((m : ℝ) + μ + 1)|
        ≤ max C1 0 := le_trans h1 (le_max_left _ _)
      _ ≤ B := hC1_le
      _ ≤ B * ((m : ℝ) + 1) := by
          have hm1 : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) m]
          nlinarith

/-! ### 2. Entire power series with factorial decay and Bessel `J`, `∂_μ J`, `Y` -/

noncomputable def powSer (c : ℕ → ℝ) (y : ℝ) : ℝ := ∑' m : ℕ, c m * y ^ m

def shiftDeriv (c : ℕ → ℝ) (m : ℕ) : ℝ := ((m : ℝ) + 1) * c (m + 1)

def HasFactBound (c : ℕ → ℝ) : Prop :=
  ∃ C K : ℝ, 0 ≤ C ∧ 0 ≤ K ∧ ∀ m : ℕ, |c m| ≤ C * K ^ m / (m.factorial : ℝ)

lemma hasFactBound_shiftDeriv {c : ℕ → ℝ} (hc : HasFactBound c) :
    HasFactBound (shiftDeriv c) := by
  rcases hc with ⟨C, K, hC, hK, hbd⟩
  refine ⟨C * K, K, mul_nonneg hC hK, hK, fun m => ?_⟩
  unfold shiftDeriv
  rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (m : ℝ) + 1)]
  calc ((m : ℝ) + 1) * |c (m + 1)|
      ≤ ((m : ℝ) + 1) * (C * K ^ (m + 1) / (((m + 1).factorial : ℕ) : ℝ)) := by
        exact mul_le_mul_of_nonneg_left (hbd (m + 1)) (by positivity)
    _ = C * K * K ^ m / (m.factorial : ℝ) := by
        rw [Nat.factorial_succ]
        push_cast
        have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
        have hmf : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
        field_simp [hm1, hmf]
        ring

lemma summable_powSer_abs {c : ℕ → ℝ} (hc : HasFactBound c) (y : ℝ) :
    Summable fun m : ℕ => |c m * y ^ m| := by
  rcases hc with ⟨C, K, hC, hK, hbd⟩
  have hsum : Summable fun m : ℕ => C * ((K * |y|) ^ m / (m.factorial : ℝ)) :=
    (Real.summable_pow_div_factorial (K * |y|)).mul_left C
  refine hsum.of_nonneg_of_le (fun _ => abs_nonneg _) (fun m => ?_)
  rw [abs_mul, abs_pow]
  calc |c m| * |y| ^ m
      ≤ (C * K ^ m / (m.factorial : ℝ)) * |y| ^ m := by
        exact mul_le_mul_of_nonneg_right (hbd m) (pow_nonneg (abs_nonneg _) _)
    _ = C * ((K * |y|) ^ m / (m.factorial : ℝ)) := by
        rw [mul_pow]; ring

lemma summable_powSer {c : ℕ → ℝ} (hc : HasFactBound c) (y : ℝ) :
    Summable fun m : ℕ => c m * y ^ m :=
  (summable_powSer_abs hc y).of_abs

lemma hasDerivAt_powSer {c : ℕ → ℝ} (hc : HasFactBound c) (y : ℝ) :
    HasDerivAt (powSer c) (powSer (shiftDeriv c) y) y := by
  set R : ℝ := |y| + 1
  have hR : 0 < R := by positivity
  have hy_mem : y ∈ Set.Ioo (-R) R := by
    have := neg_abs_le y
    have := le_abs_self y
    exact ⟨by linarith, by linarith⟩
  have h0_mem : (0 : ℝ) ∈ Set.Ioo (-R) R := ⟨by linarith, by linarith⟩
  rcases hc with ⟨C, K, hC, hK, hbd⟩
  have hu : Summable (fun m : ℕ => C * K * ((K * R) ^ m / (m.factorial : ℝ))) :=
    (Real.summable_pow_div_factorial (K * R)).mul_left (C * K)
  set u : ℕ → ℝ := fun m => match m with
    | 0 => 0
    | k + 1 => C * K * ((K * R) ^ k / (k.factorial : ℝ))
  have hu' : Summable u := by
    rw [← summable_nat_add_iff 1]
    exact hu
  have hderiv : HasDerivAt (fun z => ∑' m : ℕ, c m * z ^ m)
      (∑' m : ℕ, c m * ((m : ℝ) * y ^ (m - 1))) y := by
    refine hasDerivAt_tsum_of_isPreconnected (F := ℝ) (t := Set.Ioo (-R) R)
      (g := fun m z => c m * z ^ m) (g' := fun m z => c m * ((m : ℝ) * z ^ (m - 1)))
      (y₀ := 0) hu' isOpen_Ioo isPreconnected_Ioo
      (fun m z _ => ?_) (fun m z hz => ?_) h0_mem ?_ hy_mem
    · exact ((hasDerivAt_pow m z).const_mul (c m)).congr_deriv (by ring)
    · cases m with
      | zero => simp [u]
      | succ k =>
        simp only [u, Real.norm_eq_abs, Nat.add_sub_cancel, abs_mul, abs_pow,
          abs_of_pos (by positivity : (0 : ℝ) < ((k + 1 : ℕ) : ℝ))]
        have hz_le : |z| ≤ R := by
          rw [abs_le]
          exact ⟨le_of_lt hz.1, le_of_lt hz.2⟩
        calc |c (k + 1)| * (((k + 1 : ℕ) : ℝ) * |z| ^ k)
            ≤ (C * K ^ (k + 1) / (((k + 1).factorial : ℕ) : ℝ)) *
                (((k + 1 : ℕ) : ℝ) * R ^ k) := by
              gcongr
              exact hbd (k + 1)
          _ = C * K * ((K * R) ^ k / (k.factorial : ℝ)) := by
              rw [Nat.factorial_succ, mul_pow]
              push_cast
              have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
              have hkf : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
              field_simp [hk1, hkf]
              ring
    · exact summable_powSer ⟨C, K, hC, hK, hbd⟩ 0
  have htsum_eq : (∑' m : ℕ, c m * ((m : ℝ) * y ^ (m - 1))) = powSer (shiftDeriv c) y := by
    have hsum1 : Summable fun m : ℕ => c m * ((m : ℝ) * y ^ (m - 1)) := by
      refine Summable.of_norm_bounded hu' (fun m => ?_)
      cases m with
      | zero => simp [u]
      | succ k =>
        simp only [u, Real.norm_eq_abs, Nat.add_sub_cancel, abs_mul, abs_pow,
          abs_of_pos (by positivity : (0 : ℝ) < ((k + 1 : ℕ) : ℝ))]
        have hy_le : |y| ≤ R := by linarith
        calc |c (k + 1)| * (((k + 1 : ℕ) : ℝ) * |y| ^ k)
            ≤ (C * K ^ (k + 1) / (((k + 1).factorial : ℕ) : ℝ)) *
                (((k + 1 : ℕ) : ℝ) * R ^ k) := by
              gcongr
              exact hbd (k + 1)
          _ = C * K * ((K * R) ^ k / (k.factorial : ℝ)) := by
              rw [Nat.factorial_succ, mul_pow]
              push_cast
              have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
              have hkf : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
              field_simp [hk1, hkf]
              ring
    rw [hsum1.tsum_eq_zero_add]
    simp only [Nat.cast_zero, zero_mul, mul_zero, zero_add, Nat.add_sub_cancel]
    unfold powSer shiftDeriv
    congr 1
    ext m
    push_cast
    ring
  rw [htsum_eq] at hderiv
  exact hderiv

lemma powSer_bessel_identity {c : ℕ → ℝ} (hc : HasFactBound c) (ν y : ℝ) :
    y * powSer (shiftDeriv (shiftDeriv c)) y + (ν + 1) * powSer (shiftDeriv c) y + powSer c y =
      ∑' m : ℕ, ((((m : ℝ) + 1) * ((m : ℝ) + 1 + ν) * c (m + 1)) + c m) * y ^ m := by
  have hc1 := hasFactBound_shiftDeriv hc
  have hc2 := hasFactBound_shiftDeriv hc1
  have hs0 : Summable fun m : ℕ => c m * y ^ m := summable_powSer hc y
  have hs1 : Summable fun m : ℕ => (ν + 1) * (shiftDeriv c m * y ^ m) :=
    (summable_powSer hc1 y).mul_left (ν + 1)
  have hs2_raw : Summable fun m : ℕ => y * (shiftDeriv (shiftDeriv c) m * y ^ m) :=
    (summable_powSer hc2 y).mul_left y
  have hs2 : Summable fun m : ℕ => (m : ℝ) * shiftDeriv c m * y ^ m := by
    rw [← summable_nat_add_iff 1]
    refine hs2_raw.congr (fun m => ?_)
    unfold shiftDeriv
    push_cast
    ring
  have hy_eq : y * powSer (shiftDeriv (shiftDeriv c)) y =
      ∑' m : ℕ, (m : ℝ) * shiftDeriv c m * y ^ m := by
    unfold powSer
    rw [← tsum_mul_left, hs2.tsum_eq_zero_add]
    simp only [Nat.cast_zero, zero_mul, zero_add]
    congr 1
    ext m
    unfold shiftDeriv
    push_cast
    ring
  rw [hy_eq]
  unfold powSer
  rw [← tsum_mul_left, ← hs2.tsum_add hs1, ← (hs2.add hs1).tsum_add hs0]
  congr 1
  ext m
  unfold shiftDeriv
  ring

/-- Helper: Bessel differential operator on `u x = (x / 2)^ν * powSer c ((x / 2)^2)`. -/
lemma bessel_op_of_powSer {c : ℕ → ℝ} (hc : HasFactBound c) (ν : ℝ) :
    let u : ℝ → ℝ := fun x => (x / 2) ^ ν * powSer c ((x / 2) ^ 2)
    let u' : ℝ → ℝ := fun x =>
      (1 / 2) * (ν * (x / 2) ^ (ν - 1) * powSer c ((x / 2) ^ 2) +
        2 * (x / 2) ^ (ν + 1) * powSer (shiftDeriv c) ((x / 2) ^ 2))
    let u'' : ℝ → ℝ := fun x =>
      (1 / 4) * (ν * (ν - 1) * (x / 2) ^ (ν - 2) * powSer c ((x / 2) ^ 2) +
        2 * (2 * ν + 1) * (x / 2) ^ ν * powSer (shiftDeriv c) ((x / 2) ^ 2) +
        4 * (x / 2) ^ (ν + 2) * powSer (shiftDeriv (shiftDeriv c)) ((x / 2) ^ 2))
    (∀ x, 0 < x → HasDerivAt u (u' x) x) ∧
    (∀ x, 0 < x → HasDerivAt u' (u'' x) x) ∧
    (∀ x, 0 < x →
      x ^ 2 * u'' x + x * u' x + (x ^ 2 - ν ^ 2) * u x =
        4 * (x / 2) ^ (ν + 2) *
          ∑' m : ℕ, ((((m : ℝ) + 1) * ((m : ℝ) + 1 + ν) * c (m + 1)) + c m) *
            ((x / 2) ^ 2) ^ m) := by
  have hc1 := hasFactBound_shiftDeriv hc
  have hhalf : ∀ x : ℝ, HasDerivAt (fun z => z / 2) (1 / 2) x := fun x =>
    ((hasDerivAt_id x).div_const (2 : ℝ)).congr_deriv (by ring)
  have hsq : ∀ x : ℝ, HasDerivAt (fun z => (z / 2) ^ 2) (x / 2) x := fun x =>
    ((hhalf x).pow 2).congr_deriv (by ring)
  have hrpow : ∀ (α x : ℝ), 0 < x →
      HasDerivAt (fun z => (z / 2) ^ α) ((1 / 2) * α * (x / 2) ^ (α - 1)) x := by
    intro α x hx
    have hx2 : 0 < x / 2 := by positivity
    exact (hasDerivAt_comp_real (hhalf x)
      (Real.hasDerivAt_rpow_const (Or.inl hx2.ne') (p := α))).congr_deriv (by ring)
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    have hx2 : 0 < x / 2 := by positivity
    have h1 := hrpow ν x hx
    have h2 := hasDerivAt_comp_real (hsq x) (hasDerivAt_powSer hc ((x / 2) ^ 2))
    refine (h1.mul h2).congr_deriv ?_
    have hp : (x / 2) ^ ν * (x / 2) = (x / 2) ^ (ν + 1) := by
      rw [Real.rpow_add hx2, Real.rpow_one]
    calc (1 / 2) * ν * (x / 2) ^ (ν - 1) * powSer c ((x / 2) ^ 2) +
          (x / 2) ^ ν * (powSer (shiftDeriv c) ((x / 2) ^ 2) * (x / 2))
        = (1 / 2) * (ν * (x / 2) ^ (ν - 1) * powSer c ((x / 2) ^ 2) +
            2 * ((x / 2) ^ ν * (x / 2)) * powSer (shiftDeriv c) ((x / 2) ^ 2)) := by ring
      _ = (1 / 2) * (ν * (x / 2) ^ (ν - 1) * powSer c ((x / 2) ^ 2) +
            2 * (x / 2) ^ (ν + 1) * powSer (shiftDeriv c) ((x / 2) ^ 2)) := by rw [hp]
  · intro x hx
    have hx2 : 0 < x / 2 := by positivity
    have ha1 := (hrpow (ν - 1) x hx).const_mul ν
    have ha2 := hasDerivAt_comp_real (hsq x) (hasDerivAt_powSer hc ((x / 2) ^ 2))
    have hb1 := (hrpow (ν + 1) x hx).const_mul 2
    have hb2 := hasDerivAt_comp_real (hsq x) (hasDerivAt_powSer hc1 ((x / 2) ^ 2))
    refine (((ha1.mul ha2).add (hb1.mul hb2)).const_mul (1 / 2 : ℝ)).congr_deriv ?_
    have hp1 : (x / 2) ^ (ν - 1) * (x / 2) = (x / 2) ^ ν := by
      rw [← Real.rpow_add_one hx2.ne']; ring_nf
    have hp2 : (x / 2) ^ (ν + 1) * (x / 2) = (x / 2) ^ (ν + 2) := by
      rw [← Real.rpow_add_one hx2.ne']; ring_nf
    have hp3 : (x / 2) ^ (ν - 1 - 1) = (x / 2) ^ (ν - 2) := by ring_nf
    have hp4 : (x / 2) ^ (ν + 1 - 1) = (x / 2) ^ ν := by ring_nf
    rw [hp3, hp4]
    calc (1 / 2) * (ν * ((1 / 2) * (ν - 1) * (x / 2) ^ (ν - 2)) * powSer c ((x / 2) ^ 2) +
            ν * (x / 2) ^ (ν - 1) * (powSer (shiftDeriv c) ((x / 2) ^ 2) * (x / 2)) +
            (2 * ((1 / 2) * (ν + 1) * (x / 2) ^ ν) * powSer (shiftDeriv c) ((x / 2) ^ 2) +
              2 * (x / 2) ^ (ν + 1) *
                (powSer (shiftDeriv (shiftDeriv c)) ((x / 2) ^ 2) * (x / 2))))
        = (1 / 4) * (ν * (ν - 1) * (x / 2) ^ (ν - 2) * powSer c ((x / 2) ^ 2) +
          2 * ν * ((x / 2) ^ (ν - 1) * (x / 2)) * powSer (shiftDeriv c) ((x / 2) ^ 2) +
          2 * (ν + 1) * (x / 2) ^ ν * powSer (shiftDeriv c) ((x / 2) ^ 2) +
          4 * ((x / 2) ^ (ν + 1) * (x / 2)) * powSer (shiftDeriv (shiftDeriv c)) ((x / 2) ^ 2)) := by ring
      _ = (1 / 4) * (ν * (ν - 1) * (x / 2) ^ (ν - 2) * powSer c ((x / 2) ^ 2) +
          2 * (2 * ν + 1) * (x / 2) ^ ν * powSer (shiftDeriv c) ((x / 2) ^ 2) +
          4 * (x / 2) ^ (ν + 2) * powSer (shiftDeriv (shiftDeriv c)) ((x / 2) ^ 2)) := by
            rw [hp1, hp2]; ring
  · intro x hx
    have hx2 : 0 < x / 2 := by positivity
    have hxt : x = 2 * (x / 2) := by ring
    have ht_m2 : (x / 2) ^ 2 * (x / 2) ^ (ν - 2) = (x / 2) ^ ν := by
      calc (x / 2) ^ 2 * (x / 2) ^ (ν - 2)
          = (x / 2) ^ (2 : ℝ) * (x / 2) ^ (ν - 2) := by norm_cast
        _ = (x / 2) ^ (2 + (ν - 2)) := (Real.rpow_add hx2 2 (ν - 2)).symm
        _ = (x / 2) ^ ν := by ring_nf
    have ht_m1 : (x / 2) * (x / 2) ^ (ν - 1) = (x / 2) ^ ν := by
      calc (x / 2) * (x / 2) ^ (ν - 1)
          = (x / 2) ^ (1 : ℝ) * (x / 2) ^ (ν - 1) := by rw [Real.rpow_one]
        _ = (x / 2) ^ (1 + (ν - 1)) := (Real.rpow_add hx2 1 (ν - 1)).symm
        _ = (x / 2) ^ ν := by ring_nf
    have ht_p1 : (x / 2) * (x / 2) ^ (ν + 1) = (x / 2) ^ (ν + 2) := by
      calc (x / 2) * (x / 2) ^ (ν + 1)
          = (x / 2) ^ (1 : ℝ) * (x / 2) ^ (ν + 1) := by rw [Real.rpow_one]
        _ = (x / 2) ^ (1 + (ν + 1)) := (Real.rpow_add hx2 1 (ν + 1)).symm
        _ = (x / 2) ^ (ν + 2) := by ring_nf
    have ht_p2 : (x / 2) ^ 2 * (x / 2) ^ ν = (x / 2) ^ (ν + 2) := by
      calc (x / 2) ^ 2 * (x / 2) ^ ν
          = (x / 2) ^ (2 : ℝ) * (x / 2) ^ ν := by norm_cast
        _ = (x / 2) ^ (2 + ν) := (Real.rpow_add hx2 2 ν).symm
        _ = (x / 2) ^ (ν + 2) := by ring_nf
    rw [← powSer_bessel_identity hc ν ((x / 2) ^ 2)]
    dsimp only
    set t : ℝ := x / 2
    have hx2t : x = 2 * t := hxt
    rw [hx2t]
    calc (2 * t) ^ 2 * ((1 / 4) * (ν * (ν - 1) * t ^ (ν - 2) * powSer c (t ^ 2) +
            2 * (2 * ν + 1) * t ^ ν * powSer (shiftDeriv c) (t ^ 2) +
            4 * t ^ (ν + 2) * powSer (shiftDeriv (shiftDeriv c)) (t ^ 2))) +
          (2 * t) * ((1 / 2) * (ν * t ^ (ν - 1) * powSer c (t ^ 2) +
            2 * t ^ (ν + 1) * powSer (shiftDeriv c) (t ^ 2))) +
          ((2 * t) ^ 2 - ν ^ 2) * (t ^ ν * powSer c (t ^ 2))
        = (ν * (ν - 1) * (t ^ 2 * t ^ (ν - 2)) + ν * (t * t ^ (ν - 1)) - ν ^ 2 * t ^ ν +
            4 * (t ^ 2 * t ^ ν)) * powSer c (t ^ 2) +
          (2 * (2 * ν + 1) * (t ^ 2 * t ^ ν) + 2 * (t * t ^ (ν + 1))) *
            powSer (shiftDeriv c) (t ^ 2) +
          4 * t ^ (ν + 2) * (t ^ 2 * powSer (shiftDeriv (shiftDeriv c)) (t ^ 2)) := by ring
      _ = 4 * t ^ (ν + 2) *
            (t ^ 2 * powSer (shiftDeriv (shiftDeriv c)) (t ^ 2) +
              (ν + 1) * powSer (shiftDeriv c) (t ^ 2) + powSer c (t ^ 2)) := by
          rw [ht_m2, ht_m1, ht_p1, ht_p2]; ring

/-- Coefficients of the power series part of `besselJ ν` and `∂_μ besselJ ν`. -/
noncomputable def jCoeff (ν : ℝ) (m : ℕ) : ℝ :=
  (-1 : ℝ) ^ m * invGamma ((m : ℝ) + ν + 1) / (m.factorial : ℝ)

noncomputable def jCoeffDeriv (ν : ℝ) (m : ℕ) : ℝ :=
  (-1 : ℝ) ^ m * deriv invGamma ((m : ℝ) + ν + 1) / (m.factorial : ℝ)

lemma nat_add_one_le_two_pow (m : ℕ) : ((m : ℝ) + 1) ≤ 2 * (2 : ℝ) ^ m := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    push_cast
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
    rw [pow_succ]
    linarith

lemma hasFactBound_jCoeff (ν : ℝ) : HasFactBound (jCoeff ν) := by
  obtain ⟨B, hB, hbd⟩ := invGamma_bounds_shift ν
  refine ⟨B, 1, hB, zero_le_one, fun m => ?_⟩
  unfold jCoeff
  rw [one_pow, mul_one, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_pos (by positivity : (0 : ℝ) < (m.factorial : ℝ))]
  have hmem : ν ∈ Set.Icc (ν - 1 / 2) (ν + 1 / 2) := ⟨by linarith, by linarith⟩
  exact div_le_div_of_nonneg_right (hbd m ν hmem).1 (by positivity)

lemma hasFactBound_jCoeffDeriv (ν : ℝ) : HasFactBound (jCoeffDeriv ν) := by
  obtain ⟨B, hB, hbd⟩ := invGamma_bounds_shift ν
  refine ⟨2 * B, 2, by positivity, by norm_num, fun m => ?_⟩
  unfold jCoeffDeriv
  rw [abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_pos (by positivity : (0 : ℝ) < (m.factorial : ℝ))]
  have hmem : ν ∈ Set.Icc (ν - 1 / 2) (ν + 1 / 2) := ⟨by linarith, by linarith⟩
  have h1 : |deriv invGamma ((m : ℝ) + ν + 1)| ≤ B * ((m : ℝ) + 1) := (hbd m ν hmem).2
  have h2 : B * ((m : ℝ) + 1) ≤ 2 * B * (2 : ℝ) ^ m := by
    have := nat_add_one_le_two_pow m
    nlinarith
  exact div_le_div_of_nonneg_right (le_trans h1 h2) (by positivity)

lemma besselJ_eq_powSer (ν x : ℝ) (hx : 0 < x) :
    besselJ ν x = (x / 2) ^ ν * powSer (jCoeff ν) ((x / 2) ^ 2) := by
  unfold besselJ powSer jCoeff invGamma
  rw [← tsum_mul_left]
  congr 1
  ext m
  have hx2 : 0 < x / 2 := by positivity
  have hpow : (x / 2) ^ (2 * (m : ℝ) + ν) = (x / 2) ^ ν * ((x / 2) ^ 2) ^ m := by
    rw [add_comm, Real.rpow_add hx2, ← pow_mul, ← Real.rpow_natCast]
    congr 1
    push_cast
    ring
  rw [hpow]
  ring

lemma jCoeff_recurrence (ν : ℝ) (m : ℕ) :
    ((m : ℝ) + 1) * ((m : ℝ) + 1 + ν) * jCoeff ν (m + 1) + jCoeff ν m = 0 := by
  unfold jCoeff
  have hinv := invGamma_eq_mul_add_one ((m : ℝ) + ν + 1)
  have harg : ((m + 1 : ℕ) : ℝ) + ν + 1 = (m : ℝ) + ν + 1 + 1 := by push_cast; ring
  rw [harg, Nat.factorial_succ, pow_succ, hinv]
  push_cast
  have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
  have hmf : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  field_simp [hm1, hmf]
  ring

lemma jCoeffDeriv_recurrence (ν : ℝ) (m : ℕ) :
    ((m : ℝ) + 1) * ((m : ℝ) + 1 + ν) * jCoeffDeriv ν (m + 1) + jCoeffDeriv ν m =
      -shiftDeriv (jCoeff ν) m := by
  unfold jCoeffDeriv shiftDeriv jCoeff
  have hder := deriv_invGamma_eq ((m : ℝ) + ν + 1)
  have harg : ((m + 1 : ℕ) : ℝ) + ν + 1 = (m : ℝ) + ν + 1 + 1 := by push_cast; ring
  rw [harg, Nat.factorial_succ, pow_succ, hder]
  push_cast
  have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
  have hmf : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  field_simp [hm1, hmf]
  ring

lemma besselJ_ode (ν : ℝ) :
    ∃ J' J'' : ℝ → ℝ,
      (∀ x, 0 < x → HasDerivAt (besselJ ν) (J' x) x) ∧
      (∀ x, 0 < x → HasDerivAt J' (J'' x) x) ∧
      (∀ x, 0 < x → x ^ 2 * J'' x + x * J' x + (x ^ 2 - ν ^ 2) * besselJ ν x = 0) := by
  have h := bessel_op_of_powSer (hasFactBound_jCoeff ν) ν
  dsimp only at h
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨_, _, ?_, h2, ?_⟩
  · intro x hx
    have hev : (fun z => (z / 2) ^ ν * powSer (jCoeff ν) ((z / 2) ^ 2)) =ᶠ[𝓝 x] besselJ ν := by
      filter_upwards [Ioi_mem_nhds hx] with z hz
      exact (besselJ_eq_powSer ν z hz).symm
    exact (h1 x hx).congr_of_eventuallyEq hev.symm
  · intro x hx
    rw [besselJ_eq_powSer ν x hx]
    have hx3 := h3 x hx
    have hzero : (∑' m : ℕ, ((((m : ℝ) + 1) * ((m : ℝ) + 1 + ν) * jCoeff ν (m + 1)) +
        jCoeff ν m) * ((x / 2) ^ 2) ^ m) = 0 := by
      simp [jCoeff_recurrence]
    rw [hzero, mul_zero] at hx3
    exact hx3

/-- Order derivative `∂_μ besselJ ν x` for `x > 0`. -/
noncomputable def besselJOrderDeriv (ν x : ℝ) : ℝ :=
  Real.log (x / 2) * besselJ ν x + (x / 2) ^ ν * powSer (jCoeffDeriv ν) ((x / 2) ^ 2)

lemma hasDerivAt_besselJ_order (ν x : ℝ) (hx : 0 < x) :
    HasDerivAt (fun μ => besselJ μ x) (besselJOrderDeriv ν x) ν := by
  have hx2 : 0 < x / 2 := by positivity
  obtain ⟨B, hB, hbd⟩ := invGamma_bounds_shift ν
  set R : ℝ := max ((x / 2) ^ (ν - 1 / 2)) ((x / 2) ^ (ν + 1 / 2))
  have hR_pos : 0 < R := lt_of_lt_of_le (Real.rpow_pos_of_pos hx2 _) (le_max_left _ _)
  have hpow_le : ∀ μ ∈ Set.Icc (ν - 1 / 2) (ν + 1 / 2), (x / 2) ^ μ ≤ R := by
    intro μ hμ
    rcases le_or_gt (1 : ℝ) (x / 2) with hge | hlt
    · exact le_trans (Real.rpow_le_rpow_of_exponent_le hge hμ.2) (le_max_right _ _)
    · exact le_trans (Real.rpow_le_rpow_of_exponent_ge hx2 hlt.le hμ.1) (le_max_left _ _)
  set C0 : ℝ := R * (|Real.log (x / 2)| * B + 2 * B)
  have hC0_nn : 0 ≤ C0 := by positivity
  set u : ℕ → ℝ := fun m => C0 * (2 * (x / 2) ^ 2) ^ m / (m.factorial : ℝ)
  have hu : Summable u := by
    have := (Real.summable_pow_div_factorial (2 * (x / 2) ^ 2)).mul_left C0
    refine this.congr (fun m => ?_); ring
  set g : ℕ → ℝ → ℝ := fun m μ =>
    (-1 : ℝ) ^ m * (x / 2) ^ (2 * (m : ℝ) + μ) /
      ((m.factorial : ℝ) * Real.Gamma ((m : ℝ) + μ + 1))
  set g' : ℕ → ℝ → ℝ := fun m μ =>
    (-1 : ℝ) ^ m / (m.factorial : ℝ) * (x / 2) ^ (2 * (m : ℝ) + μ) *
      (Real.log (x / 2) * invGamma ((m : ℝ) + μ + 1) +
        deriv invGamma ((m : ℝ) + μ + 1))
  have hg_eq : ∀ m μ, g m μ =
      (-1 : ℝ) ^ m / (m.factorial : ℝ) * ((x / 2) ^ (2 * (m : ℝ) + μ) * invGamma ((m : ℝ) + μ + 1)) := by
    intro m μ; unfold g invGamma; ring
  have hderiv : HasDerivAt (fun μ => ∑' m : ℕ, g m μ) (∑' m : ℕ, g' m ν) ν := by
    refine hasDerivAt_tsum_of_isPreconnected (F := ℝ) (t := Set.Ioo (ν - 1 / 2) (ν + 1 / 2))
      (g := g) (g' := g') (y₀ := ν) hu isOpen_Ioo isPreconnected_Ioo
      (fun m μ _ => ?_) (fun m μ hμ => ?_) ⟨by linarith, by linarith⟩ ?_ ⟨by linarith, by linarith⟩
    · have h1 : HasDerivAt (fun s : ℝ => (x / 2) ^ (2 * (m : ℝ) + s))
          ((x / 2) ^ (2 * (m : ℝ) + μ) * Real.log (x / 2)) μ := by
        have hfun : (fun s : ℝ => (x / 2) ^ (2 * (m : ℝ) + s)) =
            fun s : ℝ => Real.exp (Real.log (x / 2) * (2 * (m : ℝ) + s)) := by
          ext s; exact Real.rpow_def_of_pos hx2 _
        rw [hfun]
        have ha : HasDerivAt (fun s : ℝ => Real.log (x / 2) * (2 * (m : ℝ) + s))
            (Real.log (x / 2)) μ :=
          (((hasDerivAt_id μ).const_add (2 * (m : ℝ))).const_mul (Real.log (x / 2))).congr_deriv
            (by ring)
        refine (hasDerivAt_comp_real ha
          (Real.hasDerivAt_exp (Real.log (x / 2) * (2 * (m : ℝ) + μ)))).congr_deriv ?_
        rw [← Real.rpow_def_of_pos hx2]
      have h2 : HasDerivAt (fun s : ℝ => invGamma ((m : ℝ) + s + 1))
          (deriv invGamma ((m : ℝ) + μ + 1)) μ := by
        have ha : HasDerivAt (fun s : ℝ => (m : ℝ) + s + 1) 1 μ :=
          ((hasDerivAt_id μ).const_add (m : ℝ)).add_const 1
        exact (hasDerivAt_comp_real ha
          (differentiable_invGamma ((m : ℝ) + μ + 1)).hasDerivAt).congr_deriv (by ring)
      have h3 := (h1.mul h2).const_mul ((-1 : ℝ) ^ m / (m.factorial : ℝ))
      have heq : g m = fun s => (-1 : ℝ) ^ m / (m.factorial : ℝ) *
          ((x / 2) ^ (2 * (m : ℝ) + s) * invGamma ((m : ℝ) + s + 1)) := funext (hg_eq m)
      rw [heq]
      exact h3.congr_deriv (by unfold g'; ring)
    · have hμc : μ ∈ Set.Icc (ν - 1 / 2) (ν + 1 / 2) := ⟨hμ.1.le, hμ.2.le⟩
      obtain ⟨hb0, hb1⟩ := hbd m μ hμc
      have hpow : (x / 2) ^ (2 * (m : ℝ) + μ) = (x / 2) ^ μ * ((x / 2) ^ 2) ^ m := by
        rw [add_comm, Real.rpow_add hx2, ← pow_mul, ← Real.rpow_natCast]
        congr 1; push_cast; ring
      have h2m : ((m : ℝ) + 1) ≤ 2 * (2 : ℝ) ^ m := nat_add_one_le_two_pow m
      have h1_2m : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
      rw [Real.norm_eq_abs]
      unfold g'
      rw [abs_mul, abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow,
        abs_of_pos (Nat.cast_pos.mpr (Nat.factorial_pos m)),
        abs_of_pos (Real.rpow_pos_of_pos hx2 _), hpow]
      have htr : |Real.log (x / 2) * invGamma ((m : ℝ) + μ + 1) +
            deriv invGamma ((m : ℝ) + μ + 1)| ≤
          (|Real.log (x / 2)| * B + 2 * B) * (2 : ℝ) ^ m := by
        calc |Real.log (x / 2) * invGamma ((m : ℝ) + μ + 1) +
              deriv invGamma ((m : ℝ) + μ + 1)|
            ≤ |Real.log (x / 2) * invGamma ((m : ℝ) + μ + 1)| +
                |deriv invGamma ((m : ℝ) + μ + 1)| := abs_add_le _ _
          _ = |Real.log (x / 2)| * |invGamma ((m : ℝ) + μ + 1)| +
                |deriv invGamma ((m : ℝ) + μ + 1)| := by rw [abs_mul]
          _ ≤ |Real.log (x / 2)| * B + B * ((m : ℝ) + 1) := by
                gcongr
          _ ≤ |Real.log (x / 2)| * B * (2 : ℝ) ^ m + B * (2 * (2 : ℝ) ^ m) := by
                have hnn : 0 ≤ |Real.log (x / 2)| * B := by positivity
                nlinarith
          _ = (|Real.log (x / 2)| * B + 2 * B) * (2 : ℝ) ^ m := by ring
      calc 1 / (m.factorial : ℝ) * ((x / 2) ^ μ * ((x / 2) ^ 2) ^ m) *
            |Real.log (x / 2) * invGamma ((m : ℝ) + μ + 1) +
              deriv invGamma ((m : ℝ) + μ + 1)|
          ≤ 1 / (m.factorial : ℝ) * (R * ((x / 2) ^ 2) ^ m) *
              ((|Real.log (x / 2)| * B + 2 * B) * (2 : ℝ) ^ m) := by
            gcongr
            exact hpow_le μ hμc
        _ = u m := by
            unfold u C0
            rw [mul_pow]
            ring
    · have heq : (fun m => g m ν) = (fun m => (x / 2) ^ ν * (jCoeff ν m * ((x / 2) ^ 2) ^ m)) := by
        ext m
        rw [hg_eq]
        unfold jCoeff
        have hpow : (x / 2) ^ (2 * (m : ℝ) + ν) = (x / 2) ^ ν * ((x / 2) ^ 2) ^ m := by
          rw [add_comm, Real.rpow_add hx2, ← pow_mul, ← Real.rpow_natCast]
          congr 1; push_cast; ring
        rw [hpow]; ring
      rw [heq]
      exact (summable_powSer (hasFactBound_jCoeff ν) ((x / 2) ^ 2)).mul_left _
  have hsum_eq : (∑' m : ℕ, g' m ν) = besselJOrderDeriv ν x := by
    have hA : Summable fun m : ℕ =>
        Real.log (x / 2) * ((x / 2) ^ ν * (jCoeff ν m * ((x / 2) ^ 2) ^ m)) :=
      ((summable_powSer (hasFactBound_jCoeff ν) ((x / 2) ^ 2)).mul_left _).mul_left _
    have hB' : Summable fun m : ℕ =>
        (x / 2) ^ ν * (jCoeffDeriv ν m * ((x / 2) ^ 2) ^ m) :=
      (summable_powSer (hasFactBound_jCoeffDeriv ν) ((x / 2) ^ 2)).mul_left _
    have hsplit : (fun m : ℕ => g' m ν) = fun m =>
        Real.log (x / 2) * ((x / 2) ^ ν * (jCoeff ν m * ((x / 2) ^ 2) ^ m)) +
        (x / 2) ^ ν * (jCoeffDeriv ν m * ((x / 2) ^ 2) ^ m) := by
      ext m
      unfold g' jCoeff jCoeffDeriv
      have hpow : (x / 2) ^ (2 * (m : ℝ) + ν) = (x / 2) ^ ν * ((x / 2) ^ 2) ^ m := by
        rw [add_comm, Real.rpow_add hx2, ← pow_mul, ← Real.rpow_natCast]
        congr 1; push_cast; ring
      rw [hpow]; ring
    rw [hsplit, hA.tsum_add hB', tsum_mul_left, tsum_mul_left, tsum_mul_left]
    unfold besselJOrderDeriv
    rw [besselJ_eq_powSer ν x hx]
    unfold powSer
    rfl
  rw [hsum_eq] at hderiv
  exact hderiv

lemma besselJOrderDeriv_ode (ν : ℝ) :
    ∃ D' D'' : ℝ → ℝ,
      (∀ x, 0 < x → HasDerivAt (besselJOrderDeriv ν) (D' x) x) ∧
      (∀ x, 0 < x → HasDerivAt D' (D'' x) x) ∧
      (∀ x, 0 < x →
        x ^ 2 * D'' x + x * D' x + (x ^ 2 - ν ^ 2) * besselJOrderDeriv ν x =
          2 * ν * besselJ ν x) := by
  have hJ := bessel_op_of_powSer (hasFactBound_jCoeff ν) ν
  dsimp only at hJ
  obtain ⟨hJ1, hJ2, hJ3⟩ := hJ
  have hK := bessel_op_of_powSer (hasFactBound_jCoeffDeriv ν) ν
  dsimp only at hK
  obtain ⟨hK1, hK2, hK3⟩ := hK
  set Jp : ℝ → ℝ := fun x => (x / 2) ^ ν * powSer (jCoeff ν) ((x / 2) ^ 2)
  set Jp' : ℝ → ℝ := fun x =>
    (1 / 2) * (ν * (x / 2) ^ (ν - 1) * powSer (jCoeff ν) ((x / 2) ^ 2) +
      2 * (x / 2) ^ (ν + 1) * powSer (shiftDeriv (jCoeff ν)) ((x / 2) ^ 2))
  set Jp'' : ℝ → ℝ := fun x =>
    (1 / 4) * (ν * (ν - 1) * (x / 2) ^ (ν - 2) * powSer (jCoeff ν) ((x / 2) ^ 2) +
      2 * (2 * ν + 1) * (x / 2) ^ ν * powSer (shiftDeriv (jCoeff ν)) ((x / 2) ^ 2) +
      4 * (x / 2) ^ (ν + 2) * powSer (shiftDeriv (shiftDeriv (jCoeff ν))) ((x / 2) ^ 2))
  set Kp : ℝ → ℝ := fun x => (x / 2) ^ ν * powSer (jCoeffDeriv ν) ((x / 2) ^ 2)
  set Kp' : ℝ → ℝ := fun x =>
    (1 / 2) * (ν * (x / 2) ^ (ν - 1) * powSer (jCoeffDeriv ν) ((x / 2) ^ 2) +
      2 * (x / 2) ^ (ν + 1) * powSer (shiftDeriv (jCoeffDeriv ν)) ((x / 2) ^ 2))
  set Kp'' : ℝ → ℝ := fun x =>
    (1 / 4) * (ν * (ν - 1) * (x / 2) ^ (ν - 2) * powSer (jCoeffDeriv ν) ((x / 2) ^ 2) +
      2 * (2 * ν + 1) * (x / 2) ^ ν * powSer (shiftDeriv (jCoeffDeriv ν)) ((x / 2) ^ 2) +
      4 * (x / 2) ^ (ν + 2) * powSer (shiftDeriv (shiftDeriv (jCoeffDeriv ν))) ((x / 2) ^ 2))
  set D' : ℝ → ℝ := fun x => x⁻¹ * Jp x + Real.log (x / 2) * Jp' x + Kp' x
  set D'' : ℝ → ℝ := fun x =>
    -(x ^ 2)⁻¹ * Jp x + 2 * x⁻¹ * Jp' x + Real.log (x / 2) * Jp'' x + Kp'' x
  refine ⟨D', D'', ?_, ?_, ?_⟩
  · intro x hx
    have hlog : HasDerivAt (fun z => Real.log (z / 2)) x⁻¹ x := by
      have h1 : HasDerivAt (fun z => z / 2) (1 / 2) x :=
        ((hasDerivAt_id x).div_const (2 : ℝ)).congr_deriv (by ring)
      refine (hasDerivAt_comp_real h1
        (Real.hasDerivAt_log (by positivity : x / 2 ≠ 0))).congr_deriv ?_
      field_simp [hx.ne']
    have hD : HasDerivAt (fun z => Real.log (z / 2) * Jp z + Kp z) (D' x) x :=
      ((hlog.mul (hJ1 x hx)).add (hK1 x hx)).congr_deriv rfl
    have hev : (fun z => Real.log (z / 2) * Jp z + Kp z) =ᶠ[𝓝 x] besselJOrderDeriv ν := by
      filter_upwards [Ioi_mem_nhds hx] with z hz
      unfold besselJOrderDeriv
      rw [besselJ_eq_powSer ν z hz]
    exact hD.congr_of_eventuallyEq hev.symm
  · intro x hx
    have hlog : HasDerivAt (fun z => Real.log (z / 2)) x⁻¹ x := by
      have h1 : HasDerivAt (fun z => z / 2) (1 / 2) x :=
        ((hasDerivAt_id x).div_const (2 : ℝ)).congr_deriv (by ring)
      refine (hasDerivAt_comp_real h1
        (Real.hasDerivAt_log (by positivity : x / 2 ≠ 0))).congr_deriv ?_
      field_simp [hx.ne']
    have hinv : HasDerivAt (fun z : ℝ => z⁻¹) (-(x ^ 2)⁻¹) x := hasDerivAt_inv hx.ne'
    have h1 := (hinv.mul (hJ1 x hx)).add (hlog.mul (hJ2 x hx))
    exact (h1.add (hK2 x hx)).congr_deriv (by dsimp only [D'']; ring)
  · intro x hx
    have hx2 : 0 < x / 2 := by positivity
    have hJ0 : x ^ 2 * Jp'' x + x * Jp' x + (x ^ 2 - ν ^ 2) * Jp x = 0 := by
      have hx3 := hJ3 x hx
      have hzero : (∑' m : ℕ, ((((m : ℝ) + 1) * ((m : ℝ) + 1 + ν) * jCoeff ν (m + 1)) +
          jCoeff ν m) * ((x / 2) ^ 2) ^ m) = 0 := by
        simp [jCoeff_recurrence]
      rw [hzero, mul_zero] at hx3
      exact hx3
    have hK0 : x ^ 2 * Kp'' x + x * Kp' x + (x ^ 2 - ν ^ 2) * Kp x =
        -4 * (x / 2) ^ (ν + 2) * powSer (shiftDeriv (jCoeff ν)) ((x / 2) ^ 2) := by
      have hx3 := hK3 x hx
      have heq : (∑' m : ℕ, ((((m : ℝ) + 1) * ((m : ℝ) + 1 + ν) * jCoeffDeriv ν (m + 1)) +
          jCoeffDeriv ν m) * ((x / 2) ^ 2) ^ m) =
          -powSer (shiftDeriv (jCoeff ν)) ((x / 2) ^ 2) := by
        unfold powSer
        rw [← tsum_neg]
        congr 1; ext m
        rw [jCoeffDeriv_recurrence]
        ring
      rw [heq] at hx3
      rw [hx3]
      ring
    have hxJp' : 2 * x * Jp' x =
        2 * ν * Jp x + 4 * (x / 2) ^ (ν + 2) * powSer (shiftDeriv (jCoeff ν)) ((x / 2) ^ 2) := by
      have ht1 : (x / 2) * (x / 2) ^ (ν - 1) = (x / 2) ^ ν := by
        calc (x / 2) * (x / 2) ^ (ν - 1)
            = (x / 2) ^ (1 : ℝ) * (x / 2) ^ (ν - 1) := by rw [Real.rpow_one]
          _ = (x / 2) ^ (1 + (ν - 1)) := (Real.rpow_add hx2 1 (ν - 1)).symm
          _ = (x / 2) ^ ν := by ring_nf
      have ht2 : (x / 2) * (x / 2) ^ (ν + 1) = (x / 2) ^ (ν + 2) := by
        calc (x / 2) * (x / 2) ^ (ν + 1)
            = (x / 2) ^ (1 : ℝ) * (x / 2) ^ (ν + 1) := by rw [Real.rpow_one]
          _ = (x / 2) ^ (1 + (ν + 1)) := (Real.rpow_add hx2 1 (ν + 1)).symm
          _ = (x / 2) ^ (ν + 2) := by ring_nf
      dsimp only [Jp, Jp']
      set t : ℝ := x / 2
      have hxt : x = 2 * t := by dsimp only [t]; ring
      rw [hxt]
      calc 2 * (2 * t) * ((1 / 2) * (ν * t ^ (ν - 1) * powSer (jCoeff ν) (t ^ 2) +
              2 * t ^ (ν + 1) * powSer (shiftDeriv (jCoeff ν)) (t ^ 2)))
          = 2 * ν * (t * t ^ (ν - 1)) * powSer (jCoeff ν) (t ^ 2) +
              4 * (t * t ^ (ν + 1)) * powSer (shiftDeriv (jCoeff ν)) (t ^ 2) := by ring
        _ = 2 * ν * (t ^ ν * powSer (jCoeff ν) (t ^ 2)) +
              4 * t ^ (ν + 2) * powSer (shiftDeriv (jCoeff ν)) (t ^ 2) := by
            rw [ht1, ht2]; ring
    unfold besselJOrderDeriv
    rw [besselJ_eq_powSer ν x hx]
    dsimp only [D', D'']
    have hxne : x ≠ 0 := hx.ne'
    have hsplit : x ^ 2 * (-(x ^ 2)⁻¹ * Jp x + 2 * x⁻¹ * Jp' x + Real.log (x / 2) * Jp'' x + Kp'' x) +
        x * (x⁻¹ * Jp x + Real.log (x / 2) * Jp' x + Kp' x) +
        (x ^ 2 - ν ^ 2) * (Real.log (x / 2) * Jp x + Kp x) =
        Real.log (x / 2) * (x ^ 2 * Jp'' x + x * Jp' x + (x ^ 2 - ν ^ 2) * Jp x) +
        (x ^ 2 * Kp'' x + x * Kp' x + (x ^ 2 - ν ^ 2) * Kp x) +
        2 * x * Jp' x := by
      field_simp [hxne]
      ring
    rw [hsplit, hJ0, hK0, hxJp']
    ring

lemma besselJ_neg_nat (n : ℕ) (x : ℝ) (hx : 0 < x) :
    besselJ (-(n : ℝ)) x = (-1 : ℝ) ^ n * besselJ (n : ℝ) x := by
  unfold besselJ
  have hsum : Summable fun m : ℕ =>
      (-1 : ℝ) ^ m * (x / 2) ^ (2 * (m : ℝ) + -(n : ℝ)) /
        ((m.factorial : ℝ) * Real.Gamma ((m : ℝ) + -(n : ℝ) + 1)) := by
    have heq : (fun m : ℕ =>
        (-1 : ℝ) ^ m * (x / 2) ^ (2 * (m : ℝ) + -(n : ℝ)) /
          ((m.factorial : ℝ) * Real.Gamma ((m : ℝ) + -(n : ℝ) + 1))) =
        fun m => (x / 2) ^ (-(n : ℝ)) * (jCoeff (-(n : ℝ)) m * ((x / 2) ^ 2) ^ m) := by
      ext m
      unfold jCoeff invGamma
      have hx2 : 0 < x / 2 := by positivity
      have hpow : (x / 2) ^ (2 * (m : ℝ) + -(n : ℝ)) =
          (x / 2) ^ (-(n : ℝ)) * ((x / 2) ^ 2) ^ m := by
        rw [add_comm, Real.rpow_add hx2, ← pow_mul, ← Real.rpow_natCast]
        congr 1; push_cast; ring
      rw [hpow]; ring
    rw [heq]
    exact (summable_powSer (hasFactBound_jCoeff (-(n : ℝ))) ((x / 2) ^ 2)).mul_left _
  rw [← hsum.sum_add_tsum_nat_add n]
  have hpref : (∑ m ∈ Finset.range n,
      (-1 : ℝ) ^ m * (x / 2) ^ (2 * (m : ℝ) + -(n : ℝ)) /
        ((m.factorial : ℝ) * Real.Gamma ((m : ℝ) + -(n : ℝ) + 1))) = 0 := by
    refine Finset.sum_eq_zero fun m hm => ?_
    have hmlt : m < n := Finset.mem_range.mp hm
    have harg : (m : ℝ) + -(n : ℝ) + 1 = -((n - 1 - m : ℕ) : ℝ) := by
      have : ((n - 1 - m : ℕ) : ℝ) = (n : ℝ) - 1 - (m : ℝ) := by
        have h1 : 1 ≤ n := by omega
        have h2 : m ≤ n - 1 := by omega
        rw [Nat.cast_sub h2, Nat.cast_sub h1]
        simp
      linarith
    rw [harg, Real.Gamma_neg_nat_eq_zero, mul_zero, div_zero]
  rw [hpref, zero_add, ← tsum_mul_left]
  congr 1
  ext k
  have harg1 : ((k + n : ℕ) : ℝ) + -(n : ℝ) + 1 = ((k : ℝ) + 1) := by push_cast; ring
  have harg2 : (k : ℝ) + (n : ℝ) + 1 = (((k + n : ℕ) : ℝ) + 1) := by push_cast; ring
  have hpow : (2 * ((k + n : ℕ) : ℝ) + -(n : ℝ)) = 2 * (k : ℝ) + (n : ℝ) := by push_cast; ring
  rw [harg1, harg2, hpow, Real.Gamma_nat_eq_factorial, Real.Gamma_nat_eq_factorial, pow_add]
  ring

lemma besselJ_neg_int (N : ℤ) (x : ℝ) (hx : 0 < x) :
    besselJ (-(N : ℝ)) x = Real.cos (Real.pi * (N : ℝ)) * besselJ (N : ℝ) x := by
  have hcos : Real.cos (Real.pi * (N : ℝ)) = (-1 : ℝ) ^ N.natAbs := by
    rw [mul_comm, Real.cos_int_mul_pi]
    cases N with
    | ofNat n => simp
    | negSucc n =>
      rw [Int.natAbs_negSucc, zpow_negSucc, ← inv_pow, inv_neg, inv_one]
  rw [hcos]
  cases N with
  | ofNat n =>
    simpa using besselJ_neg_nat n x hx
  | negSucc n =>
    simp only [Int.natAbs_negSucc]
    have hN : (Int.negSucc n : ℝ) = -((n + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [hN, neg_neg]
    have h := besselJ_neg_nat (n + 1) x hx
    rw [h, ← mul_assoc, ← pow_add, ← two_mul, pow_mul]
    simp

lemma besselY_eq_nonint {ν : ℝ} (hsin : Real.sin (Real.pi * ν) ≠ 0) (x : ℝ) (hx : 0 < x) :
    besselY ν x =
      (Real.cos (Real.pi * ν) * besselJ ν x - besselJ (-ν) x) / Real.sin (Real.pi * ν) := by
  unfold besselY
  have hcont_J : ContinuousAt (fun μ => besselJ μ x) ν :=
    (hasDerivAt_besselJ_order ν x hx).continuousAt
  have hcont_Jneg : ContinuousAt (fun μ => besselJ (-μ) x) ν := by
    have h1 := (hasDerivAt_besselJ_order (-ν) x hx).continuousAt
    exact h1.comp continuousAt_neg
  have hcont_num : ContinuousAt (fun μ => Real.cos (Real.pi * μ) * besselJ μ x - besselJ (-μ) x) ν :=
    ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).continuousAt.mul hcont_J).sub
      hcont_Jneg
  have hcont_den : ContinuousAt (fun μ => Real.sin (Real.pi * μ)) ν :=
    (Real.continuous_sin.comp (continuous_const.mul continuous_id)).continuousAt
  have htend : Tendsto (fun μ => (Real.cos (Real.pi * μ) * besselJ μ x - besselJ (-μ) x) /
      Real.sin (Real.pi * μ)) (𝓝[≠] ν)
      (𝓝 ((Real.cos (Real.pi * ν) * besselJ ν x - besselJ (-ν) x) / Real.sin (Real.pi * ν))) :=
    (hcont_num.div hcont_den hsin).tendsto.mono_left nhdsWithin_le_nhds
  exact htend.limUnder_eq

lemma besselY_eq_int (N : ℤ) (x : ℝ) (hx : 0 < x) :
    besselY (N : ℝ) x =
      (1 / Real.pi) *
        (besselJOrderDeriv (N : ℝ) x +
          Real.cos (Real.pi * (N : ℝ)) * besselJOrderDeriv (-(N : ℝ)) x) := by
  unfold besselY
  set F : ℝ → ℝ := fun μ => Real.cos (Real.pi * μ) * besselJ μ x - besselJ (-μ) x
  set S : ℝ → ℝ := fun μ => Real.sin (Real.pi * μ)
  have hFN : F (N : ℝ) = 0 := by
    dsimp only [F]
    rw [besselJ_neg_int N x hx, sub_self]
  have hSN : S (N : ℝ) = 0 := by
    dsimp only [S]
    rw [mul_comm]
    exact Real.sin_int_mul_pi N
  have hcos_sq : Real.cos (Real.pi * (N : ℝ)) ^ 2 = 1 := by
    have := Real.sin_sq_add_cos_sq (Real.pi * (N : ℝ))
    have hsin0 : Real.sin (Real.pi * (N : ℝ)) = 0 := hSN
    rw [hsin0] at this
    nlinarith
  have hcos_ne : Real.cos (Real.pi * (N : ℝ)) ≠ 0 := by
    intro h; rw [h] at hcos_sq; norm_num at hcos_sq
  have hF' : HasDerivAt F
      (Real.cos (Real.pi * (N : ℝ)) * besselJOrderDeriv (N : ℝ) x +
        besselJOrderDeriv (-(N : ℝ)) x) (N : ℝ) := by
    have hcos_d : HasDerivAt (fun μ => Real.cos (Real.pi * μ))
        (-Real.sin (Real.pi * (N : ℝ)) * Real.pi) (N : ℝ) := by
      have hlin : HasDerivAt (fun μ => Real.pi * μ) Real.pi (N : ℝ) :=
        ((hasDerivAt_id (N : ℝ)).const_mul Real.pi).congr_deriv (by ring)
      exact (hasDerivAt_comp_real hlin
        (Real.hasDerivAt_cos (Real.pi * (N : ℝ)))).congr_deriv (by ring)
    have hJ1 := hasDerivAt_besselJ_order (N : ℝ) x hx
    have hJ2 : HasDerivAt (fun μ => besselJ (-μ) x) (-besselJOrderDeriv (-(N : ℝ)) x) (N : ℝ) :=
      (hasDerivAt_comp_real (hasDerivAt_neg (N : ℝ))
        (hasDerivAt_besselJ_order (-(N : ℝ)) x hx)).congr_deriv (by ring)
    refine ((hcos_d.mul hJ1).sub hJ2).congr_deriv ?_
    have hsin0 : Real.sin (Real.pi * (N : ℝ)) = 0 := hSN
    rw [hsin0]
    ring
  have hS' : HasDerivAt S (Real.pi * Real.cos (Real.pi * (N : ℝ))) (N : ℝ) := by
    have hlin : HasDerivAt (fun μ => Real.pi * μ) Real.pi (N : ℝ) :=
      ((hasDerivAt_id (N : ℝ)).const_mul Real.pi).congr_deriv (by ring)
    exact (hasDerivAt_comp_real hlin
      (Real.hasDerivAt_sin (Real.pi * (N : ℝ)))).congr_deriv (by ring)
  have hS'_ne : Real.pi * Real.cos (Real.pi * (N : ℝ)) ≠ 0 :=
    mul_ne_zero Real.pi_ne_zero hcos_ne
  have htF : Tendsto (fun μ => (F μ - F (N : ℝ)) / (μ - (N : ℝ))) (𝓝[≠] (N : ℝ))
      (𝓝 (Real.cos (Real.pi * (N : ℝ)) * besselJOrderDeriv (N : ℝ) x +
        besselJOrderDeriv (-(N : ℝ)) x)) :=
    hF'.tendsto_slope.congr (fun μ => by simp [slope_def_field])
  have htS : Tendsto (fun μ => (S μ - S (N : ℝ)) / (μ - (N : ℝ))) (𝓝[≠] (N : ℝ))
      (𝓝 (Real.pi * Real.cos (Real.pi * (N : ℝ)))) :=
    hS'.tendsto_slope.congr (fun μ => by simp [slope_def_field])
  have htQ := htF.div htS hS'_ne
  have hev : (fun μ => ((F μ - F (N : ℝ)) / (μ - (N : ℝ))) /
      ((S μ - S (N : ℝ)) / (μ - (N : ℝ)))) =ᶠ[𝓝[≠] (N : ℝ)] (fun μ => F μ / S μ) := by
    filter_upwards [self_mem_nhdsWithin] with μ hμ
    have hne : μ - (N : ℝ) ≠ 0 := sub_ne_zero.mpr hμ
    rw [hFN, hSN, sub_zero, sub_zero, div_div_div_cancel_right₀ hne]
  have htend : Tendsto (fun μ => F μ / S μ) (𝓝[≠] (N : ℝ))
      (𝓝 ((Real.cos (Real.pi * (N : ℝ)) * besselJOrderDeriv (N : ℝ) x +
        besselJOrderDeriv (-(N : ℝ)) x) / (Real.pi * Real.cos (Real.pi * (N : ℝ))))) :=
    htQ.congr' hev
  rw [htend.limUnder_eq]
  field_simp [Real.pi_ne_zero, hcos_ne]
  linear_combination -besselJOrderDeriv (-(N : ℝ)) x * hcos_sq

lemma besselY_ode (ν : ℝ) :
    ∃ Y' Y'' : ℝ → ℝ,
      (∀ x, 0 < x → HasDerivAt (besselY ν) (Y' x) x) ∧
      (∀ x, 0 < x → HasDerivAt Y' (Y'' x) x) ∧
      (∀ x, 0 < x → x ^ 2 * Y'' x + x * Y' x + (x ^ 2 - ν ^ 2) * besselY ν x = 0) := by
  by_cases hsin : Real.sin (Real.pi * ν) = 0
  · rw [Real.sin_eq_zero_iff] at hsin
    rcases hsin with ⟨N, hN⟩
    have hν : ν = (N : ℝ) := by
      have : (N : ℝ) * Real.pi = ν * Real.pi := by linarith
      exact (mul_right_cancel₀ Real.pi_ne_zero this).symm
    subst hν
    obtain ⟨D1', D1'', hD1_1, hD1_2, hD1_ode⟩ := besselJOrderDeriv_ode (N : ℝ)
    obtain ⟨D2', D2'', hD2_1, hD2_2, hD2_ode⟩ := besselJOrderDeriv_ode (-(N : ℝ))
    set cN : ℝ := Real.cos (Real.pi * (N : ℝ))
    have hcN_sq : cN ^ 2 = 1 := by
      have h := Real.sin_sq_add_cos_sq (Real.pi * (N : ℝ))
      have h0 : Real.sin (Real.pi * (N : ℝ)) = 0 := by rw [mul_comm]; exact Real.sin_int_mul_pi N
      rw [h0] at h; dsimp only [cN]; nlinarith
    refine ⟨fun x => (1 / Real.pi) * (D1' x + cN * D2' x),
      fun x => (1 / Real.pi) * (D1'' x + cN * D2'' x), ?_, ?_, ?_⟩
    · intro x hx
      have h1 := ((hD1_1 x hx).add ((hD2_1 x hx).const_mul cN)).const_mul (1 / Real.pi)
      have hev : (fun z => (1 / Real.pi) * (besselJOrderDeriv (N : ℝ) z +
          cN * besselJOrderDeriv (-(N : ℝ)) z)) =ᶠ[𝓝 x] besselY (N : ℝ) := by
        filter_upwards [Ioi_mem_nhds hx] with z hz
        exact (besselY_eq_int N z hz).symm
      exact h1.congr_of_eventuallyEq hev.symm
    · intro x hx
      exact ((hD1_2 x hx).add ((hD2_2 x hx).const_mul cN)).const_mul (1 / Real.pi)
    · intro x hx
      rw [besselY_eq_int N x hx]
      have h1 := hD1_ode x hx
      have h2 := hD2_ode x hx
      have hJneg := besselJ_neg_int N x hx
      have hsq_neg : (-(N : ℝ)) ^ 2 = (N : ℝ) ^ 2 := by ring
      rw [hsq_neg] at h2
      have hcomb : x ^ 2 * ((1 / Real.pi) * (D1'' x + cN * D2'' x)) +
          x * ((1 / Real.pi) * (D1' x + cN * D2' x)) +
          (x ^ 2 - (N : ℝ) ^ 2) * ((1 / Real.pi) * (besselJOrderDeriv (N : ℝ) x +
            cN * besselJOrderDeriv (-(N : ℝ)) x)) =
          (1 / Real.pi) * ((x ^ 2 * D1'' x + x * D1' x +
              (x ^ 2 - (N : ℝ) ^ 2) * besselJOrderDeriv (N : ℝ) x) +
            cN * (x ^ 2 * D2'' x + x * D2' x +
              (x ^ 2 - (N : ℝ) ^ 2) * besselJOrderDeriv (-(N : ℝ)) x)) := by ring
      rw [hcomb, h1, h2, hJneg]
      dsimp only [cN] at hcN_sq ⊢
      linear_combination -(2 * (N : ℝ) * besselJ (N : ℝ) x / Real.pi) * hcN_sq
  · obtain ⟨J1', J1'', hJ1_1, hJ1_2, hJ1_ode⟩ := besselJ_ode ν
    obtain ⟨J2', J2'', hJ2_1, hJ2_2, hJ2_ode⟩ := besselJ_ode (-ν)
    set c1 : ℝ := Real.cos (Real.pi * ν) / Real.sin (Real.pi * ν)
    set c2 : ℝ := -(1 / Real.sin (Real.pi * ν))
    refine ⟨fun x => c1 * J1' x + c2 * J2' x, fun x => c1 * J1'' x + c2 * J2'' x, ?_, ?_, ?_⟩
    · intro x hx
      have h1 := ((hJ1_1 x hx).const_mul c1).add ((hJ2_1 x hx).const_mul c2)
      have hev : (fun z => c1 * besselJ ν z + c2 * besselJ (-ν) z) =ᶠ[𝓝 x] besselY ν := by
        filter_upwards [Ioi_mem_nhds hx] with z hz
        rw [besselY_eq_nonint hsin z hz]
        dsimp only [c1, c2]; ring
      exact h1.congr_of_eventuallyEq hev.symm
    · intro x hx
      exact ((hJ1_2 x hx).const_mul c1).add ((hJ2_2 x hx).const_mul c2)
    · intro x hx
      rw [besselY_eq_nonint hsin x hx]
      have h1 := hJ1_ode x hx
      have h2 := hJ2_ode x hx
      have hsq_neg : (-ν) ^ 2 = ν ^ 2 := by ring
      rw [hsq_neg] at h2
      dsimp only [c1, c2]
      linear_combination (Real.cos (Real.pi * ν) / Real.sin (Real.pi * ν)) * h1 -
        (1 / Real.sin (Real.pi * ν)) * h2

/-! ### 3. Taylor recurrence `taylorCoeff`, radius `≥ 1` majorant, and ODE on `(-1, 1)` -/

noncomputable def prevU (u : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => u n

noncomputable def prev2U (u : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => 0
  | n + 2 => u n

lemma taylorState_spec (ν κ u₀ u₁ : ℝ) :
    let u := taylorCoeff ν κ u₀ u₁
    (u 0 = u₀ ∧ u 1 = u₁) ∧
    (∀ n : ℕ, taylorState ν κ u₀ u₁ n = (u (n + 1), u n, prevU u n, prev2U u n)) ∧
    (∀ n : ℕ,
      ((n : ℝ) + 2) * ((n : ℝ) + 1) * u (n + 2) +
      ((n : ℝ) + 1) * (2 * (n : ℝ) + 1) * u (n + 1) +
      ((n : ℝ) ^ 2 + κ ^ 2 - ν ^ 2) * u n +
      2 * κ ^ 2 * prevU u n + κ ^ 2 * prev2U u n = 0) := by
  set u := taylorCoeff ν κ u₀ u₁
  have hu0 : u 0 = u₀ := rfl
  have hu1 : u 1 = u₁ := rfl
  have hst : ∀ n : ℕ, taylorState ν κ u₀ u₁ n = (u (n + 1), u n, prevU u n, prev2U u n) := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      have hcur : (taylorState ν κ u₀ u₁ (n + 1)).2.1 = u (n + 1) := rfl
      have hnext : (taylorState ν κ u₀ u₁ (n + 1)).1 = u (n + 2) := rfl
      have hstep : taylorState ν κ u₀ u₁ (n + 1) =
          ((taylorState ν κ u₀ u₁ (n + 1)).1,
           (taylorState ν κ u₀ u₁ n).1,
           (taylorState ν κ u₀ u₁ n).2.1,
           (taylorState ν κ u₀ u₁ n).2.2.1) := by
        rw [taylorState]
      rw [hstep, hnext, ih]
      have hp2 : prev2U u (n + 1) = prevU u n := by cases n <;> rfl
      rw [hp2]
      rfl
  refine ⟨⟨hu0, hu1⟩, hst, fun n => ?_⟩
  have hnext : u (n + 2) = (taylorState ν κ u₀ u₁ (n + 1)).1 := rfl
  rw [hnext, taylorState, hst n]
  dsimp only
  have hden : ((n : ℝ) + 2) * ((n : ℝ) + 1) ≠ 0 := by positivity
  field_simp [hden]
  ring

noncomputable def auxP (u : ℕ → ℝ) (n : ℕ) : ℝ :=
  ((n : ℝ) + 1) * u (n + 1) + (n : ℝ) * u n

lemma alt_sum_auxP (u : ℕ → ℝ) (k : ℕ) :
    ((k : ℝ) + 1) * u (k + 1) = ∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ (k - j) * auxP u j := by
  induction k with
  | zero => simp [auxP]
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have hshift : (∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ (k + 1 - j) * auxP u j) =
        -(∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ (k - j) * auxP u j) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjle : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hsub : k + 1 - j = (k - j) + 1 := by omega
      rw [hsub, pow_succ]; ring
    rw [hshift, ← ih, Nat.sub_self, pow_zero, one_mul]
    unfold auxP
    push_cast
    ring

lemma alt_sum_auxP_rec {ν κ u₀ u₁ : ℝ} :
    let u := taylorCoeff ν κ u₀ u₁
    ∀ k : ℕ, ((k : ℝ) + 1) * auxP u (k + 1) =
      ν ^ 2 * (∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ (k - j) * u j) -
      κ ^ 2 * (u k + prevU u k) := by
  dsimp only
  set u := taylorCoeff ν κ u₀ u₁
  have hrec := (taylorState_spec ν κ u₀ u₁).2.2
  intro k
  induction k with
  | zero =>
    have h0 := hrec 0
    simp only [Nat.cast_zero, zero_add, zero_pow (by norm_num : 2 ≠ 0), mul_zero, add_zero,
      prevU, prev2U, Finset.range_one, Finset.sum_singleton, Nat.sub_self, pow_zero, one_mul] at h0 ⊢
    unfold auxP
    push_cast
    linarith
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have hshift : (∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ (k + 1 - j) * u j) =
        -(∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ (k - j) * u j) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjle : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hsub : k + 1 - j = (k - j) + 1 := by omega
      rw [hsub, pow_succ]; ring
    rw [hshift, Nat.sub_self, pow_zero, one_mul]
    have hk := hrec (k + 1)
    have hp1 : prevU u (k + 1) = u k := rfl
    have hp2 : prev2U u (k + 1) = prevU u k := by cases k <;> rfl
    rw [hp1] at hk ⊢
    rw [hp2] at hk
    unfold auxP at ih ⊢
    dsimp only [u] at hk ih ⊢
    have hidx1 : k + 1 + 1 + 1 = k + 3 := by omega
    have hidx2 : k + 1 + 2 = k + 3 := by omega
    have hidx3 : k + 1 + 1 = k + 2 := by omega
    rw [hidx1]
    rw [hidx2] at hk
    rw [hidx3] at hk ih ⊢
    push_cast at hk ih ⊢
    linear_combination -ih + hk

noncomputable def pochDivFact (A : ℝ) (n : ℕ) : ℝ :=
  (∏ j ∈ Finset.range n, (A + (j : ℝ))) / (n.factorial : ℝ)

lemma pochDivFact_zero (A : ℝ) : pochDivFact A 0 = 1 := by
  simp [pochDivFact]

lemma pochDivFact_succ (A : ℝ) (n : ℕ) :
    ((n : ℝ) + 1) * pochDivFact A (n + 1) = (A + (n : ℝ)) * pochDivFact A n := by
  unfold pochDivFact
  rw [Finset.prod_range_succ, Nat.factorial_succ]
  push_cast
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  have hnf : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  field_simp [hn1, hnf]

lemma pochDivFact_pos {A : ℝ} (hA : 0 < A) (n : ℕ) : 0 < pochDivFact A n := by
  unfold pochDivFact
  apply div_pos
  · exact Finset.prod_pos fun j _ => by positivity
  · exact Nat.cast_pos.mpr (Nat.factorial_pos n)

lemma hockey_stick_poch (A : ℝ) (n : ℕ) :
    A * (∑ j ∈ Finset.range (n + 1), pochDivFact A j) = ((n : ℝ) + 1) * pochDivFact A (n + 1) := by
  induction n with
  | zero =>
    simp [pochDivFact]
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    have hstep := pochDivFact_succ A (n + 1)
    push_cast at hstep ⊢
    linarith

lemma taylorCoeff_majorant (ν κ u₀ u₁ : ℝ) :
    let A := max (1 : ℝ) (ν ^ 2 + 2 * κ ^ 2)
    let C := max |u₀| |u₁|
    let u := taylorCoeff ν κ u₀ u₁
    ∀ n : ℕ, |u n| ≤ C * pochDivFact A n ∧ |auxP u n| ≤ C * pochDivFact A n := by
  set A : ℝ := max (1 : ℝ) (ν ^ 2 + 2 * κ ^ 2)
  set C : ℝ := max |u₀| |u₁|
  set u := taylorCoeff ν κ u₀ u₁
  have hA1 : 1 ≤ A := le_max_left _ _
  have hA_pos : 0 < A := by linarith
  have hA_ge : ν ^ 2 + 2 * κ ^ 2 ≤ A := le_max_right _ _
  have hC_nn : 0 ≤ C := le_trans (abs_nonneg _) (le_max_left _ _)
  have hspec := taylorState_spec ν κ u₀ u₁
  have hu0 : u 0 = u₀ := hspec.1.1
  have hu1 : u 1 = u₁ := hspec.1.2
  have hstrong : ∀ k : ℕ, ∀ j ≤ k, |u j| ≤ C * pochDivFact A j ∧ |auxP u j| ≤ C * pochDivFact A j := by
    intro k
    induction k with
    | zero =>
      intro j hj
      have hj0 : j = 0 := Nat.le_zero.mp hj
      subst hj0
      rw [pochDivFact_zero, mul_one, hu0]
      refine ⟨le_max_left _ _, ?_⟩
      unfold auxP
      simp only [Nat.cast_zero, zero_add, one_mul, zero_mul, add_zero, hu1]
      exact le_max_right _ _
    | succ k ih =>
      intro j hj
      rcases eq_or_lt_of_le hj with rfl | hlt
      · have hsum_p : ∑ i ∈ Finset.range (k + 1), |auxP u i| ≤
            C * ∑ i ∈ Finset.range (k + 1), pochDivFact A i := by
          rw [Finset.mul_sum]
          exact Finset.sum_le_sum fun i hi => (ih i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))).2
        have hsum_u : ∑ i ∈ Finset.range (k + 1), |u i| ≤
            C * ∑ i ∈ Finset.range (k + 1), pochDivFact A i := by
          rw [Finset.mul_sum]
          exact Finset.sum_le_sum fun i hi => (ih i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))).1
        have hhk := hockey_stick_poch A k
        have hP_pos : 0 < pochDivFact A (k + 1) := pochDivFact_pos hA_pos (k + 1)
        have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
        have hu_bd : |u (k + 1)| ≤ C * pochDivFact A (k + 1) := by
          have h1 : ((k : ℝ) + 1) * |u (k + 1)| ≤ C * ∑ i ∈ Finset.range (k + 1), pochDivFact A i := by
            rw [← abs_of_pos hk1_pos, ← abs_mul, alt_sum_auxP]
            calc |∑ i ∈ Finset.range (k + 1), (-1 : ℝ) ^ (k - i) * auxP u i|
                ≤ ∑ i ∈ Finset.range (k + 1), |(-1 : ℝ) ^ (k - i) * auxP u i| :=
                  Finset.abs_sum_le_sum_abs _ _
              _ = ∑ i ∈ Finset.range (k + 1), |auxP u i| := by
                  refine Finset.sum_congr rfl fun i _ => ?_
                  rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
              _ ≤ C * ∑ i ∈ Finset.range (k + 1), pochDivFact A i := hsum_p
          have h2 : A * (((k : ℝ) + 1) * |u (k + 1)|) ≤
              A * (C * ∑ i ∈ Finset.range (k + 1), pochDivFact A i) :=
            mul_le_mul_of_nonneg_left h1 hA_pos.le
          have h3 : A * (C * ∑ i ∈ Finset.range (k + 1), pochDivFact A i) =
              C * (((k : ℝ) + 1) * pochDivFact A (k + 1)) := by
            rw [← hhk]; ring
          rw [h3] at h2
          have h4 : ((k : ℝ) + 1) * |u (k + 1)| ≤ A * (((k : ℝ) + 1) * |u (k + 1)|) := by
            have hnn : 0 ≤ ((k : ℝ) + 1) * |u (k + 1)| := by positivity
            nlinarith
          nlinarith
        have hp_bd : |auxP u (k + 1)| ≤ C * pochDivFact A (k + 1) := by
          have huk_le : |u k| ≤ ∑ i ∈ Finset.range (k + 1), |u i| :=
            Finset.single_le_sum (fun i _ => abs_nonneg (u i)) (Finset.mem_range.mpr (Nat.lt_succ_self k))
          have hprev_le : |prevU u k| ≤ ∑ i ∈ Finset.range (k + 1), |u i| := by
            cases k with
            | zero =>
              simp only [prevU, abs_zero]
              exact Finset.sum_nonneg fun i _ => abs_nonneg _
            | succ m =>
              exact Finset.single_le_sum (fun i _ => abs_nonneg (u i))
                (Finset.mem_range.mpr (by omega))
          have h1 : ((k : ℝ) + 1) * |auxP u (k + 1)| ≤
              A * (∑ i ∈ Finset.range (k + 1), |u i|) := by
            rw [← abs_of_pos hk1_pos, ← abs_mul, alt_sum_auxP_rec]
            calc |ν ^ 2 * (∑ i ∈ Finset.range (k + 1), (-1 : ℝ) ^ (k - i) * u i) -
                  κ ^ 2 * (u k + prevU u k)|
                ≤ |ν ^ 2 * (∑ i ∈ Finset.range (k + 1), (-1 : ℝ) ^ (k - i) * u i)| +
                  |κ ^ 2 * (u k + prevU u k)| := abs_sub _ _
              _ = ν ^ 2 * |∑ i ∈ Finset.range (k + 1), (-1 : ℝ) ^ (k - i) * u i| +
                  κ ^ 2 * |u k + prevU u k| := by
                    rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg ν), abs_of_nonneg (sq_nonneg κ)]
              _ ≤ ν ^ 2 * (∑ i ∈ Finset.range (k + 1), |u i|) +
                  κ ^ 2 * (|u k| + |prevU u k|) := by
                    gcongr
                    · calc |∑ i ∈ Finset.range (k + 1), (-1 : ℝ) ^ (k - i) * u i|
                          ≤ ∑ i ∈ Finset.range (k + 1), |(-1 : ℝ) ^ (k - i) * u i| :=
                            Finset.abs_sum_le_sum_abs _ _
                        _ = ∑ i ∈ Finset.range (k + 1), |u i| := by
                            refine Finset.sum_congr rfl fun i _ => ?_
                            rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
                    · exact abs_add_le _ _
              _ ≤ (ν ^ 2 + 2 * κ ^ 2) * (∑ i ∈ Finset.range (k + 1), |u i|) := by
                    have hκ : 0 ≤ κ ^ 2 := sq_nonneg κ
                    nlinarith
              _ ≤ A * (∑ i ∈ Finset.range (k + 1), |u i|) := by
                    exact mul_le_mul_of_nonneg_right hA_ge
                      (Finset.sum_nonneg fun i _ => abs_nonneg _)
          have h2 : A * (∑ i ∈ Finset.range (k + 1), |u i|) ≤
              C * (((k : ℝ) + 1) * pochDivFact A (k + 1)) := by
            calc A * (∑ i ∈ Finset.range (k + 1), |u i|)
                ≤ A * (C * ∑ i ∈ Finset.range (k + 1), pochDivFact A i) :=
                  mul_le_mul_of_nonneg_left hsum_u hA_pos.le
              _ = C * (A * ∑ i ∈ Finset.range (k + 1), pochDivFact A i) := by ring
              _ = C * (((k : ℝ) + 1) * pochDivFact A (k + 1)) := by rw [hhk]
          nlinarith
        exact ⟨hu_bd, hp_bd⟩
      · exact ih j (Nat.lt_succ_iff.mp hlt)
  exact fun n => hstrong n n le_rfl

lemma summable_ratio_test {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1)
    {N : ℕ} (hr : ∀ n ≥ N, a (n + 1) ≤ s * a n) : Summable a := by
  rw [← summable_nat_add_iff N]
  refine ((summable_geometric_of_lt_one hs0 hs1).mul_left (a N)).of_nonneg_of_le
    (fun m => ha (m + N)) (fun m => ?_)
  induction m with
  | zero => simp
  | succ m ih =>
    have hstep := hr (m + N) (Nat.le_add_left N m)
    have hidx : m + 1 + N = (m + N) + 1 := by omega
    rw [hidx, pow_succ]
    calc a (m + N + 1) ≤ s * a (m + N) := hstep
      _ ≤ s * (a N * s ^ m) := mul_le_mul_of_nonneg_left ih hs0
      _ = a N * (s ^ m * s) := by ring

lemma summable_pochDivFact_mul_pow {A r : ℝ} (hA : 0 < A) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable fun n : ℕ => pochDivFact A n * r ^ n := by
  set s : ℝ := (r + 1) / 2
  have hs0 : 0 ≤ s := by dsimp only [s]; linarith
  have hs1 : s < 1 := by dsimp only [s]; linarith
  have hsr : 0 < s - r := by dsimp only [s]; linarith
  set N : ℕ := Nat.ceil (A * r / (s - r))
  refine summable_ratio_test (fun n => mul_nonneg (pochDivFact_pos hA n).le (pow_nonneg hr0 _))
    hs0 hs1 (N := N) (fun n hn => ?_)
  have hn_ge : A * r / (s - r) ≤ (n : ℝ) := le_trans (Nat.le_ceil _) (Nat.cast_le.mpr hn)
  have hAr : A * r ≤ (n : ℝ) * (s - r) := (div_le_iff₀ hsr).mp hn_ge
  have hP := pochDivFact_succ A n
  have hPpos := pochDivFact_pos hA n
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [pow_succ]
  have hmul : ((n : ℝ) + 1) * (pochDivFact A (n + 1) * (r ^ n * r)) ≤
      ((n : ℝ) + 1) * (s * (pochDivFact A n * r ^ n)) := by
    have hL : ((n : ℝ) + 1) * (pochDivFact A (n + 1) * (r ^ n * r)) =
        (A + (n : ℝ)) * r * (pochDivFact A n * r ^ n) := by
      linear_combination (r ^ n * r) * hP
    rw [hL]
    have hfac : (A + (n : ℝ)) * r ≤ ((n : ℝ) + 1) * s := by nlinarith
    have hnn : 0 ≤ pochDivFact A n * r ^ n := mul_nonneg hPpos.le (pow_nonneg hr0 _)
    nlinarith
  exact le_of_mul_le_mul_left hmul hn1

lemma summable_taylor_weighted (ν κ u₀ u₁ : ℝ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    let u := taylorCoeff ν κ u₀ u₁
    Summable (fun n : ℕ => |u n| * r ^ n) ∧
    Summable (fun n : ℕ => ((n : ℝ) + 1) * |u (n + 1)| * r ^ n) ∧
    Summable (fun n : ℕ => ((n : ℝ) + 2) * ((n : ℝ) + 1) * |u (n + 2)| * r ^ n) := by
  set A : ℝ := max (1 : ℝ) (ν ^ 2 + 2 * κ ^ 2)
  set C : ℝ := max |u₀| |u₁|
  set u := taylorCoeff ν κ u₀ u₁
  have hA : 0 < A := by positivity
  have hC : 0 ≤ C := le_trans (abs_nonneg _) (le_max_left _ _)
  have hmaj := taylorCoeff_majorant ν κ u₀ u₁
  have h0 : Summable (fun n : ℕ => |u n| * r ^ n) := by
    refine ((summable_pochDivFact_mul_pow hA hr0 hr1).mul_left C).of_nonneg_of_le
      (fun n => by positivity) (fun n => ?_)
    have := (hmaj n).1
    nlinarith [pow_nonneg hr0 n]
  have h1 : Summable (fun n : ℕ => ((n : ℝ) + 1) * |u (n + 1)| * r ^ n) := by
    have hbase : Summable (fun n : ℕ => ((n : ℝ) + 1) * pochDivFact A (n + 1) * r ^ n) := by
      have hP : ∀ n : ℕ, ((n : ℝ) + 1) * pochDivFact A (n + 1) * r ^ n =
          (A + (n : ℝ)) * pochDivFact A n * r ^ n := fun n => by
        rw [pochDivFact_succ]
      simp_rw [hP]
      set s : ℝ := (r + 1) / 2
      have hs0 : 0 ≤ s := by dsimp only [s]; linarith
      have hs1 : s < 1 := by dsimp only [s]; linarith
      -- ratio: ((A+n+1)/(A+n)) * ((A+n)/(n+1)) * r = (A+n+1)/(n+1) * r <= s for large n
      have hsr : 0 < s - r := by dsimp only [s]; linarith
      set N : ℕ := Nat.ceil ((A + 1) * r / (s - r))
      refine summable_ratio_test (fun n => by
        have := pochDivFact_pos hA n; positivity) hs0 hs1 (N := N) (fun n hn => ?_)
      have hn_ge : (A + 1) * r / (s - r) ≤ (n : ℝ) :=
        le_trans (Nat.le_ceil _) (Nat.cast_le.mpr hn)
      have hAr : (A + 1) * r ≤ (n : ℝ) * (s - r) := (div_le_iff₀ hsr).mp hn_ge
      have hPn := pochDivFact_succ A n
      have hPpos := pochDivFact_pos hA n
      have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hAn : 0 < A + (n : ℝ) := by positivity
      rw [pow_succ]
      have hmul : ((n : ℝ) + 1) * ((A + ((n + 1 : ℕ) : ℝ)) * pochDivFact A (n + 1) * (r ^ n * r)) ≤
          ((n : ℝ) + 1) * (s * ((A + (n : ℝ)) * pochDivFact A n * r ^ n)) := by
        have hL : ((n : ℝ) + 1) * ((A + ((n + 1 : ℕ) : ℝ)) * pochDivFact A (n + 1) * (r ^ n * r)) =
            (A + (n : ℝ) + 1) * r * ((A + (n : ℝ)) * pochDivFact A n * r ^ n) := by
          push_cast
          linear_combination ((A + (n : ℝ) + 1) * (r ^ n * r)) * hPn
        rw [hL]
        have hfac : (A + (n : ℝ) + 1) * r ≤ ((n : ℝ) + 1) * s := by nlinarith
        have hnn : 0 ≤ (A + (n : ℝ)) * pochDivFact A n * r ^ n :=
          mul_nonneg (mul_nonneg hAn.le hPpos.le) (pow_nonneg hr0 _)
        nlinarith
      exact le_of_mul_le_mul_left hmul hn1
    refine (hbase.mul_left C).of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
    have := (hmaj (n + 1)).1
    have hnn : 0 ≤ ((n : ℝ) + 1) * r ^ n := by positivity
    nlinarith
  have h2 : Summable (fun n : ℕ => ((n : ℝ) + 2) * ((n : ℝ) + 1) * |u (n + 2)| * r ^ n) := by
    have hbase : Summable (fun n : ℕ =>
        ((n : ℝ) + 2) * ((n : ℝ) + 1) * pochDivFact A (n + 2) * r ^ n) := by
      have hP : ∀ n : ℕ, ((n : ℝ) + 2) * ((n : ℝ) + 1) * pochDivFact A (n + 2) * r ^ n =
          (A + (n : ℝ) + 1) * (A + (n : ℝ)) * pochDivFact A n * r ^ n := by
        intro n
        have h1 := pochDivFact_succ A (n + 1)
        have h2 := pochDivFact_succ A n
        push_cast at h1 ⊢
        calc ((n : ℝ) + 2) * ((n : ℝ) + 1) * pochDivFact A (n + 2) * r ^ n
            = ((n : ℝ) + 1) * (((n : ℝ) + 1 + 1) * pochDivFact A (n + 2)) * r ^ n := by ring
          _ = ((n : ℝ) + 1) * ((A + ((n : ℝ) + 1)) * pochDivFact A (n + 1)) * r ^ n := by rw [h1]
          _ = (A + (n : ℝ) + 1) * (((n : ℝ) + 1) * pochDivFact A (n + 1)) * r ^ n := by ring
          _ = (A + (n : ℝ) + 1) * ((A + (n : ℝ)) * pochDivFact A n) * r ^ n := by rw [h2]
          _ = (A + (n : ℝ) + 1) * (A + (n : ℝ)) * pochDivFact A n * r ^ n := by ring
      simp_rw [hP]
      set s : ℝ := (r + 1) / 2
      have hs0 : 0 ≤ s := by dsimp only [s]; linarith
      have hs1 : s < 1 := by dsimp only [s]; linarith
      have hsr : 0 < s - r := by dsimp only [s]; linarith
      set N : ℕ := Nat.ceil ((A + 2) * r / (s - r))
      refine summable_ratio_test (fun n => by
        have := pochDivFact_pos hA n; positivity) hs0 hs1 (N := N) (fun n hn => ?_)
      have hn_ge : (A + 2) * r / (s - r) ≤ (n : ℝ) :=
        le_trans (Nat.le_ceil _) (Nat.cast_le.mpr hn)
      have hAr : (A + 2) * r ≤ (n : ℝ) * (s - r) := (div_le_iff₀ hsr).mp hn_ge
      have hPn := pochDivFact_succ A n
      have hPpos := pochDivFact_pos hA n
      have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      rw [pow_succ]
      have hmul : ((n : ℝ) + 1) * ((A + ((n + 1 : ℕ) : ℝ) + 1) * (A + ((n + 1 : ℕ) : ℝ)) *
            pochDivFact A (n + 1) * (r ^ n * r)) ≤
          ((n : ℝ) + 1) * (s * ((A + (n : ℝ) + 1) * (A + (n : ℝ)) * pochDivFact A n * r ^ n)) := by
        have hL : ((n : ℝ) + 1) * ((A + ((n + 1 : ℕ) : ℝ) + 1) * (A + ((n + 1 : ℕ) : ℝ)) *
              pochDivFact A (n + 1) * (r ^ n * r)) =
            (A + (n : ℝ) + 2) * r *
              ((A + (n : ℝ) + 1) * (A + (n : ℝ)) * pochDivFact A n * r ^ n) := by
          push_cast
          linear_combination ((A + (n : ℝ) + 2) * (A + (n : ℝ) + 1) * (r ^ n * r)) * hPn
        rw [hL]
        have hfac : (A + (n : ℝ) + 2) * r ≤ ((n : ℝ) + 1) * s := by nlinarith
        have hnn : 0 ≤ (A + (n : ℝ) + 1) * (A + (n : ℝ)) * pochDivFact A n * r ^ n := by
          positivity
        nlinarith
      exact le_of_mul_le_mul_left hmul hn1
    refine (hbase.mul_left C).of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
    have := (hmaj (n + 2)).1
    have hnn : 0 ≤ ((n : ℝ) + 2) * ((n : ℝ) + 1) * r ^ n := by positivity
    nlinarith
  exact ⟨h0, h1, h2⟩

noncomputable def taylorF (ν κ u₀ u₁ z : ℝ) : ℝ :=
  ∑' n : ℕ, taylorCoeff ν κ u₀ u₁ n * z ^ n

noncomputable def taylorF' (ν κ u₀ u₁ z : ℝ) : ℝ :=
  ∑' n : ℕ, ((n : ℝ) + 1) * taylorCoeff ν κ u₀ u₁ (n + 1) * z ^ n

noncomputable def taylorF'' (ν κ u₀ u₁ z : ℝ) : ℝ :=
  ∑' n : ℕ, ((n : ℝ) + 2) * ((n : ℝ) + 1) * taylorCoeff ν κ u₀ u₁ (n + 2) * z ^ n

lemma taylorF_zero (ν κ u₀ u₁ : ℝ) : taylorF ν κ u₀ u₁ 0 = u₀ := by
  unfold taylorF
  rw [tsum_eq_single 0]
  · simp only [pow_zero, mul_one]; exact (taylorState_spec ν κ u₀ u₁).1.1
  · intro n hn; simp [zero_pow hn]

lemma taylorF'_zero (ν κ u₀ u₁ : ℝ) : taylorF' ν κ u₀ u₁ 0 = u₁ := by
  unfold taylorF'
  rw [tsum_eq_single 0]
  · simp only [Nat.cast_zero, zero_add, one_mul, pow_zero, mul_one]
    exact (taylorState_spec ν κ u₀ u₁).1.2
  · intro n hn; simp [zero_pow hn]

lemma taylorF_hasDerivAt (ν κ u₀ u₁ z : ℝ) (hz : |z| < 1) :
    HasDerivAt (taylorF ν κ u₀ u₁) (taylorF' ν κ u₀ u₁ z) z := by
  set u := taylorCoeff ν κ u₀ u₁
  set R : ℝ := (|z| + 1) / 2
  have hR0 : 0 ≤ R := by positivity
  have hR1 : R < 1 := by dsimp only [R]; linarith
  have hzR : |z| < R := by dsimp only [R]; linarith
  have hmem : z ∈ Set.Ioo (-R) R := abs_lt.mp hzR
  have h0mem : (0 : ℝ) ∈ Set.Ioo (-R) R :=
    ⟨by dsimp only [R]; linarith [abs_nonneg z], by dsimp only [R]; linarith [abs_nonneg z]⟩
  obtain ⟨_, h1, _⟩ := summable_taylor_weighted ν κ u₀ u₁ hR0 hR1
  set v : ℕ → ℝ := fun m => match m with
    | 0 => 0
    | k + 1 => ((k : ℝ) + 1) * |u (k + 1)| * R ^ k
  have hv : Summable v := by rw [← summable_nat_add_iff 1]; exact h1
  have hd : HasDerivAt (taylorF ν κ u₀ u₁) (∑' m : ℕ, u m * ((m : ℝ) * z ^ (m - 1))) z := by
    refine hasDerivAt_tsum_of_isPreconnected (F := ℝ) (t := Set.Ioo (-R) R)
      (g := fun (m : ℕ) (y : ℝ) => u m * y ^ m)
      (g' := fun (m : ℕ) (y : ℝ) => u m * ((m : ℝ) * y ^ (m - 1)))
      (y₀ := 0) hv isOpen_Ioo isPreconnected_Ioo
      (fun m y _ => ?_) (fun m y hy => ?_) h0mem ?_ hmem
    · exact ((hasDerivAt_pow m y).const_mul (u m)).congr_deriv (by ring)
    · cases m with
      | zero => simp [v]
      | succ k =>
        simp only [v, Real.norm_eq_abs, Nat.add_sub_cancel, abs_mul, abs_pow,
          abs_of_pos (by positivity : (0 : ℝ) < ((k + 1 : ℕ) : ℝ))]
        have hyR : |y| ≤ R := le_of_lt (abs_lt.mpr hy)
        push_cast
        calc |u (k + 1)| * (((k : ℝ) + 1) * |y| ^ k)
            = ((k : ℝ) + 1) * |u (k + 1)| * |y| ^ k := by ring
          _ ≤ ((k : ℝ) + 1) * |u (k + 1)| * R ^ k := by gcongr
    · refine summable_of_ne_finset_zero (s := {0}) (fun n hn => ?_)
      have hn0 : n ≠ 0 := by simpa using hn
      simp [zero_pow hn0]
  have hsum_d : Summable fun m : ℕ => u m * ((m : ℝ) * z ^ (m - 1)) := by
    refine Summable.of_norm_bounded hv (fun m => ?_)
    cases m with
    | zero => simp [v]
    | succ k =>
      simp only [v, Real.norm_eq_abs, Nat.add_sub_cancel, abs_mul, abs_pow,
        abs_of_pos (by positivity : (0 : ℝ) < ((k + 1 : ℕ) : ℝ))]
      push_cast
      calc |u (k + 1)| * (((k : ℝ) + 1) * |z| ^ k)
          = ((k : ℝ) + 1) * |u (k + 1)| * |z| ^ k := by ring
        _ ≤ ((k : ℝ) + 1) * |u (k + 1)| * R ^ k := by gcongr
  have heq : (∑' m : ℕ, u m * ((m : ℝ) * z ^ (m - 1))) = taylorF' ν κ u₀ u₁ z := by
    rw [hsum_d.tsum_eq_zero_add]
    simp only [Nat.cast_zero, zero_mul, mul_zero, zero_add, Nat.add_sub_cancel]
    unfold taylorF'
    congr 1; ext m; push_cast; ring
  exact hd.congr_deriv heq

lemma taylorF'_hasDerivAt (ν κ u₀ u₁ z : ℝ) (hz : |z| < 1) :
    HasDerivAt (taylorF' ν κ u₀ u₁) (taylorF'' ν κ u₀ u₁ z) z := by
  set u := taylorCoeff ν κ u₀ u₁
  set R : ℝ := (|z| + 1) / 2
  have hR0 : 0 ≤ R := by positivity
  have hR1 : R < 1 := by dsimp only [R]; linarith
  have hzR : |z| < R := by dsimp only [R]; linarith
  have hmem : z ∈ Set.Ioo (-R) R := abs_lt.mp hzR
  have h0mem : (0 : ℝ) ∈ Set.Ioo (-R) R :=
    ⟨by dsimp only [R]; linarith [abs_nonneg z], by dsimp only [R]; linarith [abs_nonneg z]⟩
  obtain ⟨_, _, h2⟩ := summable_taylor_weighted ν κ u₀ u₁ hR0 hR1
  set v : ℕ → ℝ := fun m => match m with
    | 0 => 0
    | k + 1 => ((k : ℝ) + 2) * ((k : ℝ) + 1) * |u (k + 2)| * R ^ k
  have hv : Summable v := by rw [← summable_nat_add_iff 1]; exact h2
  have hd : HasDerivAt (taylorF' ν κ u₀ u₁)
      (∑' m : ℕ, ((m : ℝ) + 1) * u (m + 1) * ((m : ℝ) * z ^ (m - 1))) z := by
    refine hasDerivAt_tsum_of_isPreconnected (F := ℝ) (t := Set.Ioo (-R) R)
      (g := fun (m : ℕ) (y : ℝ) => ((m : ℝ) + 1) * u (m + 1) * y ^ m)
      (g' := fun (m : ℕ) (y : ℝ) => ((m : ℝ) + 1) * u (m + 1) * ((m : ℝ) * y ^ (m - 1)))
      (y₀ := 0) hv isOpen_Ioo isPreconnected_Ioo
      (fun m y _ => ?_) (fun m y hy => ?_) h0mem ?_ hmem
    · exact ((hasDerivAt_pow m y).const_mul (((m : ℝ) + 1) * u (m + 1))).congr_deriv (by ring)
    · cases m with
      | zero => simp [v]
      | succ k =>
        simp only [v, Real.norm_eq_abs, Nat.add_sub_cancel, abs_mul, abs_pow,
          abs_of_pos (by positivity : (0 : ℝ) < ((k + 1 : ℕ) : ℝ)),
          abs_of_pos (by positivity : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) + 1)]
        have hyR : |y| ≤ R := le_of_lt (abs_lt.mpr hy)
        push_cast
        calc ((k : ℝ) + 1 + 1) * |u (k + 2)| * (((k : ℝ) + 1) * |y| ^ k)
            = ((k : ℝ) + 2) * ((k : ℝ) + 1) * |u (k + 2)| * |y| ^ k := by ring
          _ ≤ ((k : ℝ) + 2) * ((k : ℝ) + 1) * |u (k + 2)| * R ^ k := by gcongr
    · refine summable_of_ne_finset_zero (s := {0}) (fun n hn => ?_)
      have hn0 : n ≠ 0 := by simpa using hn
      simp [zero_pow hn0]
  have hsum_d : Summable fun m : ℕ => ((m : ℝ) + 1) * u (m + 1) * ((m : ℝ) * z ^ (m - 1)) := by
    refine Summable.of_norm_bounded hv (fun m => ?_)
    cases m with
    | zero => simp [v]
    | succ k =>
      simp only [v, Real.norm_eq_abs, Nat.add_sub_cancel, abs_mul, abs_pow,
        abs_of_pos (by positivity : (0 : ℝ) < ((k + 1 : ℕ) : ℝ)),
        abs_of_pos (by positivity : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) + 1)]
      push_cast
      calc ((k : ℝ) + 1 + 1) * |u (k + 2)| * (((k : ℝ) + 1) * |z| ^ k)
          = ((k : ℝ) + 2) * ((k : ℝ) + 1) * |u (k + 2)| * |z| ^ k := by ring
        _ ≤ ((k : ℝ) + 2) * ((k : ℝ) + 1) * |u (k + 2)| * R ^ k := by gcongr
  have heq : (∑' m : ℕ, ((m : ℝ) + 1) * u (m + 1) * ((m : ℝ) * z ^ (m - 1))) =
      taylorF'' ν κ u₀ u₁ z := by
    rw [hsum_d.tsum_eq_zero_add]
    simp only [Nat.cast_zero, zero_mul, mul_zero, zero_add, Nat.add_sub_cancel]
    unfold taylorF''
    congr 1; ext m; push_cast; ring
  exact hd.congr_deriv heq

lemma taylorF_ode (ν κ u₀ u₁ z : ℝ) (hz : |z| < 1) :
    (1 + z) ^ 2 * taylorF'' ν κ u₀ u₁ z + (1 + z) * taylorF' ν κ u₀ u₁ z +
      (κ ^ 2 * (1 + z) ^ 2 - ν ^ 2) * taylorF ν κ u₀ u₁ z = 0 := by
  set u := taylorCoeff ν κ u₀ u₁
  have hspec := taylorState_spec ν κ u₀ u₁
  obtain ⟨hs0_abs, hs1_abs, hs2_abs⟩ :=
    summable_taylor_weighted ν κ u₀ u₁ (abs_nonneg z) hz
  have h_s0 : Summable fun n : ℕ => u n * z ^ n := by
    refine Summable.of_norm_bounded hs0_abs (fun n => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_pow]
  have h_s1 : Summable fun n : ℕ => ((n : ℝ) + 1) * u (n + 1) * z ^ n := by
    refine Summable.of_norm_bounded hs1_abs (fun n => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow,
      abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
  have h_s2 : Summable fun n : ℕ => ((n : ℝ) + 2) * ((n : ℝ) + 1) * u (n + 2) * z ^ n := by
    refine Summable.of_norm_bounded hs2_abs (fun n => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_pow,
      abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 2),
      abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
  have h_zf'' : Summable fun n : ℕ => 2 * (n : ℝ) * ((n : ℝ) + 1) * u (n + 1) * z ^ n := by
    rw [← summable_nat_add_iff 1]
    refine (h_s2.mul_left (2 * z)).congr (fun n => ?_)
    push_cast; ring
  have heq_zf'' : 2 * z * taylorF'' ν κ u₀ u₁ z =
      ∑' n : ℕ, 2 * (n : ℝ) * ((n : ℝ) + 1) * u (n + 1) * z ^ n := by
    unfold taylorF''
    rw [← tsum_mul_left, h_zf''.tsum_eq_zero_add]
    simp only [Nat.cast_zero, mul_zero, zero_mul, zero_add]
    congr 1; ext n; push_cast; ring
  have h_z2f'' : Summable fun n : ℕ => (n : ℝ) * ((n : ℝ) - 1) * u n * z ^ n := by
    rw [← summable_nat_add_iff 2]
    refine (h_s2.mul_left (z ^ 2)).congr (fun n => ?_)
    push_cast; ring
  have heq_z2f'' : z ^ 2 * taylorF'' ν κ u₀ u₁ z =
      ∑' n : ℕ, (n : ℝ) * ((n : ℝ) - 1) * u n * z ^ n := by
    unfold taylorF''
    rw [← tsum_mul_left, h_z2f''.tsum_eq_zero_add]
    have h1_sum : Summable fun n : ℕ =>
        ((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) - 1) * u (n + 1) * z ^ (n + 1) :=
      (summable_nat_add_iff 1).mpr h_z2f''
    rw [h1_sum.tsum_eq_zero_add]
    simp only [Nat.cast_zero, zero_mul, zero_add, Nat.cast_one, sub_self, mul_zero]
    congr 1; ext n; push_cast; ring
  have h_zf' : Summable fun n : ℕ => (n : ℝ) * u n * z ^ n := by
    rw [← summable_nat_add_iff 1]
    refine (h_s1.mul_left z).congr (fun n => ?_)
    push_cast; ring
  have heq_zf' : z * taylorF' ν κ u₀ u₁ z = ∑' n : ℕ, (n : ℝ) * u n * z ^ n := by
    unfold taylorF'
    rw [← tsum_mul_left, h_zf'.tsum_eq_zero_add]
    simp only [Nat.cast_zero, zero_mul, zero_add]
    congr 1; ext n; push_cast; ring
  have h_zf : Summable fun n : ℕ => 2 * κ ^ 2 * prevU u n * z ^ n := by
    rw [← summable_nat_add_iff 1]
    refine (h_s0.mul_left (2 * κ ^ 2 * z)).congr (fun n => ?_)
    simp only [prevU]; ring
  have heq_zf : 2 * κ ^ 2 * z * taylorF ν κ u₀ u₁ z =
      ∑' n : ℕ, 2 * κ ^ 2 * prevU u n * z ^ n := by
    unfold taylorF
    rw [← tsum_mul_left, h_zf.tsum_eq_zero_add]
    simp only [prevU, mul_zero, zero_mul, zero_add]
    congr 1; ext n; ring
  have h_z2f : Summable fun n : ℕ => κ ^ 2 * prev2U u n * z ^ n := by
    rw [← summable_nat_add_iff 2]
    refine (h_s0.mul_left (κ ^ 2 * z ^ 2)).congr (fun n => ?_)
    simp only [prev2U]; ring
  have heq_z2f : κ ^ 2 * z ^ 2 * taylorF ν κ u₀ u₁ z =
      ∑' n : ℕ, κ ^ 2 * prev2U u n * z ^ n := by
    unfold taylorF
    rw [← tsum_mul_left, h_z2f.tsum_eq_zero_add]
    have h1_sum : Summable fun n : ℕ => κ ^ 2 * prev2U u (n + 1) * z ^ (n + 1) :=
      (summable_nat_add_iff 1).mpr h_z2f
    rw [h1_sum.tsum_eq_zero_add]
    simp only [prev2U, mul_zero, zero_mul, zero_add]
    congr 1; ext n; ring
  have h_cf : Summable fun n : ℕ => (κ ^ 2 - ν ^ 2) * (u n * z ^ n) :=
    h_s0.mul_left (κ ^ 2 - ν ^ 2)
  have hexpand : (1 + z) ^ 2 * taylorF'' ν κ u₀ u₁ z + (1 + z) * taylorF' ν κ u₀ u₁ z +
      (κ ^ 2 * (1 + z) ^ 2 - ν ^ 2) * taylorF ν κ u₀ u₁ z =
      taylorF'' ν κ u₀ u₁ z + 2 * z * taylorF'' ν κ u₀ u₁ z + z ^ 2 * taylorF'' ν κ u₀ u₁ z +
      taylorF' ν κ u₀ u₁ z + z * taylorF' ν κ u₀ u₁ z +
      (κ ^ 2 - ν ^ 2) * taylorF ν κ u₀ u₁ z + 2 * κ ^ 2 * z * taylorF ν κ u₀ u₁ z +
      κ ^ 2 * z ^ 2 * taylorF ν κ u₀ u₁ z := by ring
  rw [hexpand, heq_zf'', heq_z2f'', heq_zf', heq_zf, heq_z2f]
  have heq_cf : (κ ^ 2 - ν ^ 2) * taylorF ν κ u₀ u₁ z =
      ∑' n : ℕ, (κ ^ 2 - ν ^ 2) * (u n * z ^ n) := by
    unfold taylorF; rw [tsum_mul_left]
  rw [heq_cf]
  unfold taylorF'' taylorF'
  rw [← h_s2.tsum_add h_zf'',
      ← (h_s2.add h_zf'').tsum_add h_z2f'',
      ← ((h_s2.add h_zf'').add h_z2f'').tsum_add h_s1,
      ← (((h_s2.add h_zf'').add h_z2f'').add h_s1).tsum_add h_zf',
      ← ((((h_s2.add h_zf'').add h_z2f'').add h_s1).add h_zf').tsum_add h_cf,
      ← (((((h_s2.add h_zf'').add h_z2f'').add h_s1).add h_zf').add h_cf).tsum_add h_zf,
      ← ((((((h_s2.add h_zf'').add h_z2f'').add h_s1).add h_zf').add h_cf).add h_zf).tsum_add h_z2f]
  have hterm_zero : ∀ n : ℕ,
      ((n : ℝ) + 2) * ((n : ℝ) + 1) * u (n + 2) * z ^ n +
      2 * (n : ℝ) * ((n : ℝ) + 1) * u (n + 1) * z ^ n +
      (n : ℝ) * ((n : ℝ) - 1) * u n * z ^ n +
      ((n : ℝ) + 1) * u (n + 1) * z ^ n +
      (n : ℝ) * u n * z ^ n +
      (κ ^ 2 - ν ^ 2) * (u n * z ^ n) +
      2 * κ ^ 2 * prevU u n * z ^ n +
      κ ^ 2 * prev2U u n * z ^ n = 0 := by
    intro n
    have hrec := hspec.2.2 n
    linear_combination z ^ n * hrec
  simp_rw [hterm_zero]
  exact tsum_zero

/-! ### 4. Energy Grönwall ODE uniqueness on `[-q, q]` -/

lemma ode_uniqueness_Icc {ν κ q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {w w' w'' : ℝ → ℝ}
    (hw0 : w 0 = 0) (hw'0 : w' 0 = 0)
    (hd1 : ∀ z, |z| < 1 → HasDerivAt w (w' z) z)
    (hd2 : ∀ z, |z| < 1 → HasDerivAt w' (w'' z) z)
    (hode : ∀ z, |z| < 1 →
      (1 + z) ^ 2 * w'' z + (1 + z) * w' z + (κ ^ 2 * (1 + z) ^ 2 - ν ^ 2) * w z = 0) :
    ∀ z ∈ Set.Icc (-q) q, w z = 0 := by
  set E : ℝ → ℝ := fun z => w z ^ 2 + ((1 + z) * w' z) ^ 2
  set M : ℝ := (1 + 4 * κ ^ 2 + ν ^ 2) / (1 - q)
  have hM_pos : 0 < M := by positivity
  have hE0 : E 0 = 0 := by simp [E, hw0, hw'0]
  have hE_nn : ∀ z, 0 ≤ E z := fun z => by positivity
  have hE_deriv : ∀ z ∈ Set.Icc (-q) q,
      ∃ E' : ℝ, HasDerivAt E E' z ∧ |E'| ≤ M * E z := by
    intro z hz
    have hz_lt : |z| < 1 := by
      rw [abs_lt]; constructor <;> linarith [hz.1, hz.2]
    have h1z_pos : 0 < 1 + z := by linarith [hz.1]
    have h1z_ge : 1 - q ≤ 1 + z := by linarith [hz.1]
    have h1z_le : 1 + z ≤ 2 := by linarith [hz.2]
    have h1 := (hd1 z hz_lt).pow 2
    have hzw' : HasDerivAt (fun t => (1 + t) * w' t)
        (w' z + (1 + z) * w'' z) z := by
      have ha : HasDerivAt (fun t : ℝ => 1 + t) 1 z := (hasDerivAt_id z).const_add 1
      exact (ha.mul (hd2 z hz_lt)).congr_deriv (by ring)
    have h2 := hzw'.pow 2
    have hE' := h1.add h2
    refine ⟨_, hE', ?_⟩
    have hode_z := hode z hz_lt
    have hzw'_eq : w' z + (1 + z) * w'' z =
        -(κ ^ 2 * (1 + z) ^ 2 - ν ^ 2) / (1 + z) * w z := by
      field_simp [h1z_pos.ne']
      linear_combination hode_z
    have hderiv_val : 2 * w z ^ (2 - 1) * w' z +
        2 * ((1 + z) * w' z) ^ (2 - 1) * (w' z + (1 + z) * w'' z) =
        2 * w z * ((1 + z) * w' z) *
          ((1 - (κ ^ 2 * (1 + z) ^ 2 - ν ^ 2)) / (1 + z)) := by
      rw [hzw'_eq]
      field_simp [h1z_pos.ne']
      ring
    simp only [Nat.cast_ofNat]
    rw [hderiv_val, abs_mul]
    have hamgm : |2 * w z * ((1 + z) * w' z)| ≤ E z := by
      dsimp only [E]
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      nlinarith [sq_abs (w z), sq_abs ((1 + z) * w' z),
        sq_nonneg (|w z| - |(1 + z) * w' z|)]
    have hfac : |(1 - (κ ^ 2 * (1 + z) ^ 2 - ν ^ 2)) / (1 + z)| ≤ M := by
      rw [abs_div, abs_of_pos h1z_pos]
      have hnum : |1 - (κ ^ 2 * (1 + z) ^ 2 - ν ^ 2)| ≤ 1 + 4 * κ ^ 2 + ν ^ 2 := by
        have hsq : (1 + z) ^ 2 ≤ 4 := by nlinarith
        have hκ : 0 ≤ κ ^ 2 := sq_nonneg κ
        have hν : 0 ≤ ν ^ 2 := sq_nonneg ν
        rw [abs_le]
        constructor <;> nlinarith
      calc |1 - (κ ^ 2 * (1 + z) ^ 2 - ν ^ 2)| / (1 + z)
          ≤ (1 + 4 * κ ^ 2 + ν ^ 2) / (1 + z) := by
            exact div_le_div_of_nonneg_right hnum h1z_pos.le
        _ ≤ (1 + 4 * κ ^ 2 + ν ^ 2) / (1 - q) := by
            exact div_le_div_of_nonneg_left (by positivity) (by linarith) h1z_ge
    calc |2 * w z * ((1 + z) * w' z)| * |(1 - (κ ^ 2 * (1 + z) ^ 2 - ν ^ 2)) / (1 + z)|
        ≤ E z * M := by gcongr
      _ = M * E z := mul_comm _ _
  intro z hz
  have hEz0 : E z = 0 := by
    rcases le_or_gt 0 z with hz0 | hz0
    · set h : ℝ → ℝ := fun t => E t * Real.exp (-M * t)
      have hh_anti : AntitoneOn h (Set.Icc 0 q) := by
        apply antitoneOn_of_deriv_nonpos (convex_Icc 0 q)
        · intro t ht
          obtain ⟨E', hE', _⟩ := hE_deriv t ⟨by linarith [ht.1], ht.2⟩
          have hexp : HasDerivAt (fun s => Real.exp (-M * s)) (-M * Real.exp (-M * t)) t :=
            (hasDerivAt_comp_real ((hasDerivAt_id t).const_mul (-M))
              (Real.hasDerivAt_exp (-M * t))).congr_deriv (by ring)
          exact (hE'.mul hexp).continuousAt.continuousWithinAt
        · intro t ht
          rw [interior_Icc] at ht
          have ht' : t ∈ Set.Icc (-q) q := ⟨by linarith [ht.1], ht.2.le⟩
          obtain ⟨E', hE', _⟩ := hE_deriv t ht'
          have hexp : HasDerivAt (fun s => Real.exp (-M * s)) (-M * Real.exp (-M * t)) t :=
            (hasDerivAt_comp_real ((hasDerivAt_id t).const_mul (-M))
              (Real.hasDerivAt_exp (-M * t))).congr_deriv (by ring)
          exact (hE'.mul hexp).differentiableAt.differentiableWithinAt
        · intro t ht
          rw [interior_Icc] at ht
          have ht' : t ∈ Set.Icc (-q) q := ⟨by linarith [ht.1], ht.2.le⟩
          obtain ⟨E', hE', hbd⟩ := hE_deriv t ht'
          have hexp : HasDerivAt (fun s => Real.exp (-M * s)) (-M * Real.exp (-M * t)) t :=
            (hasDerivAt_comp_real ((hasDerivAt_id t).const_mul (-M))
              (Real.hasDerivAt_exp (-M * t))).congr_deriv (by ring)
          have hdh : deriv h t = E' * Real.exp (-M * t) + E t * (-M * Real.exp (-M * t)) :=
            (hE'.mul hexp).deriv
          rw [hdh]
          have hle : E' ≤ M * E t := le_trans (le_abs_self _) hbd
          have hexp_pos : 0 < Real.exp (-M * t) := Real.exp_pos _
          nlinarith
      have hle : h z ≤ h 0 := hh_anti ⟨le_rfl, hq0.le⟩ ⟨hz0, hz.2⟩ hz0
      have h0_eq : h 0 = 0 := by simp [h, hE0]
      rw [h0_eq] at hle
      have hexp_pos : 0 < Real.exp (-M * z) := Real.exp_pos _
      have hEz_le : E z ≤ 0 := by nlinarith [hE_nn z]
      exact le_antisymm hEz_le (hE_nn z)
    · set h : ℝ → ℝ := fun t => E t * Real.exp (M * t)
      have hh_mono : MonotoneOn h (Set.Icc (-q) 0) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc (-q) 0)
        · intro t ht
          obtain ⟨E', hE', _⟩ := hE_deriv t ⟨ht.1, by linarith [ht.2]⟩
          have hexp : HasDerivAt (fun s => Real.exp (M * s)) (M * Real.exp (M * t)) t :=
            (hasDerivAt_comp_real ((hasDerivAt_id t).const_mul M)
              (Real.hasDerivAt_exp (M * t))).congr_deriv (by ring)
          exact (hE'.mul hexp).continuousAt.continuousWithinAt
        · intro t ht
          rw [interior_Icc] at ht
          have ht' : t ∈ Set.Icc (-q) q := ⟨ht.1.le, by linarith [ht.2]⟩
          obtain ⟨E', hE', _⟩ := hE_deriv t ht'
          have hexp : HasDerivAt (fun s => Real.exp (M * s)) (M * Real.exp (M * t)) t :=
            (hasDerivAt_comp_real ((hasDerivAt_id t).const_mul M)
              (Real.hasDerivAt_exp (M * t))).congr_deriv (by ring)
          exact (hE'.mul hexp).differentiableAt.differentiableWithinAt
        · intro t ht
          rw [interior_Icc] at ht
          have ht' : t ∈ Set.Icc (-q) q := ⟨ht.1.le, by linarith [ht.2]⟩
          obtain ⟨E', hE', hbd⟩ := hE_deriv t ht'
          have hexp : HasDerivAt (fun s => Real.exp (M * s)) (M * Real.exp (M * t)) t :=
            (hasDerivAt_comp_real ((hasDerivAt_id t).const_mul M)
              (Real.hasDerivAt_exp (M * t))).congr_deriv (by ring)
          have hdh : deriv h t = E' * Real.exp (M * t) + E t * (M * Real.exp (M * t)) :=
            (hE'.mul hexp).deriv
          rw [hdh]
          have hge : -(M * E t) ≤ E' := by linarith [neg_abs_le E']
          have hexp_pos : 0 < Real.exp (M * t) := Real.exp_pos _
          nlinarith
      have hle : h z ≤ h 0 := hh_mono ⟨hz.1, hz0.le⟩ ⟨by linarith, le_rfl⟩ hz0.le
      have h0_eq : h 0 = 0 := by simp [h, hE0]
      rw [h0_eq] at hle
      have hexp_pos : 0 < Real.exp (M * z) := Real.exp_pos _
      have hEz_le : E z ≤ 0 := by nlinarith [hE_nn z]
      exact le_antisymm hEz_le (hE_nn z)
  have hsq : w z ^ 2 = 0 := by
    dsimp only [E] at hEz0
    nlinarith [sq_nonneg (w z), sq_nonneg ((1 + z) * w' z)]
  exact sq_eq_zero_iff.mp hsq

/-! ### 5. Cauchy product, term-by-term interval integration, and main theorem -/

lemma hasSum_even_of_odd_zero {F : ℕ → ℝ} {S : ℝ}
    (hF : HasSum F S) (hodd : ∀ n : ℕ, F (2 * n + 1) = 0) :
    HasSum (fun n : ℕ => F (2 * n)) S := by
  have hsum_even : Summable (fun n : ℕ => F (2 * n)) :=
    hF.summable.comp_injective (fun a b h => by omega)
  rw [hsum_even.hasSum_iff_tendsto_nat]
  have ht := hF.tendsto_sum_nat.comp (tendsto_atTop_atTop_of_monotone
    (fun a b h => Nat.mul_le_mul_left 2 h) (fun b => ⟨b, by omega⟩))
  refine ht.congr (fun N => ?_)
  dsimp only [Function.comp_apply]
  induction N with
  | zero => simp
  | succ N ih =>
    have h2 : 2 * (N + 1) = 2 * N + 1 + 1 := by omega
    rw [h2, Finset.sum_range_succ, Finset.sum_range_succ, hodd N, add_zero, ih,
      Finset.sum_range_succ]

lemma bessel_comb_eq_taylorF (ν κ A B q u₀ u₁ : ℝ)
    (hκ_pos : 0 < κ) (hq0 : 0 < q) (hq1 : q < 1)
    (hu₀ : u₀ = A * besselJ ν κ + B * besselY ν κ)
    (hu₁ : u₁ = κ * (A * deriv (besselJ ν) κ + B * deriv (besselY ν) κ)) :
    ∀ z ∈ Set.Icc (-q) q,
      A * besselJ ν (κ * (1 + z)) + B * besselY ν (κ * (1 + z)) = taylorF ν κ u₀ u₁ z := by
  obtain ⟨J', J'', hJ1, hJ2, hJode⟩ := besselJ_ode ν
  obtain ⟨Y', Y'', hY1, hY2, hYode⟩ := besselY_ode ν
  have hJ'_eq : J' κ = deriv (besselJ ν) κ := (hJ1 κ hκ_pos).deriv.symm
  have hY'_eq : Y' κ = deriv (besselY ν) κ := (hY1 κ hκ_pos).deriv.symm
  let g : ℝ → ℝ := fun z => A * besselJ ν (κ * (1 + z)) + B * besselY ν (κ * (1 + z))
  let g' : ℝ → ℝ := fun z => κ * (A * J' (κ * (1 + z)) + B * Y' (κ * (1 + z)))
  let g'' : ℝ → ℝ := fun z => κ ^ 2 * (A * J'' (κ * (1 + z)) + B * Y'' (κ * (1 + z)))
  have hg1 : ∀ z, |z| < 1 → HasDerivAt g (g' z) z := by
    intro z hz
    have h1z : 0 < 1 + z := by linarith [(abs_lt.mp hz).1]
    have harg : 0 < κ * (1 + z) := mul_pos hκ_pos h1z
    have hlin : HasDerivAt (fun t : ℝ => κ * (1 + t)) κ z :=
      (((hasDerivAt_id z).const_add (1 : ℝ)).const_mul κ).congr_deriv (by ring)
    have h1 := (hasDerivAt_comp_real hlin (hJ1 _ harg)).const_mul A
    have h2 := (hasDerivAt_comp_real hlin (hY1 _ harg)).const_mul B
    exact (h1.add h2).congr_deriv (by dsimp only [g']; ring)
  have hg2 : ∀ z, |z| < 1 → HasDerivAt g' (g'' z) z := by
    intro z hz
    have h1z : 0 < 1 + z := by linarith [(abs_lt.mp hz).1]
    have harg : 0 < κ * (1 + z) := mul_pos hκ_pos h1z
    have hlin : HasDerivAt (fun t : ℝ => κ * (1 + t)) κ z :=
      (((hasDerivAt_id z).const_add (1 : ℝ)).const_mul κ).congr_deriv (by ring)
    have h1 := (hasDerivAt_comp_real hlin (hJ2 _ harg)).const_mul A
    have h2 := (hasDerivAt_comp_real hlin (hY2 _ harg)).const_mul B
    exact ((h1.add h2).const_mul κ).congr_deriv (by dsimp only [g'']; ring)
  have hg_ode : ∀ z, |z| < 1 →
      (1 + z) ^ 2 * g'' z + (1 + z) * g' z + (κ ^ 2 * (1 + z) ^ 2 - ν ^ 2) * g z = 0 := by
    intro z hz
    have h1z : 0 < 1 + z := by linarith [(abs_lt.mp hz).1]
    have harg : 0 < κ * (1 + z) := mul_pos hκ_pos h1z
    have h1 := hJode (κ * (1 + z)) harg
    have h2 := hYode (κ * (1 + z)) harg
    dsimp only [g, g', g'']
    linear_combination A * h1 + B * h2
  have hw0 : g 0 - taylorF ν κ u₀ u₁ 0 = 0 := by
    have hg0 : g 0 = u₀ := by dsimp only [g]; rw [add_zero, mul_one, hu₀]
    rw [hg0, taylorF_zero, sub_self]
  have hw'0 : g' 0 - taylorF' ν κ u₀ u₁ 0 = 0 := by
    have hg'0 : g' 0 = u₁ := by
      dsimp only [g']; rw [add_zero, mul_one, hJ'_eq, hY'_eq, hu₁]
    rw [hg'0, taylorF'_zero, sub_self]
  have hw := ode_uniqueness_Icc hq0 hq1 (ν := ν) (κ := κ)
    (w := fun z => g z - taylorF ν κ u₀ u₁ z)
    (w' := fun z => g' z - taylorF' ν κ u₀ u₁ z)
    (w'' := fun z => g'' z - taylorF'' ν κ u₀ u₁ z)
    hw0 hw'0
    (fun z hz => (hg1 z hz).sub (taylorF_hasDerivAt ν κ u₀ u₁ z hz))
    (fun z hz => (hg2 z hz).sub (taylorF'_hasDerivAt ν κ u₀ u₁ z hz))
    (fun z hz => by linear_combination hg_ode z hz - taylorF_ode ν κ u₀ u₁ z hz)
  intro z hz
  exact sub_eq_zero.mp (hw z hz)

lemma hasSum_powSer_sq_pointwise (u : ℕ → ℝ) {q z : ℝ} (hz : |z| ≤ q)
    (huq : Summable fun n : ℕ => |u n| * q ^ n) :
    HasSum (fun m : ℕ => (∑ j ∈ Finset.range (m + 1), u j * u (m - j)) * z ^ m)
      ((∑' n : ℕ, u n * z ^ n) ^ 2) := by
  have huz : Summable fun n : ℕ => ‖u n * z ^ n‖ := by
    refine huq.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg z) hz n) (abs_nonneg _)
  have hcp := hasSum_sum_range_mul_of_summable_norm huz huz
  rw [← sq] at hcp
  refine hcp.congr_fun (fun m => ?_)
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjle : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hpow : z ^ j * z ^ (m - j) = z ^ m := by rw [← pow_add, Nat.add_sub_of_le hjle]
  rw [← hpow]; ring

lemma hasSum_integral_powSer_sq_raw (u : ℕ → ℝ) (q : ℝ) (hq0 : 0 < q)
    (huq_base : Summable fun n : ℕ => |u n| * q ^ n) :
    HasSum
      (fun m : ℕ => ∫ z in -q..q, (∑ j ∈ Finset.range (m + 1), u j * u (m - j)) * z ^ m)
      (∫ z in -q..q, (∑' n : ℕ, u n * z ^ n) ^ 2) := by
  have huq_eq : (fun n : ℕ => |u n| * q ^ n) = (fun n : ℕ => ‖|u n| * q ^ n‖) := by
    ext n
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) (pow_nonneg hq0.le _))]
  have huq : Summable fun n : ℕ => ‖|u n| * q ^ n‖ := huq_eq ▸ huq_base
  let B : ℕ → ℝ := fun m =>
    ∑ j ∈ Finset.range (m + 1), (|u j| * q ^ j) * (|u (m - j)| * q ^ (m - j))
  have hBsum : Summable B :=
    summable_sum_mul_range_of_summable_norm'
      (f := fun n : ℕ => |u n| * q ^ n) (g := fun n : ℕ => |u n| * q ^ n)
      huq huq_base huq huq_base
  let F : ℕ → ℝ → ℝ := fun m z => (∑ j ∈ Finset.range (m + 1), u j * u (m - j)) * z ^ m
  let G : ℝ → ℝ := fun z => (∑' n : ℕ, u n * z ^ n) ^ 2
  have hbound : ∀ m : ℕ, ∀ z ∈ Set.Icc (-q) q, ‖F m z‖ ≤ B m := by
    intro m z hzu
    have hz_abs : |z| ≤ q := abs_le.mpr hzu
    dsimp only [F, B]
    rw [Real.norm_eq_abs, abs_mul, abs_pow]
    calc |∑ j ∈ Finset.range (m + 1), u j * u (m - j)| * |z| ^ m
        ≤ (∑ j ∈ Finset.range (m + 1), |u j * u (m - j)|) * q ^ m :=
          mul_le_mul (Finset.abs_sum_le_sum_abs _ _)
            (pow_le_pow_left₀ (abs_nonneg z) hz_abs m)
            (pow_nonneg (abs_nonneg z) m)
            (Finset.sum_nonneg fun _ _ => abs_nonneg _)
      _ = ∑ j ∈ Finset.range (m + 1), |u j| * |u (m - j)| * q ^ m := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => by rw [abs_mul]
      _ = ∑ j ∈ Finset.range (m + 1), (|u j| * q ^ j) * (|u (m - j)| * q ^ (m - j)) := by
          refine Finset.sum_congr rfl fun j hj => ?_
          have hjle : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          have hpow : q ^ j * q ^ (m - j) = q ^ m := by rw [← pow_add, Nat.add_sub_of_le hjle]
          rw [← hpow]; ring
  have hG_cont : ContinuousOn G (Set.Icc (-q) q) := by
    have h1 : ContinuousOn (fun z : ℝ => ∑' n : ℕ, u n * z ^ n) (Set.Icc (-q) q) := by
      refine continuousOn_tsum (fun n => (continuous_const.mul (continuous_pow n)).continuousOn)
        huq_base (fun n z hz => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg z) (abs_le.mpr hz) n) (abs_nonneg _)
    exact h1.pow 2
  have hG_int : IntervalIntegrable G volume (-q) q := by
    apply ContinuousOn.intervalIntegrable
    rwa [Set.uIcc_of_le (by linarith : -q ≤ q)]
  have hF_int : ∀ m : ℕ, IntervalIntegrable (F m) volume (-q) q := fun m =>
    (continuous_const.mul (continuous_pow m)).intervalIntegrable _ _
  have hInt_norm : ∀ m : ℕ, ‖∫ z in -q..q, F m z‖ ≤ B m * |q - (-q)| := by
    intro m
    refine intervalIntegral.norm_integral_le_of_norm_le_const (fun z hz => ?_)
    rw [Set.uIoc_of_le (by linarith : -q ≤ q)] at hz
    exact hbound m z ⟨hz.1.le, hz.2⟩
  have hInt_sum : Summable (fun m : ℕ => ∫ z in -q..q, F m z) := by
    refine Summable.of_norm_bounded (hBsum.mul_right |q - (-q)|) hInt_norm
  rw [hInt_sum.hasSum_iff_tendsto_nat, tendsto_iff_norm_sub_tendsto_zero]
  have htail_le : ∀ N : ℕ,
      ‖(∑ m ∈ Finset.range N, ∫ z in -q..q, F m z) - ∫ z in -q..q, G z‖ ≤
        ((∑' m : ℕ, B m) - ∑ m ∈ Finset.range N, B m) * |q - (-q)| := by
    intro N
    have hS_int : IntervalIntegrable (fun z => ∑ m ∈ Finset.range N, F m z) volume (-q) q :=
      (continuous_finsetSum (Finset.range N) fun m _ =>
        continuous_const.mul (continuous_pow m)).intervalIntegrable _ _
    rw [← intervalIntegral.integral_finsetSum (fun m _ => hF_int m),
      ← intervalIntegral.integral_sub hS_int hG_int]
    refine intervalIntegral.norm_integral_le_of_norm_le_const (fun z hz => ?_)
    rw [Set.uIoc_of_le (by linarith : -q ≤ q)] at hz
    have hzu : z ∈ Set.Icc (-q) q := ⟨hz.1.le, hz.2⟩
    have hFz : HasSum (fun m => F m z) (G z) :=
      hasSum_powSer_sq_pointwise u (abs_le.mpr hzu) huq_base
    have hFz_sum : Summable (fun m => F m z) := hFz.summable
    have hFz_split : (∑ m ∈ Finset.range N, F m z) + ∑' k : ℕ, F (k + N) z = G z := by
      rw [hFz_sum.sum_add_tsum_nat_add N, hFz.tsum_eq]
    have hdiff : (∑ m ∈ Finset.range N, F m z) - G z = -(∑' k : ℕ, F (k + N) z) := by
      linarith
    have hB_split : (∑ m ∈ Finset.range N, B m) + ∑' k : ℕ, B (k + N) = ∑' m : ℕ, B m :=
      hBsum.sum_add_tsum_nat_add N
    have hB_tail : (∑' m : ℕ, B m) - ∑ m ∈ Finset.range N, B m = ∑' k : ℕ, B (k + N) := by
      linarith
    have hB_shift : Summable (fun k : ℕ => B (k + N)) := (summable_nat_add_iff N).mpr hBsum
    have hFn_shift : Summable (fun k : ℕ => ‖F (k + N) z‖) :=
      hB_shift.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => hbound (k + N) z hzu)
    rw [hdiff, norm_neg, hB_tail]
    exact le_trans (norm_tsum_le_tsum_norm hFn_shift)
      (hFn_shift.tsum_le_tsum (fun k => hbound (k + N) z hzu) hB_shift)
  have hzero : Tendsto (fun N : ℕ => ((∑' m : ℕ, B m) - ∑ m ∈ Finset.range N, B m) * |q - (-q)|)
      atTop (𝓝 0) := by
    have h1 := ((tendsto_const_nhds (x := ∑' m : ℕ, B m)).sub
      hBsum.hasSum.tendsto_sum_nat).mul_const |q - (-q)|
    simpa using h1
  exact squeeze_zero (fun _ => norm_nonneg _) htail_le hzero

lemma hasSum_integral_powSer_sq (u : ℕ → ℝ) (c q : ℝ) (hq0 : 0 < q)
    (huq_base : Summable fun n : ℕ => |u n| * q ^ n) :
    HasSum
      (fun n : ℕ => 2 * c * q ^ (2 * n + 1) / (2 * (n : ℝ) + 1) *
        ∑ j ∈ Finset.range (2 * n + 1), u j * u (2 * n - j))
      (c * ∫ z in -q..q, (∑' n : ℕ, u n * z ^ n) ^ 2) := by
  have hterm_int := hasSum_integral_powSer_sq_raw u q hq0 huq_base
  have hint_pow : ∀ m : ℕ,
      (∫ z in -q..q, (∑ j ∈ Finset.range (m + 1), u j * u (m - j)) * z ^ m) =
      (∑ j ∈ Finset.range (m + 1), u j * u (m - j)) *
        ((q ^ (m + 1) - (-q) ^ (m + 1)) / ((m : ℝ) + 1)) := by
    intro m
    rw [intervalIntegral.integral_const_mul, integral_pow]
  have hodd : ∀ n : ℕ,
      (∫ z in -q..q, (∑ j ∈ Finset.range (2 * n + 1 + 1), u j * u (2 * n + 1 - j)) *
        z ^ (2 * n + 1)) = 0 := by
    intro n
    rw [hint_pow]
    have heven : (-q) ^ (2 * n + 1 + 1) = q ^ (2 * n + 1 + 1) := by
      have : 2 * n + 1 + 1 = 2 * (n + 1) := by omega
      rw [this, pow_mul, neg_sq, ← pow_mul]
    rw [heven, sub_self, zero_div, mul_zero]
  have hscaled := (hasSum_even_of_odd_zero hterm_int hodd).mul_left c
  refine hscaled.congr_fun (fun n => ?_)
  rw [hint_pow]
  have hpow_neg : (-q) ^ (2 * n + 1) = -(q ^ (2 * n + 1)) := by
    rw [pow_succ, pow_mul, neg_sq, ← pow_mul]; ring
  rw [hpow_neg]
  push_cast
  ring

lemma hasSum_integral_taylorF_sq (ν κ u₀ u₁ c q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) :
    HasSum (integralTerm ν κ u₀ u₁ c q) (c * ∫ z in -q..q, taylorF ν κ u₀ u₁ z ^ 2) :=
  hasSum_integral_powSer_sq (taylorCoeff ν κ u₀ u₁) c q hq0
    (summable_taylor_weighted ν κ u₀ u₁ hq0.le hq1).1

lemma main_general (ν a b k A B c q κ u₀ u₁ : ℝ)
    (ha : 0 < a) (hab : a < b) (hk : 0 < k)
    (hc : c = (a + b) / 2) (hq : q = (b - a) / (b + a)) (hκ : κ = k * c)
    (hu₀ : u₀ = A * besselJ ν κ + B * besselY ν κ)
    (hu₁ : u₁ = κ * (A * deriv (besselJ ν) κ + B * deriv (besselY ν) κ)) :
    HasSum (integralTerm ν κ u₀ u₁ c q)
      (∫ r in a..b, (A * besselJ ν (k * r) + B * besselY ν (k * r)) ^ 2) := by
  have hc_pos : 0 < c := by rw [hc]; linarith
  have hκ_pos : 0 < κ := by rw [hκ]; exact mul_pos hk hc_pos
  have hq0 : 0 < q := by rw [hq]; exact div_pos (by linarith) (by linarith)
  have hq1 : q < 1 := by
    rw [hq, div_lt_one (by linarith)]
    linarith
  have hgf := bessel_comb_eq_taylorF ν κ A B q u₀ u₁ hκ_pos hq0 hq1 hu₀ hu₁
  have hsum := hasSum_integral_taylorF_sq ν κ u₀ u₁ c q hq0 hq1
  have hint_eq : (c * ∫ z in -q..q, taylorF ν κ u₀ u₁ z ^ 2) =
      ∫ r in a..b, (A * besselJ ν (k * r) + B * besselY ν (k * r)) ^ 2 := by
    have hfg_int : (∫ z in -q..q, taylorF ν κ u₀ u₁ z ^ 2) =
        ∫ z in -q..q, (A * besselJ ν (κ * (1 + z)) + B * besselY ν (κ * (1 + z))) ^ 2 := by
      refine intervalIntegral.integral_congr (fun z hz => ?_)
      rw [Set.uIcc_of_le (by linarith : -q ≤ q)] at hz
      rw [hgf z hz]
    rw [hfg_int]
    have hcomp := intervalIntegral.mul_integral_comp_mul_add (a := -q) (b := q) (c := c) (d := c)
      (f := fun r : ℝ => (A * besselJ ν (k * r) + B * besselY ν (k * r)) ^ 2)
    have harg1 : c * (-q) + c = a := by
      rw [hc, hq]
      have hba_pos : b + a ≠ 0 := by linarith
      field_simp [hba_pos]
      ring
    have harg2 : c * q + c = b := by
      rw [hc, hq]
      have hba_pos : b + a ≠ 0 := by linarith
      field_simp [hba_pos]
      ring
    have hfun : (fun z : ℝ => (A * besselJ ν (k * (c * z + c)) + B * besselY ν (k * (c * z + c))) ^ 2) =
        fun z => (A * besselJ ν (κ * (1 + z)) + B * besselY ν (κ * (1 + z))) ^ 2 := by
      ext z
      have harg : k * (c * z + c) = κ * (1 + z) := by rw [hκ]; ring
      rw [harg]
    rw [harg1, harg2, hfun] at hcomp
    exact hcomp
  rwa [hint_eq] at hsum

end MO116682Proof

theorem OMA.solution : type_of% @OMA.S_mo_116682.main := by
  intro ν a b k V ha hab hk J Y D _hD A B c q κ u₀ u₁
  exact MO116682Proof.main_general ν a b k A B c q κ u₀ u₁ ha hab hk rfl rfl rfl rfl rfl
