import OMAReductions.R_wpc_local_smoothing_conjecture_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
/- Coarse Bernstein bound. Adapted from openai/math@3344da59991ed94f9ba711217b29c1d760badfa6
   (Apache-2.0), WavePackets/Bernstein.lean `periodic_coarse_bernstein`,
   `exists_uniform_frequency_count` and AngularGrid.lean `angularGrid_card_bound`. -/
open MeasureTheory OMA.S_wpc_local_smoothing_conjecture
open scoped ENNReal
noncomputable section
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
namespace OMA.WpcCoarseBernstein

theorem coeff_le {n : ℕ} (g : UnitAddTorus (Fin n) → ℂ) (k : Fin n → ℤ) :
    ‖UnitAddTorus.mFourierCoeff g k‖ ≤ ∫ x, ‖g x‖ := by
  unfold UnitAddTorus.mFourierCoeff
  refine (norm_integral_le_integral_norm _).trans (le_of_eq (integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)))
  simp [UnitAddTorus.mFourier, norm_prod, fourier_apply, Circle.norm_coe]

end OMA.WpcCoarseBernstein

open OMA.WpcCoarseBernstein in
theorem OMA.solution : OMA.R_wpc_local_smoothing_conjecture_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro n φ hφ hc freq W
  obtain ⟨B, hB, hbound⟩ := hc.isBounded.exists_pos_norm_le
  obtain ⟨E, hφE⟩ := hφ.norm.bddAbove_range_of_hasCompactSupport hc.norm
  let D : ℝ := max 1 E
  have hD : 0 < D := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hφD (ξ : Space n) : ‖φ ξ‖ ≤ D := (hφE ⟨ξ, rfl⟩).trans (le_max_right _ _)
  let c : ℝ := 2 * Real.pi / 100
  have hc0 : 0 < c := by dsimp [c]; positivity
  let R : ℝ := B / c
  have hR : 0 < R := div_pos hB hc0
  refine ⟨(2 * R + 3) ^ n * D, by positivity, ?_⟩
  intro h hh hh1 g t x
  let M : ℕ := ⌈R / h⌉₊
  let s : Finset (Fin n → ℤ) := Fintype.piFinset (fun _ => Finset.Icc (-(M : ℤ)) (M : ℤ))
  have hoff : ∀ k ∉ s, φ (h • freq k) = 0 := by
    intro k hk
    by_contra hn
    have hb := hbound _ (subset_tsupport φ hn)
    have hnorm : h * c * ‖(WithLp.toLp 2 (fun i => (k i : ℝ)) : Space n)‖ ≤ B := by
      simpa only [freq, norm_smul, Real.norm_eq_abs, abs_of_pos hh, abs_of_pos hc0, ← mul_assoc, c] using hb
    have hnorm' : ‖(WithLp.toLp 2 (fun i => (k i : ℝ)) : Space n)‖ ≤ R / h := by
      apply (le_div_iff₀ hh).mpr
      dsimp [R]
      apply (le_div_iff₀ hc0).mpr
      nlinarith
    apply hk
    simp only [s, Fintype.mem_piFinset, Finset.mem_Icc]
    intro i
    have hi : |((k i : ℤ) : ℝ)| ≤ (M : ℝ) := by
      have hi0 : |((k i : ℤ) : ℝ)| ≤ ‖(WithLp.toLp 2 (fun i => (k i : ℝ)) : Space n)‖ := by
        simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (WithLp.toLp 2 (fun i => (k i : ℝ)) : Space n) i
      exact hi0.trans (hnorm'.trans (Nat.le_ceil _))
    constructor
    · exact_mod_cast (abs_le.mp hi).1
    · exact_mod_cast (abs_le.mp hi).2
  have hcard : (s.card : ℝ) ≤ (2 * R + 3) ^ n * (h⁻¹) ^ n := by
    have hM := (Nat.ceil_lt_add_one (div_nonneg hR.le hh.le)).le
    change (M : ℝ) ≤ R / h + 1 at hM
    have hb : (2 * M + 1 : ℝ) ≤ (2 * R + 3) / h := by
      apply (le_div_iff₀ hh).mpr
      have hm := mul_le_mul_of_nonneg_right hM hh.le
      rw [add_mul, div_mul_cancel₀ _ hh.ne'] at hm
      nlinarith
    have hs : s.card = (2 * M + 1) ^ n := by
      simp only [s, Fintype.card_piFinset, Int.card_Icc, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      congr 1; omega
    rw [hs]; push_cast
    rw [← mul_pow, ← div_eq_mul_inv]
    exact pow_le_pow_left₀ (by positivity) hb n
  have hsum : W h t g x = ∑ k ∈ s, Complex.exp (-Complex.I * ((t * ‖freq k‖ : ℝ) : ℂ)) * φ (h • freq k) *
      UnitAddTorus.mFourierCoeff g k * UnitAddTorus.mFourier k x := by
    apply tsum_eq_sum
    intro k hk
    simp [hoff k hk]
  have hfi : 0 ≤ ∫ y, ‖g y‖ := integral_nonneg (fun _ => norm_nonneg _)
  rw [hsum]
  calc _ ≤ ∑ k ∈ s, ‖Complex.exp (-Complex.I * ((t * ‖freq k‖ : ℝ) : ℂ)) * φ (h • freq k) *
          UnitAddTorus.mFourierCoeff g k * UnitAddTorus.mFourier k x‖ := norm_sum_le _ _
    _ ≤ ∑ _k ∈ s, D * ∫ y, ‖g y‖ := by
      apply Finset.sum_le_sum
      intro k _
      have h1 : ‖Complex.exp (-Complex.I * ((t * ‖freq k‖ : ℝ) : ℂ))‖ = 1 := by
        rw [Complex.norm_exp]; simp
      have h2 : ‖UnitAddTorus.mFourier k x‖ = 1 := by
        simp [UnitAddTorus.mFourier, norm_prod, fourier_apply, Circle.norm_coe]
      rw [norm_mul, norm_mul, norm_mul, h1, h2, one_mul, mul_one]
      exact mul_le_mul (hφD _) (coeff_le g k) (norm_nonneg _) hD.le
    _ = (s.card : ℝ) * (D * ∫ y, ‖g y‖) := by simp
    _ ≤ ((2 * R + 3) ^ n * (h⁻¹) ^ n) * (D * ∫ y, ‖g y‖) :=
      mul_le_mul_of_nonneg_right hcard (mul_nonneg hD.le hfi)
    _ = (2 * R + 3) ^ n * D * (h⁻¹) ^ n * ∫ y, ‖g y‖ := by ring
