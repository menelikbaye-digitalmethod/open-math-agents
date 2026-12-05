import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R2_H1_R4_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

/- Published progression mathematics by OpenAI. Registry port and source extraction
by Thomas Fredrickson with Codex. Registry reduction R3 by @mucoucah. -/
-- Note (shortening): the new proof is a direct Fourier argument on ZMod N × ZMod N and no longer uses the ported
-- OpenAI development; all of its declarations were removed: OAI.Erdos3.CircleFourier.Circle,
-- OAI.Erdos3.CircleFourier.circleHaar, OAI.Erdos3.CircleFourier.integerDistance,
-- OAI.Erdos3.CircleFourier.integerDistance_nonneg, OAI.Erdos3.CircleFourier.integerDistance_le_half,
-- OAI.Erdos3.CircleFourier.integerDistance_coe, OAI.Erdos3.CircleFourier.character,
-- OAI.Erdos3.CircleFourier.character_zero, OAI.Erdos3.CircleFourier.character_add,
-- OAI.Erdos3.CircleFourier.character_neg, OAI.Erdos3.CircleFourier.character_nsmul,
-- OAI.Erdos3.CircleFourier.character_zsmul, OAI.Erdos3.CircleFourier.norm_character,
-- OAI.Erdos3.CircleFourier.geometricCharacterSum, OAI.Erdos3.CircleFourier.geometricCharacterSum_mul,
-- OAI.Erdos3.CircleFourier.norm_character_sub_one_le_two,
-- OAI.Erdos3.CircleFourier.four_mul_integerDistance_le_norm_character_sub_one,
-- OAI.Erdos3.CircleFourier.two_mul_integerDistance_mul_norm_geometricCharacterSum_le_one,
-- OAI.Erdos3.CircleFourier.geometricCharacterSum_eq_sum_fin, OAI.Erdos3.complex_ofReal_expect,
-- OAI.Erdos3.real_mean_le_of_complex_mean_close, OAI.Erdos3.CircleFourier.fejerPairFrequency,
-- OAI.Erdos3.CircleFourier.fejerFrequencies, OAI.Erdos3.CircleFourier.fejerCoefficient,
-- OAI.Erdos3.CircleFourier.fejerPolynomial, OAI.Erdos3.CircleFourier.fejer_grouped,
-- OAI.Erdos3.CircleFourier.fejer_pair_sum_eq, OAI.Erdos3.CircleFourier.fejer_neg_sum_eq_conj,
-- OAI.Erdos3.CircleFourier.fejer_fin_sum_eq_geo, OAI.Erdos3.CircleFourier.fejer_pair_sum_eq_norm_sq,
-- OAI.Erdos3.CircleFourier.complex_fejerPolynomial_eq, OAI.Erdos3.CircleFourier.fejerPolynomial_eq,
-- OAI.Erdos3.CircleFourier.fejerPolynomial_nonneg, OAI.Erdos3.CircleFourier.fejerPolynomial_le_of_distance,
-- OAI.Erdos3.CircleFourier.integral_character, OAI.Erdos3.CircleFourier.integral_fejerPolynomial,
-- OAI.Erdos3.CircleFourier.fejer_fiber_card_le, OAI.Erdos3.CircleFourier.fejerCoefficient_nonneg,
-- OAI.Erdos3.CircleFourier.fejerCoefficient_le_one, OAI.Erdos3.CircleFourier.continuous_fejerPolynomial,
-- OAI.Erdos3.CircleFourier.abs_lt_of_mem_fejerFrequencies, OAI.Erdos3.CircleFourier.card_fejerFrequencies_le,
-- OAI.Erdos3.CircleFourier.circle_integrable_of_continuous, OAI.Erdos3.CircleFourier.fejerFirstMoment,
-- OAI.Erdos3.CircleFourier.fejerFirstMoment_le, OAI.Erdos3.CircleFourier.fejerAverage,
-- OAI.Erdos3.CircleFourier.fejerAverage_sub_const, OAI.Erdos3.CircleFourier.norm_fejerAverage_sub_le,
-- OAI.Erdos3.CircleFourier.norm_fejerAverage_sub_le_explicit, OAI.Erdos3.CircleFourier.circleFourierComponent,
-- OAI.Erdos3.CircleFourier.circleFourierComponent_vadd, OAI.Erdos3.CircleFourier.norm_circleFourierComponent_le,
-- OAI.Erdos3.CircleFourier.integrable_circleFourierComponent,
-- OAI.Erdos3.CircleFourier.lipschitz_circleFourierComponent, OAI.Erdos3.CircleFourier.ofReal_fejerPolynomial_eq,
-- OAI.Erdos3.CircleFourier.fejerAverage_eq_sum, OAI.Erdos3.CircleFourier.circleFejerSum,
-- OAI.Erdos3.CircleFourier.circleFejerSum_eq_average, OAI.Erdos3.CircleFourier.circleFejerSum_approximation,
-- OAI.Erdos3.CircleFourier.fejer_error_le_of_cutoff, OAI.Erdos3.CircleFourier.exists_fejer_cutoff,
-- OAI.Erdos3.CircleFourier.fejer_cutoff_bound, OAI.Erdos3.CircleFourier.fejerComponent,
-- OAI.Erdos3.CircleFourier.fejerComponent_vadd, OAI.Erdos3.CircleFourier.norm_fejerComponent_le,
-- OAI.Erdos3.CircleFourier.lipschitz_fejerComponent, OAI.Erdos3.CircleFourier.norm_fejerAverage_le,
-- OAI.Erdos3.CircleFourier.fejerAverage_sub, OAI.Erdos3.CircleFourier.norm_fejerAverage_sub_average_le,
-- OAI.Erdos3.CircleFourier.lipschitz_circleFejerSum, OAI.Erdos3.CircleFourier.IsometricCircleAction,
-- OAI.Erdos3.CircleFourier.IsometricCircleAction.toAddAction,
-- OAI.Erdos3.CircleFourier.IsometricCircleAction.toContinuousVAdd,
-- OAI.Erdos3.CircleFourier.IsometricCircleAction.component,
-- OAI.Erdos3.CircleFourier.IsometricCircleAction.smooth,
-- OAI.Erdos3.CircleFourier.IsometricCircleAction.smooth_eq_sum,
-- OAI.Erdos3.CircleFourier.IsometricCircleAction.component_character,
-- OAI.Erdos3.CircleFourier.IsometricCircleAction.component_lipschitz,
-- OAI.Erdos3.CircleFourier.IsometricCircleAction.component_norm_le,
-- OAI.Erdos3.CircleFourier.IsometricCircleAction.smooth_lipschitz,
-- OAI.Erdos3.CircleFourier.IsometricCircleAction.smooth_error,
-- OAI.Erdos3.CircleFourier.IsometricCircleAction.Commutes,
-- OAI.Erdos3.CircleFourier.IsometricCircleAction.component_equivariant,
-- OAI.Erdos3.CircleFourier.IsometricCircleAction.component_preserves_character,
-- OAI.Erdos3.CircleFourier.IsometricCircleAction.component_sum, OAI.Erdos3.CircleFourier.torusCoordinateAction,
-- OAI.Erdos3.CircleFourier.torusCoordinateAction_commutes,
-- OAI.Erdos3.CircleFourier.torus_character_of_coordinate_characters,
-- OAI.Erdos3.abs_sub_le_of_circle_dist_from_interior_center, OAI.Erdos3.residue_fraction_mem_unit_interval,
-- OAI.Erdos3.residue_fraction_close_to_interior_center, OAI.Erdos3.crtConfigurationEquiv,
-- OAI.Erdos3.crtConfigurationTorus, OAI.Erdos3.crt_configuration_expect, OAI.Erdos3.crtConfigurationCharacter,
-- OAI.Erdos3.weighted_comparison_of_uniform_approx, OAI.Erdos3.positive_weight_counting_contradiction,
-- OAI.Erdos3.CircleFourier.iteratedCircleSmooth, OAI.Erdos3.CircleFourier.iteratedCircleSmooth_lipschitz,
-- OAI.Erdos3.CircleFourier.iteratedCircleSmooth_error, OAI.Erdos3.CircleFourier.iteratedCircleComponent,
-- OAI.Erdos3.CircleFourier.iteratedCircleComponent_lipschitz,
-- OAI.Erdos3.CircleFourier.iteratedCircleComponent_norm_le,
-- OAI.Erdos3.CircleFourier.iteratedCircleComponent_character, OAI.Erdos3.CircleFourier.FejerChoice,
-- OAI.Erdos3.CircleFourier.sum_fin_tuple_cons, OAI.Erdos3.CircleFourier.iteratedCircleSmooth_eq_sum,
-- OAI.Erdos3.CircleFourier.card_fejerChoices, OAI.Erdos3.CircleFourier.iteratedCircleComponent_equivariant,
-- OAI.Erdos3.CircleFourier.exists_controlled_finite_circle_decomposition,
-- OAI.Erdos3.CircleFourier.exists_controlled_commuting_circle_decomposition, OAI.Erdos3.fractionalPartBin,
-- OAI.Erdos3.fractionalPartBin_center_error, OAI.Erdos3.circle_grid_cover, OAI.Erdos3.ambientTorusTent,
-- OAI.Erdos3.ambientTorusTent_range, OAI.Erdos3.ambientTorusTent_ge_half, OAI.Erdos3.ambientTorusTent_support,
-- OAI.Erdos3.ambientTorusTent_lipschitz, OAI.Erdos3.residue_quotient_double_bound,
-- OAI.Erdos3.exists_residue_circle_neighborhood_embedding, OAI.Erdos3.centeredTorusTent,
-- OAI.Erdos3.centeredTorusTent_range, OAI.Erdos3.centeredTorusTent_lipschitz,
-- OAI.Erdos3.centeredTorusTent_coordinate_support, OAI.Erdos3.centeredTorusTent_residue_mean,
-- OAI.Erdos3.progression_window_radius_bounds, OAI.Erdos3.residue_base_window_bound,
-- OAI.Erdos3.residue_step_window_bounds, OAI.Erdos3.residue_progression_val_of_windows,
-- OAI.Erdos3.progressionTorusCenter, OAI.Erdos3.progressionTorusCutoff, OAI.Erdos3.progressionTorusCutoff_range,
-- OAI.Erdos3.progressionTorusCutoff_lipschitz, OAI.Erdos3.progressionTorusCutoff_residue_support,
-- OAI.Erdos3.progressionTorusCutoff_residue_mean, OAI.Erdos3.crtProgressionWeight,
-- OAI.Erdos3.crtProgressionWeight_mean, OAI.Erdos3.crtProgressionWeight_support,
-- OAI.Erdos3.exists_ambient_torus_fourier_approximation, OAI.Erdos3.exists_crtProgressionWeight_fourier,
-- OAI.Erdos3.norm_expect_finite_weighted_sum_le, OAI.Erdos3.configurationFourierWeight.

section
/- Backport of Mathlib at d13f23b723b8, Algebra/Order/BigOperators/Group/Finset.lean
and GroupWithZero/Finset.lean. Released under the Apache License 2.0.
The registry uses the earlier prime-suffixed names for the ordered-monoid lemmas. -/
-- Note (shortening): the backported declaration Finset.sum_le_sum_of_injOn was removed (unused).
end

section
/-! A single Fourier character witnesses a prime-interval counting discrepancy.
This is the test-separation portion of OpenAI's absolute CRT counting contradiction.
Thomas Fredrickson with Codex adapted it to the registry. -/
-- Note (shortening): Erdos142Fourier.Gap was removed; Erdos142Fourier.detect was rewritten with a new proof
-- (a Fourier-expansion bound over a box of non-wrapping progressions); Erdos142Fourier.key was added.
-- The header above describes the removed proof: detect no longer uses OpenAI's CRT counting contradiction;
-- it is a direct Parseval/sumset argument on ZMod N × ZMod N.
namespace Erdos142Fourier
open Finset
open scoped BigOperators

theorem key {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] (h : G → ℂ) {ε : ℝ}
    (hε : ∀ ψ : AddChar G ℂ, ‖𝔼 c, ψ c * h c‖ ≤ ε) (A : Finset G) :
    ‖(Fintype.card G : ℂ) * ∑ a ∈ A, ∑ b ∈ A, h (a + b)‖ ≤ Fintype.card G * ε * (#A * Fintype.card G) := by
  have e1 : (Fintype.card G : ℂ) * ∑ a ∈ A, ∑ b ∈ A, h (a + b) =
      ∑ ψ : AddChar G ℂ, (∑ c, ψ c * h c) * (∑ a ∈ A, ψ (-a)) ^ 2 := by
    have r (ψ : AddChar G ℂ) (c a b : G) : ψ c * h c * (ψ (-a) * ψ (-b)) = ψ (c + -a + -b) * h c := by
      rw [AddChar.map_add_eq_mul, AddChar.map_add_eq_mul]; ring
    simp_rw [sq, sum_mul, mul_sum]
    simp only [sum_comm (s := (univ : Finset (AddChar G ℂ))), r, ← sum_mul, AddChar.sum_apply_eq_ite]
    simp_rw [sum_mul]
    rw [eq_comm, sum_comm]
    refine sum_congr rfl fun a _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun b _ => ?_
    simp [← sub_eq_add_neg, sub_sub, sub_eq_zero]
  have e2 : ∑ ψ : AddChar G ℂ, ‖∑ a ∈ A, ψ (-a)‖ ^ 2 = #A * Fintype.card G := by
    apply Complex.ofReal_injective
    push_cast
    simp_rw [← Complex.mul_conj', map_sum, ← AddChar.map_neg_eq_conj, sum_mul, mul_sum, ← AddChar.map_add_eq_mul]
    rw [sum_comm]
    simp only [sum_comm (s := (univ : Finset (AddChar G ℂ))), AddChar.sum_apply_eq_ite]
    simp [neg_add_eq_zero]
  rw [e1, ← e2, mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun ψ _ => ?_)
  rw [norm_mul, norm_pow, ← card_mul_expect, norm_mul, card_univ, Complex.norm_natCast]
  gcongr
  exact hε ψ

theorem detect : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R2_H1_R4_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro k hk
  refine ⟨1 / (512 * k ^ 2), by positivity, fun N hp μ hN _ hfree => ?_⟩
  let : NeZero N := ⟨hp.ne_zero⟩
  by_contra hc
  push Not at hc
  obtain ⟨L, hLN, hNL⟩ : ∃ L, 16 * k * L ≤ N ∧ N < 16 * k * (L + 1) :=
    ⟨_, Nat.mul_div_le N (16 * k), Nat.lt_mul_div_succ N (by omega)⟩
  have hL4 : 4 ≤ L := by
    by_contra h
    nlinarith [Nat.mul_le_mul_left (16 * k) (show L + 1 ≤ 4 by omega)]
  have h20 : N ≤ 20 * k * L := by nlinarith
  have hLlt : L < N := by nlinarith
  have hv (m : ℕ) (hm : m < N) : (m : ZMod N).val = m := ZMod.val_cast_of_lt hm
  let A : Finset (ZMod N × ZMod N) :=
    (range L ×ˢ range L).image fun p => ((p.1 : ZMod N), ((p.2 + 1 : ℕ) : ZMod N))
  have hA : #A = L * L := by
    rw [card_image_of_injOn, card_product, card_range]
    rintro ⟨a, b⟩ ha ⟨c, d⟩ hc' he
    simp only [coe_product, coe_range, Set.mem_prod, Set.mem_Iio, Prod.mk.injEq] at ha hc' he ⊢
    have h1 := congrArg ZMod.val he.1
    have h2 := congrArg ZMod.val he.2
    rw [hv _ (by omega), hv _ (by omega)] at h1 h2
    omega
  have hzero : ∀ a ∈ A, ∀ b ∈ A,
      (∏ j : Fin k, ((μ ((a + b).1 + (j.val : ZMod N) * (a + b).2).val : ℝ) : ℂ)) - 1 = -1 := by
    simp only [A, mem_image, mem_product, mem_range]
    rintro _ ⟨⟨u1, v1⟩, ⟨hu1, hv1⟩, rfl⟩ _ ⟨⟨u2, v2⟩, ⟨hu2, hv2⟩, rfl⟩
    rw [sub_eq_neg_self, prod_eq_zero_iff]
    by_contra hne
    push Not at hne
    refine hfree ⟨u1 + u2, v1 + v2 + 2, by omega, fun j hj => ?_⟩
    have e : ((u1 : ZMod N) + u2 + j * (v1 + 1 + (v2 + 1))) =
        ((u1 + u2 + j * (v1 + v2 + 2) : ℕ) : ZMod N) := by push_cast; ring
    have hlt : u1 + u2 + j * (v1 + v2 + 2) < N := by
      nlinarith [Nat.mul_le_mul_left j (show v1 + v2 + 2 ≤ 2 * L by omega), Nat.mul_le_mul_right L hj]
    refine ⟨hlt, ?_⟩
    rw [← hv _ hlt, ← e]
    simpa using hne ⟨j, hj⟩ (mem_univ _)
  have := key _ hc A
  rw [sum_congr rfl fun a ha => sum_congr rfl (hzero a ha)] at this
  simp only [sum_const, hA, ZMod.card, Fintype.card_prod, nsmul_eq_mul, norm_mul, norm_neg] at this
  push_cast at this
  simp only [norm_mul, Complex.norm_natCast, norm_one, mul_one] at this
  have hL0 : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hN : (N : ℝ) ≤ 20 * k * L := by exact_mod_cast h20
  have h1 : (L : ℝ) * L ≤ N * N * (1 / (512 * k ^ 2)) :=
    le_of_mul_le_mul_left (a := (N : ℝ) * N * (L * L)) (by linarith)
      (by have : (0 : ℝ) < N := hL0.trans (by exact_mod_cast hLlt)
          exact mul_pos (mul_pos this this) (mul_pos hL0 hL0))
  rw [mul_one_div, le_div_iff₀ (by positivity)] at h1
  nlinarith [mul_pos (mul_pos hk0 hL0) (mul_pos hk0 hL0), mul_self_le_mul_self (by positivity) hN]
end Erdos142Fourier
end

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R2_H1_R4_H1_R1_H1_R1_H1_R1_H1_R1.H1 := Erdos142Fourier.detect
