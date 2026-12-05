import OMAStatements.S_mo_209832
import Mathlib

namespace OMA.P209832

open Filter Topology Finset

/-- Dirichlet test with complex weights of bounded variation. -/
lemma dirichlet_test {a b : ℕ → ℂ} {B : ℝ} (ha : ∀ n, ‖∑ i ∈ range n, a i‖ ≤ B)
    (hb0 : Tendsto b atTop (𝓝 0)) (hbv : Summable fun n => ‖b (n + 1) - b n‖) :
    CauchySeq fun n => ∑ i ∈ range n, b i • a i := by
  rw [← cauchySeq_shift 1]
  simp_rw [Finset.sum_range_by_parts _ _ (Nat.succ _), sub_eq_add_neg, Nat.succ_sub_succ_eq_sub,
    tsub_zero]
  refine (NormedField.tendsto_zero_smul_of_tendsto_zero_of_bounded hb0
    ⟨B, eventually_map.mpr <| Eventually.of_forall fun n => ha <| n + 1⟩).cauchySeq.add ?_
  refine CauchySeq.neg ?_
  refine cauchySeq_range_of_norm_bounded (g := fun n => B * ‖b (n + 1) - b n‖) ?_ ?_
  · exact (hbv.mul_left B).tendsto_sum_tsum_nat.cauchySeq
  · intro n
    rw [norm_smul, mul_comm]
    exact mul_le_mul_of_nonneg_right (ha _) (norm_nonneg _)

lemma sum_range_char {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) :
    ∑ i ∈ range N, χ (i : ZMod N) = 0 := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, (Nat.succ_pred_eq_of_pos (NeZero.pos N)).symm⟩
  rw [← Fin.sum_univ_eq_sum_range (fun i => χ (i : ZMod (n + 1))) (n + 1)]
  rw [← MulChar.sum_eq_zero_of_ne_one hχ]
  exact Fintype.sum_equiv (Equiv.refl _) _ _ fun i => by
    simp only [Equiv.refl_apply]
    exact congrArg χ (ZMod.natCast_zmod_val (n := n + 1) i)

lemma char_sum_bdd {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) (m : ℕ) :
    ‖∑ i ∈ range m, χ (i : ZMod N)‖ ≤ N := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases lt_or_ge m N with h | h
    · calc ‖∑ i ∈ range m, χ (i : ZMod N)‖ ≤ ∑ i ∈ range m, ‖χ (i : ZMod N)‖ := norm_sum_le _ _
        _ ≤ ∑ i ∈ range m, (1 : ℝ) := sum_le_sum fun i _ => DirichletCharacter.norm_le_one χ _
        _ = m := by simp
        _ ≤ N := by exact_mod_cast h.le
    · obtain ⟨r, rfl⟩ : ∃ r, m = N + r := ⟨m - N, by omega⟩
      rw [Finset.sum_range_add, sum_range_char χ hχ, zero_add]
      have hr : r < N + r := by have := NeZero.pos N; omega
      have := ih r hr
      simpa [Nat.cast_add, ZMod.natCast_self] using this

lemma cpow_bv {s : ℂ} (hs : 0 < s.re) {m : ℕ} (hm : 1 ≤ m) :
    ‖((m + 1 : ℕ) : ℂ) ^ (-s) - (m : ℂ) ^ (-s)‖ ≤ ‖s‖ * (m : ℝ) ^ (-s.re - 1) := by
  have hs0 : -s ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have key := norm_image_sub_le_of_norm_deriv_le_segment'
    (f := fun y : ℝ => (y : ℂ) ^ (-s)) (f' := fun y : ℝ => -s * (y : ℂ) ^ (-s - 1))
    (a := (m : ℝ)) (b := (m : ℝ) + 1) (C := ‖s‖ * (m : ℝ) ^ (-s.re - 1))
    (fun y hy => (hasDerivAt_ofReal_cpow_const (by linarith [hy.1]) hs0).hasDerivWithinAt)
    (fun y hy => by
      have hy0 : 0 < y := by linarith [hy.1]
      rw [norm_mul, norm_neg, Complex.norm_cpow_eq_rpow_re_of_pos hy0]
      gcongr
      exact Real.rpow_le_rpow_of_nonpos hm0 hy.1 (by simp; linarith))
    ((m : ℝ) + 1) ⟨by linarith, le_rfl⟩
  simpa using key

lemma main_aux (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1)
    (s : ℂ) (hs : 1 / 2 < s.re) :
    ∃ L : ℂ, L ≠ 0 ∧
      Tendsto (fun M : ℕ => ∏ n ∈ Finset.Icc 2 M, (1 - χ (n : ZMod N) * (n : ℂ) ^ (-s))⁻¹)
        atTop (𝓝 L) := by
  set σ := s.re with hσ
  set a : ℕ → ℂ := fun j => χ ((j + 2 : ℕ) : ZMod N) with ha
  set b : ℕ → ℂ := fun j => ((j + 2 : ℕ) : ℂ) ^ (-s) with hb
  set z : ℕ → ℂ := fun j => b j • a j with hz
  have hbnorm : ∀ j, ‖b j‖ = ((j + 2 : ℕ) : ℝ) ^ (-σ) := fun j => by
    simp only [hb]; rw [Complex.norm_natCast_cpow_of_pos (by omega)]; simp [hσ]
  set q : ℝ := (2 : ℝ) ^ (-σ) with hq
  have hq1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hznorm : ∀ j, ‖z j‖ ≤ ((j + 2 : ℕ) : ℝ) ^ (-σ) := fun j => by
    simp only [hz, norm_smul]
    rw [hbnorm]
    have := DirichletCharacter.norm_le_one χ ((j + 2 : ℕ) : ZMod N)
    have h0 : 0 ≤ ((j + 2 : ℕ) : ℝ) ^ (-σ) := by positivity
    nlinarith [norm_nonneg (a j)]
  have hzq : ∀ j, ‖z j‖ ≤ q := fun j => (hznorm j).trans
    (Real.rpow_le_rpow_of_nonpos (by norm_num) (by push_cast; linarith) (by linarith))
  have hz1 : ∀ j, ‖z j‖ < 1 := fun j => (hzq j).trans_lt hq1
  -- linear part
  have hA : ∀ n, ‖∑ i ∈ range n, a i‖ ≤ N + 2 := by
    intro n
    have h := char_sum_bdd χ hχ (n + 2)
    rw [Finset.sum_range_succ', Finset.sum_range_succ'] at h
    have e : ∑ i ∈ range n, a i = (∑ i ∈ range n, χ ((i + 1 + 1 : ℕ) : ZMod N) +
        χ ((0 + 1 : ℕ) : ZMod N) + χ ((0 : ℕ) : ZMod N)) - χ ((0 + 1 : ℕ) : ZMod N) -
        χ ((0 : ℕ) : ZMod N) := by
      simp only [ha]; ring
    rw [e]
    have h1 := DirichletCharacter.norm_le_one χ ((0 + 1 : ℕ) : ZMod N)
    have h0 := DirichletCharacter.norm_le_one χ ((0 : ℕ) : ZMod N)
    calc _ ≤ ‖∑ i ∈ range n, χ ((i + 1 + 1 : ℕ) : ZMod N) +
        χ ((0 + 1 : ℕ) : ZMod N) + χ ((0 : ℕ) : ZMod N)‖ + ‖χ ((0 + 1 : ℕ) : ZMod N)‖ +
        ‖χ ((0 : ℕ) : ZMod N)‖ := by
          refine (norm_sub_le _ _).trans ?_
          gcongr
          exact norm_sub_le _ _
      _ ≤ N + 1 + 1 := by gcongr
      _ = N + 2 := by ring
  have hb0 : Tendsto b atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simp_rw [hbnorm]
    have : Tendsto (fun j : ℕ => ((j + 2 : ℕ) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2)
    exact (tendsto_rpow_neg_atTop (by linarith)).comp this
  have hbv : Summable fun j => ‖b (j + 1) - b j‖ := by
    have hsum : Summable fun j : ℕ => ‖s‖ * ((j + 2 : ℕ) : ℝ) ^ (-σ - 1) := by
      refine Summable.mul_left _ ?_
      exact (summable_nat_add_iff 2).mpr (Real.summable_nat_rpow.mpr (by linarith))
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun j => ?_) hsum
    have := cpow_bv (s := s) (by linarith) (m := j + 2) (by omega)
    have e : j + 1 + 2 = (j + 2) + 1 := by omega
    simp only [hb, e]
    exact this
  obtain ⟨A1, hA1⟩ := cauchySeq_tendsto_of_complete (dirichlet_test hA hb0 hbv)
  -- quadratic part
  set g : ℕ → ℂ := fun j => Complex.log (1 - z j)⁻¹ - z j with hg
  have hgs : Summable g := by
    have hsum : Summable fun j : ℕ => (1 - q)⁻¹ * ((j + 2 : ℕ) : ℝ) ^ (-2 * σ) := by
      refine Summable.mul_left _ ?_
      exact (summable_nat_add_iff 2).mpr (Real.summable_nat_rpow.mpr (by linarith))
    refine Summable.of_norm_bounded hsum (fun j => ?_)
    have h1 := Complex.norm_log_one_sub_inv_sub_self_le (hz1 j)
    have hpos : 0 < 1 - q := by linarith
    have h2 : (1 - ‖z j‖)⁻¹ ≤ (1 - q)⁻¹ := inv_anti₀ hpos (by linarith [hzq j])
    have h3 : ‖z j‖ ^ 2 ≤ ((j + 2 : ℕ) : ℝ) ^ (-2 * σ) := by
      have : ((j + 2 : ℕ) : ℝ) ^ (-2 * σ) = (((j + 2 : ℕ) : ℝ) ^ (-σ)) ^ 2 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
        congr 1; push_cast; ring
      rw [this]
      exact pow_le_pow_left₀ (norm_nonneg _) (hznorm j) 2
    calc ‖g j‖ ≤ ‖z j‖ ^ 2 * (1 - ‖z j‖)⁻¹ / 2 := h1
      _ ≤ ‖z j‖ ^ 2 * (1 - ‖z j‖)⁻¹ := by
          have : 0 ≤ ‖z j‖ ^ 2 * (1 - ‖z j‖)⁻¹ := by
            have := hz1 j
            have : 0 < 1 - ‖z j‖ := by linarith
            positivity
          linarith
      _ ≤ ((j + 2 : ℕ) : ℝ) ^ (-2 * σ) * (1 - q)⁻¹ := by
          gcongr
          · have := hz1 j
            have : 0 < 1 - ‖z j‖ := by linarith
            positivity
      _ = (1 - q)⁻¹ * ((j + 2 : ℕ) : ℝ) ^ (-2 * σ) := by ring
  have hA2 := hgs.hasSum.tendsto_sum_nat
  -- assemble
  have hlog : Tendsto (fun n => ∑ i ∈ range n, Complex.log (1 - z i)⁻¹) atTop
      (𝓝 (A1 + ∑' j, g j)) := by
    have := hA1.add hA2
    refine this.congr fun n => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [hg, hz]; ring
  have hexp := (Complex.continuous_exp.tendsto _).comp hlog
  refine ⟨Complex.exp (A1 + ∑' j, g j), Complex.exp_ne_zero _, ?_⟩
  have hprod : ∀ n, Complex.exp (∑ i ∈ range n, Complex.log (1 - z i)⁻¹) =
      ∏ i ∈ range n, (1 - z i)⁻¹ := fun n => by
    rw [Complex.exp_sum]
    refine Finset.prod_congr rfl fun i _ => ?_
    have h1 : (1 - z i) ≠ 0 := by
      intro h
      have : z i = 1 := by linear_combination -h
      have := hz1 i
      simp_all
    exact Complex.exp_log (inv_ne_zero h1)
  have hT : Tendsto (fun n => ∏ i ∈ range n, (1 - z i)⁻¹) atTop
      (𝓝 (Complex.exp (A1 + ∑' j, g j))) := hexp.congr hprod
  refine (hT.comp (tendsto_sub_atTop_nat 1)).congr fun M => ?_
  simp only [Function.comp_apply]
  rw [← Finset.Ico_add_one_right_eq_Icc, Finset.prod_Ico_eq_prod_range]
  have e : M + 1 - 2 = M - 1 := by omega
  rw [e]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [hz, ha, hb, smul_eq_mul]
  rw [add_comm 2 i, mul_comm]

end OMA.P209832

theorem OMA.solution : type_of% @OMA.S_mo_209832.main :=
  fun k _ χ hχ s hs => OMA.P209832.main_aux k χ hχ s hs
