import OMAStatements.S_mo_377237
import Mathlib

namespace OMA.S_mo_377237

open Filter Polynomial
open scoped Topology

private noncomputable def cubicPoly (a b c : ℤ) : Polynomial ℤ :=
  X ^ 3 - C a * X ^ 2 + C b * X - C c

private lemma cubicPoly_tail_deg (a b c : ℤ) :
    (-C a * X ^ 2 + C b * X - C c : Polynomial ℤ).degree < (X ^ 3 : Polynomial ℤ).degree := by
  rw [degree_X_pow]
  refine lt_of_le_of_lt (degree_sub_le _ _) (max_lt ?_ (lt_of_le_of_lt degree_C_le (by decide)))
  refine lt_of_le_of_lt (degree_add_le _ _) (max_lt ?_ ?_)
  · have h1 : (-C a * X ^ 2 : Polynomial ℤ) = C (-a) * X ^ 2 := by simp
    rw [h1]
    calc (C (-a) * X ^ 2 : Polynomial ℤ).degree
        ≤ (C (-a)).degree + (X ^ 2).degree := degree_mul_le _ _
      _ ≤ (0 : WithBot ℕ) + (2 : WithBot ℕ) := add_le_add degree_C_le (by rw [degree_X_pow]; rfl)
      _ < (3 : WithBot ℕ) := by decide
  · calc (C b * X : Polynomial ℤ).degree
        ≤ (C b).degree + X.degree := degree_mul_le _ _
      _ ≤ (0 : WithBot ℕ) + (1 : WithBot ℕ) := add_le_add degree_C_le (by rw [degree_X])
      _ < (3 : WithBot ℕ) := by decide

private lemma cubicPoly_monic (a b c : ℤ) : (cubicPoly a b c).Monic := by
  have heq : cubicPoly a b c = X ^ 3 + (-C a * X ^ 2 + C b * X - C c) := by
    unfold cubicPoly; ring
  rw [heq]
  exact (monic_X_pow 3).add_of_left (cubicPoly_tail_deg a b c)

private lemma cubicPoly_natDegree (a b c : ℤ) : (cubicPoly a b c).natDegree = 3 := by
  have heq : cubicPoly a b c = X ^ 3 + (-C a * X ^ 2 + C b * X - C c) := by
    unfold cubicPoly; ring
  rw [heq, natDegree_add_eq_left_of_degree_lt (cubicPoly_tail_deg a b c), natDegree_X_pow]

private lemma aeval_cubicPoly_real (a b c : ℤ) (x : ℝ) :
    aeval x (cubicPoly a b c) = x ^ 3 - (a : ℝ) * x ^ 2 + (b : ℝ) * x - (c : ℝ) := by
  simp [cubicPoly]

private lemma aeval_cubicPoly_complex (a b c : ℤ) (z : ℂ) :
    aeval z (cubicPoly a b c) = z ^ 3 - (a : ℂ) * z ^ 2 + (b : ℂ) * z - (c : ℂ) := by
  simp [cubicPoly]

private lemma cubicPoly_factor (a b c : ℤ) {θ : ℝ} (hθ0 : θ ≠ 0)
    (hroot : θ ^ 3 - (a : ℝ) * θ ^ 2 + (b : ℝ) * θ - (c : ℝ) = 0) (z : ℂ) :
    aeval z (cubicPoly a b c) =
      (z - (θ : ℂ)) * (z ^ 2 - (((a : ℝ) - θ : ℝ) : ℂ) * z + (((c : ℝ) / θ : ℝ) : ℂ)) := by
  rw [aeval_cubicPoly_complex]
  have hb : (b : ℝ) = θ * ((a : ℝ) - θ) + (c : ℝ) / θ := by
    field_simp
    linarith
  have hbc : (b : ℂ) = (θ : ℂ) * ((a : ℂ) - (θ : ℂ)) + (c : ℂ) / (θ : ℂ) := by
    have := congrArg (fun r : ℝ => (r : ℂ)) hb
    push_cast at this
    exact this
  rw [hbc]
  have hθc : (θ : ℂ) ≠ 0 := by exact_mod_cast hθ0
  push_cast
  field_simp
  ring

private lemma quad_roots_complex (s d : ℝ) (hd : 0 < d) (z : ℂ) :
    z ^ 2 - (2 * s : ℂ) * z + ((s ^ 2 + d : ℝ) : ℂ) =
      (z - ⟨s, Real.sqrt d⟩) * (z - ⟨s, -Real.sqrt d⟩) := by
  apply Complex.ext
  · simp [sq]
    linear_combination -Real.sq_sqrt hd.le
  · simp [sq]
    ring

private lemma minpoly_eq_cubicPoly (a b c : ℤ) {θ : ℝ} (hθ0 : θ ≠ 0)
    (hroot : θ ^ 3 - (a : ℝ) * θ ^ 2 + (b : ℝ) * θ - (c : ℝ) = 0)
    (hd : 0 < (c : ℝ) / θ - (((a : ℝ) - θ) / 2) ^ 2)
    (hnonint : ∀ m : ℤ, (a : ℝ) - θ ≠ (m : ℝ)) :
    minpoly ℤ θ = cubicPoly a b c := by
  have haeval_r : aeval θ (cubicPoly a b c) = 0 := by
    rw [aeval_cubicPoly_real]; exact hroot
  have hint : IsIntegral ℤ θ :=
    ⟨cubicPoly a b c, cubicPoly_monic a b c, by simpa [Polynomial.aeval_def] using haeval_r⟩
  have hdvd : minpoly ℤ θ ∣ cubicPoly a b c :=
    minpoly.isIntegrallyClosed_dvd hint haeval_r
  obtain ⟨R, hR⟩ := hdvd
  have hmp_monic : (minpoly ℤ θ).Monic := minpoly.monic hint
  have hP_monic : (cubicPoly a b c).Monic := cubicPoly_monic a b c
  have hR_monic : R.Monic := by
    have hlc := congrArg Polynomial.leadingCoeff hR
    rw [hP_monic.leadingCoeff, leadingCoeff_mul, hmp_monic.leadingCoeff, one_mul] at hlc
    exact hlc.symm
  have hdeg_sum : (minpoly ℤ θ).natDegree + R.natDegree = 3 := by
    have h := congrArg Polynomial.natDegree hR
    rw [cubicPoly_natDegree, natDegree_mul hmp_monic.ne_zero hR_monic.ne_zero] at h
    exact h.symm
  have hmp_pos : 0 < (minpoly ℤ θ).natDegree := minpoly.natDegree_pos hint
  have hno_int_root : ∀ m : ℤ, aeval (m : ℂ) (cubicPoly a b c) ≠ 0 := by
    intro m hm
    rw [cubicPoly_factor a b c hθ0 hroot] at hm
    rcases mul_eq_zero.mp hm with h1 | h2
    · have hθm : θ = (m : ℝ) := by
        have := congrArg Complex.re (sub_eq_zero.mp h1)
        simpa using this.symm
      exact hnonint (a - m) (by rw [hθm]; push_cast; ring)
    · set s : ℝ := ((a : ℝ) - θ) / 2
      set d : ℝ := (c : ℝ) / θ - s ^ 2
      have hq : ((m : ℂ) ^ 2 - (2 * s : ℂ) * (m : ℂ) + ((s ^ 2 + d : ℝ) : ℂ)) = 0 := by
        convert h2 using 1
        simp only [s, d]
        push_cast
        ring
      rw [quad_roots_complex s d hd] at hq
      rcases mul_eq_zero.mp hq with hq1 | hq2
      · have him := congrArg Complex.im (sub_eq_zero.mp hq1)
        simp at him
        exact (Real.sqrt_pos.mpr hd).ne' him.symm
      · have him := congrArg Complex.im (sub_eq_zero.mp hq2)
        simp at him
        exact (Real.sqrt_pos.mpr hd).ne' him
  have hno_deg1 : ∀ Q : Polynomial ℤ, Q.Monic → Q ∣ cubicPoly a b c → Q.natDegree ≠ 1 := by
    intro Q hQm hQdvd hQ1
    have hQeq : Q = X + C (Q.coeff 0) := by
      ext n
      cases n with
      | zero => simp
      | succ k =>
        cases k with
        | zero =>
          simp only [coeff_add, coeff_X, coeff_C_succ, add_zero, ite_true]
          have hlc : Q.coeff 1 = Q.leadingCoeff := by rw [← hQ1]; rfl
          rw [hlc, hQm.leadingCoeff]
        | succ j =>
          simp only [coeff_add, coeff_X, coeff_C_succ, add_zero]
          have hgt : Q.natDegree < j + 2 := by omega
          rw [coeff_eq_zero_of_natDegree_lt hgt]
          simp
    obtain ⟨S, hS⟩ := hQdvd
    apply hno_int_root (-Q.coeff 0)
    rw [hS, map_mul, hQeq]
    simp
  have hR_deg : R.natDegree = 0 := by
    by_contra hne
    have h1 : (minpoly ℤ θ).natDegree = 1 ∨ R.natDegree = 1 := by omega
    rcases h1 with hmp1 | hR1
    · exact hno_deg1 (minpoly ℤ θ) hmp_monic ⟨R, hR⟩ hmp1
    · exact hno_deg1 R hR_monic ⟨minpoly ℤ θ, by rw [hR, mul_comm]⟩ hR1
  have hR1 : R = 1 := Polynomial.eq_one_of_monic_natDegree_zero hR_monic hR_deg
  rw [hR, hR1, mul_one]

private lemma approx_good_point (w₀ : ℂ) (hnorm : ‖w₀‖ < 1) (him : w₀.im ≠ 0)
    (hnonint : ∀ m : ℤ, 2 * w₀.re ≠ (m : ℝ)) :
    w₀ ∈ closure pisotConjugates := by
  classical
  rw [Metric.mem_closure_iff]
  intro ε hε
  set r : ℝ := w₀.re with hr_def
  set y : ℝ := w₀.im with hy_def
  set ρ : ℝ := r ^ 2 + y ^ 2 with hρ_def
  have hnorm_sq : ‖w₀‖ ^ 2 = ρ := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [r, y, ρ, sq]
  have hy_sq_pos : 0 < y ^ 2 := sq_pos_of_ne_zero him
  have hρ_pos : 0 < ρ := by nlinarith [sq_nonneg r]
  have hρ_lt_one : ρ < 1 := by
    rw [← hnorm_sq]
    have h0 : 0 ≤ ‖w₀‖ := norm_nonneg w₀
    nlinarith
  set k₀ : ℤ := ⌊2 * r⌋ with hk₀_def
  have hk₀_lt : (k₀ : ℝ) < 2 * r :=
    lt_of_le_of_ne (Int.floor_le (2 * r)) (fun h => hnonint k₀ h.symm)
  have hlt_k₀_succ : 2 * r < (k₀ : ℝ) + 1 := Int.lt_floor_add_one (2 * r)
  set M : ℝ := |2 * r| + 3 with hM_def
  have hM_ge : 3 ≤ M := by linarith [abs_nonneg (2 * r)]
  have hM_pos : 0 < M := by linarith
  let a : ℕ → ℤ := fun c => ⌊(c : ℝ) / ρ⌋
  let b : ℕ → ℤ := fun c => ⌊2 * r * (c : ℝ) / ρ⌋
  have ha_ge_c : ∀ c : ℕ, (c : ℝ) - 1 ≤ (a c : ℝ) := by
    intro c
    have hc : (c : ℝ) ≤ (c : ℝ) / ρ := by
      have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
      rw [le_div_iff₀ hρ_pos]
      nlinarith
    have hfl : (c : ℝ) / ρ - 1 < (a c : ℝ) := Int.sub_one_lt_floor _
    linarith
  have hex_root : ∀ᶠ c : ℕ in atTop,
      ∃ θ : ℝ, ((a c : ℝ) - M ≤ θ ∧ θ ≤ (a c : ℝ) + M) ∧
        θ ^ 3 - (a c : ℝ) * θ ^ 2 + (b c : ℝ) * θ - (c : ℝ) = 0 := by
    obtain ⟨C₀, hC₀⟩ := exists_nat_gt (max (2 * M + M * M + |2 * r| + 10) 10)
    rw [Filter.eventually_atTop]
    refine ⟨C₀, fun c hc => ?_⟩
    have hc_real : (C₀ : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
    have ha_lower : (a c : ℝ) > 2 * M + M * M + |2 * r| + 9 := by
      have h1 := ha_ge_c c
      have h2 : 2 * M + M * M + |2 * r| + 10 < (C₀ : ℝ) := lt_of_le_of_lt (le_max_left _ _) hC₀
      linarith
    have ha_pos : 0 < (a c : ℝ) := by nlinarith [abs_nonneg (2 * r), sq_nonneg M]
    have hc_pos : (1 : ℝ) ≤ (c : ℝ) := by
      have : (10 : ℝ) < (C₀ : ℝ) := lt_of_le_of_lt (le_max_right _ _) hC₀
      linarith
    have ha_lt_c_div : (c : ℝ) / ρ < (a c : ℝ) + 1 := Int.lt_floor_add_one _
    have hb_le : (b c : ℝ) ≤ |2 * r| * ((a c : ℝ) + 1) := by
      have h1 : (b c : ℝ) ≤ 2 * r * (c : ℝ) / ρ := Int.floor_le _
      have h2 : 2 * r * (c : ℝ) / ρ ≤ |2 * r| * ((c : ℝ) / ρ) := by
        rw [mul_div_assoc]
        exact mul_le_mul_of_nonneg_right (le_abs_self _) (div_nonneg (Nat.cast_nonneg c) hρ_pos.le)
      have h3 : |2 * r| * ((c : ℝ) / ρ) ≤ |2 * r| * ((a c : ℝ) + 1) :=
        mul_le_mul_of_nonneg_left ha_lt_c_div.le (abs_nonneg _)
      linarith
    have hb_ge : -|2 * r| * ((a c : ℝ) + 1) - 1 ≤ (b c : ℝ) := by
      have h1 : 2 * r * (c : ℝ) / ρ - 1 < (b c : ℝ) := Int.sub_one_lt_floor _
      have h2 : -|2 * r| * ((c : ℝ) / ρ) ≤ 2 * r * (c : ℝ) / ρ := by
        rw [mul_div_assoc]
        exact mul_le_mul_of_nonneg_right (neg_abs_le _) (div_nonneg (Nat.cast_nonneg c) hρ_pos.le)
      have h3 : -|2 * r| * ((a c : ℝ) + 1) ≤ -|2 * r| * ((c : ℝ) / ρ) := by
        have := mul_le_mul_of_nonneg_left ha_lt_c_div.le (abs_nonneg (2 * r))
        linarith
      linarith
    let g : ℝ → ℝ := fun x => x ^ 3 - (a c : ℝ) * x ^ 2 + (b c : ℝ) * x - (c : ℝ)
    have hg_cont : ContinuousOn g (Set.Icc ((a c : ℝ) - M) ((a c : ℝ) + M)) := by
      fun_prop
    have hg_lo : g ((a c : ℝ) - M) ≤ 0 := by
      have hfac : g ((a c : ℝ) - M) = ((a c : ℝ) - M) * (-M * ((a c : ℝ) - M) + (b c : ℝ)) - (c : ℝ) := by
        simp only [g]; ring
      rw [hfac]
      have hpos1 : 0 ≤ (a c : ℝ) - M := by nlinarith [abs_nonneg (2 * r)]
      have hneg2 : -M * ((a c : ℝ) - M) + (b c : ℝ) ≤ 0 := by
        nlinarith [hM_def, abs_nonneg (2 * r)]
      nlinarith
    have hg_hi : 0 ≤ g ((a c : ℝ) + M) := by
      have hfac : g ((a c : ℝ) + M) = ((a c : ℝ) + M) * (M * ((a c : ℝ) + M) + (b c : ℝ)) - (c : ℝ) := by
        simp only [g]; ring
      rw [hfac]
      have hpos1 : (c : ℝ) ≤ (a c : ℝ) + M := by
        have := ha_ge_c c; linarith
      have hpos2 : (1 : ℝ) ≤ M * ((a c : ℝ) + M) + (b c : ℝ) := by
        nlinarith [hM_def, abs_nonneg (2 * r)]
      nlinarith
    have hmem : (0 : ℝ) ∈ Set.Icc (g ((a c : ℝ) - M)) (g ((a c : ℝ) + M)) := ⟨hg_lo, hg_hi⟩
    have hsub : Set.Icc (g ((a c : ℝ) - M)) (g ((a c : ℝ) + M)) ⊆
        g '' Set.Icc ((a c : ℝ) - M) ((a c : ℝ) + M) :=
      intermediate_value_Icc (by linarith : (a c : ℝ) - M ≤ (a c : ℝ) + M) hg_cont
    obtain ⟨θ, hθ_mem, hθ_eq⟩ := hsub hmem
    exact ⟨θ, hθ_mem, hθ_eq⟩
  let θ : ℕ → ℝ := fun c =>
    if h : ∃ t : ℝ, ((a c : ℝ) - M ≤ t ∧ t ≤ (a c : ℝ) + M) ∧
        t ^ 3 - (a c : ℝ) * t ^ 2 + (b c : ℝ) * t - (c : ℝ) = 0
    then Classical.choose h else 1
  have hθ_spec : ∀ᶠ c : ℕ in atTop,
      ((a c : ℝ) - M ≤ θ c ∧ θ c ≤ (a c : ℝ) + M) ∧
        (θ c) ^ 3 - (a c : ℝ) * (θ c) ^ 2 + (b c : ℝ) * (θ c) - (c : ℝ) = 0 := by
    filter_upwards [hex_root] with c hc
    simpa only [θ, dif_pos hc] using Classical.choose_spec hc
  have hinv_nat : Tendsto (fun c : ℕ => ((c : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hθ_div_c : Tendsto (fun c : ℕ => θ c / (c : ℝ)) atTop (𝓝 (1 / ρ)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (g := fun c : ℕ => 1 / ρ - (M + 1) * ((c : ℝ))⁻¹)
      (h := fun c : ℕ => 1 / ρ + M * ((c : ℝ))⁻¹) ?_ ?_ ?_ ?_
    · simpa using (tendsto_const_nhds (x := 1 / ρ)).sub (hinv_nat.const_mul (M + 1))
    · simpa using (tendsto_const_nhds (x := 1 / ρ)).add (hinv_nat.const_mul M)
    · filter_upwards [hθ_spec, eventually_ge_atTop 1] with c ⟨⟨hlo, _⟩, _⟩ hc1
      have hc_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast (by omega : 0 < c)
      have ha_lo : (c : ℝ) / ρ - 1 < (a c : ℝ) := Int.sub_one_lt_floor _
      have h1 : (c : ℝ) / ρ - (M + 1) ≤ θ c := by linarith
      have h2 := div_le_div_of_nonneg_right h1 hc_pos.le
      have h3 : ((c : ℝ) / ρ - (M + 1)) / (c : ℝ) = 1 / ρ - (M + 1) * ((c : ℝ))⁻¹ := by
        field_simp
      linarith
    · filter_upwards [hθ_spec, eventually_ge_atTop 1] with c ⟨⟨_, hhi⟩, _⟩ hc1
      have hc_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast (by omega : 0 < c)
      have ha_hi : (a c : ℝ) ≤ (c : ℝ) / ρ := Int.floor_le _
      have h1 : θ c ≤ (c : ℝ) / ρ + M := by linarith
      have h2 := div_le_div_of_nonneg_right h1 hc_pos.le
      have h3 : ((c : ℝ) / ρ + M) / (c : ℝ) = 1 / ρ + M * ((c : ℝ))⁻¹ := by
        field_simp
      linarith
  have hc_div_θ : Tendsto (fun c : ℕ => (c : ℝ) / θ c) atTop (𝓝 ρ) := by
    have h1 : Tendsto (fun c : ℕ => (θ c / (c : ℝ))⁻¹) atTop (𝓝 ((1 / ρ)⁻¹)) :=
      hθ_div_c.inv₀ (by positivity)
    rw [one_div, inv_inv] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with c _
    rw [inv_div]
  have hb_div_c : Tendsto (fun c : ℕ => (b c : ℝ) / (c : ℝ)) atTop (𝓝 (2 * r / ρ)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (g := fun c : ℕ => 2 * r / ρ - ((c : ℝ))⁻¹)
      (h := fun _ : ℕ => 2 * r / ρ) ?_ tendsto_const_nhds ?_ ?_
    · simpa using (tendsto_const_nhds (x := 2 * r / ρ)).sub hinv_nat
    · filter_upwards [eventually_ge_atTop 1] with c hc1
      have hc_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast (by omega : 0 < c)
      have h1 : 2 * r * (c : ℝ) / ρ - 1 < (b c : ℝ) := Int.sub_one_lt_floor _
      have h2 := div_le_div_of_nonneg_right h1.le hc_pos.le
      have h3 : (2 * r * (c : ℝ) / ρ - 1) / (c : ℝ) = 2 * r / ρ - ((c : ℝ))⁻¹ := by
        field_simp
      linarith
    · filter_upwards [eventually_ge_atTop 1] with c hc1
      have hc_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast (by omega : 0 < c)
      have h1 : (b c : ℝ) ≤ 2 * r * (c : ℝ) / ρ := Int.floor_le _
      have h2 := div_le_div_of_nonneg_right h1 hc_pos.le
      have h3 : (2 * r * (c : ℝ) / ρ) / (c : ℝ) = 2 * r / ρ := by field_simp
      linarith
  have hθ_atTop : Tendsto θ atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := -(M + 1))))
    filter_upwards [hθ_spec] with c ⟨⟨hlo, _⟩, _⟩
    have := ha_ge_c c
    linarith
  have hθ_gt_one : ∀ᶠ c : ℕ in atTop, 1 < θ c :=
    hθ_atTop.eventually (eventually_gt_atTop 1)
  have hinv_θ : Tendsto (fun c : ℕ => (θ c)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hθ_atTop
  have hdiff_lim : Tendsto (fun c : ℕ => (a c : ℝ) - θ c) atTop (𝓝 (2 * r)) := by
    have h1 : Tendsto (fun c : ℕ => ((b c : ℝ) / (c : ℝ)) * ((c : ℝ) / θ c) - ((c : ℝ) / θ c) * (θ c)⁻¹)
        atTop (𝓝 ((2 * r / ρ) * ρ - ρ * 0)) :=
      (hb_div_c.mul hc_div_θ).sub (hc_div_θ.mul hinv_θ)
    have hlim_eq : (2 * r / ρ) * ρ - ρ * 0 = 2 * r := by field_simp; ring
    rw [hlim_eq] at h1
    refine h1.congr' ?_
    filter_upwards [hθ_spec, hθ_gt_one, eventually_ge_atTop 1] with c ⟨_, hrt⟩ hθ1 hc1
    have hθ0 : θ c ≠ 0 := by linarith
    have hc0 : (c : ℝ) ≠ 0 := by exact_mod_cast (by omega : c ≠ 0)
    field_simp
    linarith
  let s : ℕ → ℝ := fun c => ((a c : ℝ) - θ c) / 2
  let d : ℕ → ℝ := fun c => (c : ℝ) / θ c - (s c) ^ 2
  have hs_lim : Tendsto s atTop (𝓝 r) := by
    simpa using hdiff_lim.div_const 2
  have hd_lim : Tendsto d atTop (𝓝 (y ^ 2)) := by
    have h1 : Tendsto d atTop (𝓝 (ρ - r ^ 2)) := hc_div_θ.sub (hs_lim.pow 2)
    have h2 : ρ - r ^ 2 = y ^ 2 := by simp [ρ]
    rwa [h2] at h1
  let w : ℕ → ℂ := fun c => ⟨s c, if 0 ≤ y then Real.sqrt (d c) else -Real.sqrt (d c)⟩
  have hw_lim : Tendsto w atTop (𝓝 w₀) := by
    have him_lim : Tendsto (fun c => if 0 ≤ y then Real.sqrt (d c) else -Real.sqrt (d c)) atTop (𝓝 y) := by
      split_ifs with hy0
      · have hsq : Real.sqrt (y ^ 2) = y := Real.sqrt_sq hy0
        rw [← hsq]
        exact (Real.continuous_sqrt.tendsto _).comp hd_lim
      · have hy_neg : 0 ≤ -y := by linarith
        have hsq : -Real.sqrt (y ^ 2) = y := by
          rw [show y ^ 2 = (-y) ^ 2 by ring, Real.sqrt_sq hy_neg]; ring
        rw [← hsq]
        exact ((Real.continuous_sqrt.tendsto _).comp hd_lim).neg
    have hpair := hs_lim.prodMk_nhds him_lim
    have hcont : Continuous (fun p : ℝ × ℝ => (⟨p.1, p.2⟩ : ℂ)) := by
      have : (fun p : ℝ × ℝ => (⟨p.1, p.2⟩ : ℂ)) = fun p => (p.1 : ℂ) + (p.2 : ℂ) * Complex.I := by
        funext p; apply Complex.ext <;> simp
      rw [this]
      fun_prop
    have hcomp := (hcont.tendsto (r, y)).comp hpair
    have hw0_eq : (⟨r, y⟩ : ℂ) = w₀ := Complex.ext rfl rfl
    rw [hw0_eq] at hcomp
    exact hcomp
  have hev_all : ∀ᶠ c : ℕ in atTop,
      ((θ c) ^ 3 - (a c : ℝ) * (θ c) ^ 2 + (b c : ℝ) * (θ c) - (c : ℝ) = 0) ∧
      1 < θ c ∧
      0 < d c ∧
      (c : ℝ) / θ c < 1 ∧
      ((k₀ : ℝ) < (a c : ℝ) - θ c ∧ (a c : ℝ) - θ c < (k₀ : ℝ) + 1) ∧
      dist w₀ (w c) < ε := by
    have h1 := hθ_spec.mono fun _ hc => hc.2
    have h2 := hθ_gt_one
    have h3 : ∀ᶠ c : ℕ in atTop, 0 < d c := hd_lim.eventually (Ioi_mem_nhds hy_sq_pos)
    have h4 : ∀ᶠ c : ℕ in atTop, (c : ℝ) / θ c < 1 := hc_div_θ.eventually (Iio_mem_nhds hρ_lt_one)
    have h5 : ∀ᶠ c : ℕ in atTop, (k₀ : ℝ) < (a c : ℝ) - θ c ∧ (a c : ℝ) - θ c < (k₀ : ℝ) + 1 :=
      (hdiff_lim.eventually (Ioi_mem_nhds hk₀_lt)).and
        (hdiff_lim.eventually (Iio_mem_nhds hlt_k₀_succ))
    have h6 : ∀ᶠ c : ℕ in atTop, dist w₀ (w c) < ε := by
      have := hw_lim.eventually (Metric.ball_mem_nhds w₀ hε)
      filter_upwards [this] with c hc
      rw [dist_comm]
      exact hc
    filter_upwards [h1, h2, h3, h4, h5, h6] with c c1 c2 c3 c4 c5 c6
    exact ⟨c1, c2, c3, c4, c5, c6⟩
  obtain ⟨c, hroot, hθ1, hdpos, hrho1, ⟨hkl, hku⟩, hdist⟩ := hev_all.exists
  have hθ0 : θ c ≠ 0 := by linarith
  have hnonint_c : ∀ m : ℤ, (a c : ℝ) - θ c ≠ (m : ℝ) := by
    intro m hm
    rw [hm] at hkl hku
    have h1 : k₀ < m := by exact_mod_cast hkl
    have h2 : m < k₀ + 1 := by exact_mod_cast hku
    omega
  have hmp : minpoly ℤ (θ c) = cubicPoly (a c) (b c) (c : ℤ) :=
    minpoly_eq_cubicPoly (a c) (b c) (c : ℤ) hθ0 hroot hdpos hnonint_c
  have hpisot : IsPisot (θ c) := by
    have haeval_r : aeval (θ c) (cubicPoly (a c) (b c) (c : ℤ)) = 0 := by
      rw [aeval_cubicPoly_real]; exact hroot
    refine ⟨⟨cubicPoly (a c) (b c) (c : ℤ), cubicPoly_monic _ _ _,
      by simpa [Polynomial.aeval_def] using haeval_r⟩, hθ1, ?_⟩
    intro z hz hzne
    rw [hmp, cubicPoly_factor (a c) (b c) (c : ℤ) hθ0 hroot] at hz
    rcases mul_eq_zero.mp hz with h1 | h2
    · exact absurd (sub_eq_zero.mp h1) hzne
    · have hq : z ^ 2 - (2 * s c : ℂ) * z + (((s c) ^ 2 + d c : ℝ) : ℂ) = 0 := by
        convert h2 using 1
        simp only [s, d]
        push_cast
        ring
      rw [quad_roots_complex (s c) (d c) hdpos] at hq
      have hnsq : ‖z‖ ^ 2 = (c : ℝ) / θ c := by
        rcases mul_eq_zero.mp hq with hq1 | hq2
        · have hz_eq := sub_eq_zero.mp hq1
          rw [hz_eq, Complex.sq_norm, Complex.normSq_apply]
          simp only [Real.mul_self_sqrt hdpos.le]
          simp only [d]; ring
        · have hz_eq := sub_eq_zero.mp hq2
          rw [hz_eq, Complex.sq_norm, Complex.normSq_apply]
          simp only [neg_mul_neg, Real.mul_self_sqrt hdpos.le]
          simp only [d]; ring
      have h0 : 0 ≤ ‖z‖ := norm_nonneg z
      nlinarith
  have hw_root : aeval (w c) (minpoly ℤ (θ c)) = 0 := by
    rw [hmp, cubicPoly_factor (a c) (b c) (c : ℤ) hθ0 hroot]
    apply mul_eq_zero_of_right
    have hq : (w c) ^ 2 - (2 * s c : ℂ) * (w c) + (((s c) ^ 2 + d c : ℝ) : ℂ) = 0 := by
      rw [quad_roots_complex (s c) (d c) hdpos]
      simp only [w]
      split_ifs <;> simp
    convert hq using 1
    simp only [s, d]
    push_cast
    ring
  have hw_ne : w c ≠ (θ c : ℂ) := by
    intro heq
    have him' := congrArg Complex.im heq
    simp only [w, Complex.ofReal_im] at him'
    split_ifs at him'
    · exact (Real.sqrt_pos.mpr hdpos).ne' him'
    · exact (Real.sqrt_pos.mpr hdpos).ne' (neg_eq_zero.mp him')
  exact ⟨w c, ⟨θ c, hpisot, hw_root, hw_ne⟩, hdist⟩

theorem w_main : Metric.closedBall (0 : ℂ) 1 ⊆ closure pisotConjugates := by
  classical
  intro z₀ hz₀
  rw [Metric.mem_closedBall, dist_zero_right] at hz₀
  rw [Metric.mem_closure_iff]
  intro ε hε
  set δ : ℝ := min (ε / 4) (1 / 4) with hδ_def
  have hδ_pos : 0 < δ := lt_min (by linarith) (by norm_num)
  have hδ_le_eps : δ ≤ ε / 4 := min_le_left _ _
  have hδ_le_q : δ ≤ 1 / 4 := min_le_right _ _
  set u : ℂ := ((1 - δ : ℝ) : ℂ) * z₀ with hu_def
  have hu_norm : ‖u‖ ≤ 1 - δ := by
    rw [hu_def, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    nlinarith [norm_nonneg z₀]
  have hdist_u : ‖z₀ - u‖ ≤ δ := by
    have heq : z₀ - u = (δ : ℂ) * z₀ := by rw [hu_def]; push_cast; ring
    rw [heq, norm_mul, Complex.norm_real, Real.norm_of_nonneg hδ_pos.le]
    nlinarith [norm_nonneg z₀]
  let α : ℝ := if ∃ m : ℤ, 2 * (u.re + δ / 16) = (m : ℝ) then δ / 8 else δ / 16
  let β : ℝ := if u.im + δ / 16 = 0 then δ / 8 else δ / 16
  have hα_pos : 0 < α := by dsimp [α]; split_ifs <;> linarith
  have hα_le : α ≤ δ / 8 := by dsimp [α]; split_ifs <;> linarith
  have hβ_pos : 0 < β := by dsimp [β]; split_ifs <;> linarith
  have hβ_le : β ≤ δ / 8 := by dsimp [β]; split_ifs <;> linarith
  set w₀ : ℂ := ⟨u.re + α, u.im + β⟩ with hw₀_def
  have hdiff_w₀ : ‖w₀ - u‖ ≤ δ / 4 := by
    have hre : (w₀ - u).re = α := by simp [w₀]
    have him : (w₀ - u).im = β := by simp [w₀]
    have hle := Complex.norm_le_abs_re_add_abs_im (w₀ - u)
    rw [hre, him, abs_of_pos hα_pos, abs_of_pos hβ_pos] at hle
    linarith
  have hw₀_norm : ‖w₀‖ < 1 := by
    have htri : ‖w₀‖ ≤ ‖u‖ + ‖w₀ - u‖ := by
      have := norm_add_le u (w₀ - u)
      simpa [add_sub_cancel] using this
    linarith
  have hw₀_im : w₀.im ≠ 0 := by
    simp only [w₀, β]
    split_ifs with h
    · linarith
    · exact h
  have hw₀_nonint : ∀ m : ℤ, 2 * w₀.re ≠ (m : ℝ) := by
    intro m hm
    simp only [w₀, α] at hm
    split_ifs at hm with h
    · obtain ⟨k, hk⟩ := h
      have hdiff : ((m - k : ℤ) : ℝ) = δ / 8 := by push_cast; linarith
      have hgt : (0 : ℝ) < ((m - k : ℤ) : ℝ) := by linarith
      have hlt : ((m - k : ℤ) : ℝ) < 1 := by linarith
      have h1 : (0 : ℤ) < m - k := by exact_mod_cast hgt
      have h2 : m - k < 1 := by exact_mod_cast hlt
      omega
    · exact h ⟨m, hm⟩
  have hmem := approx_good_point w₀ hw₀_norm hw₀_im hw₀_nonint
  rw [Metric.mem_closure_iff] at hmem
  obtain ⟨z, hz, hzw⟩ := hmem (ε / 2) (by linarith)
  refine ⟨z, hz, ?_⟩
  have h1 : dist z₀ w₀ ≤ 5 * δ / 4 := by
    have htri : dist z₀ w₀ ≤ dist z₀ u + dist u w₀ := dist_triangle z₀ u w₀
    rw [dist_eq_norm z₀ u, dist_eq_norm u w₀, norm_sub_rev u w₀] at htri
    linarith
  have h2 : dist z₀ z ≤ dist z₀ w₀ + dist w₀ z := dist_triangle z₀ w₀ z
  linarith

end OMA.S_mo_377237

theorem OMA.solution : type_of% @OMA.S_mo_377237.main := OMA.S_mo_377237.w_main

