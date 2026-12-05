import OMAStatements.S_mo_379251
import Mathlib

open MeasureTheory Filter

private lemma cauchy_est_1d (R : ℝ) (hR : 0 < R) (g : ℂ → ℂ) (a : ℕ → ℂ) (M : ℝ)
    (hsum : ∀ ζ : ℂ, ‖ζ‖ < R → HasSum (fun k : ℕ => a k * ζ ^ k) (g ζ))
    (hbound : ∀ ζ : ℂ, ‖ζ‖ < R → ‖g ζ‖ ≤ M) :
    ∀ m : ℕ, ‖a m‖ * R ^ m ≤ M := by
  intro m
  have hr_bound : ∀ r : ℝ, 0 < r → r < R → ‖a m‖ * r ^ m ≤ M := by
    intro r hr0 hrR
    let s : ℝ := (r + R) / 2
    have hs0 : 0 < s := by dsimp only [s]; linarith
    have hrs : r < s := by dsimp only [s]; linarith
    have hsR : s < R := by dsimp only [s]; linarith
    have hsum_s : Summable (fun k : ℕ => a k * (s : ℂ) ^ k) :=
      (hsum (s : ℂ) (by simpa [Complex.norm_real, Real.norm_of_nonneg hs0.le] using hsR)).summable
    have htend0 : Tendsto (fun k : ℕ => ‖a k * (s : ℂ) ^ k‖) atTop (nhds 0) := by
      simpa using hsum_s.tendsto_atTop_zero.norm
    obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp
      (htend0.eventually (Metric.ball_mem_nhds 0 zero_lt_one))
    let B : ℝ := (∑ k ∈ Finset.range K, ‖a k * (s : ℂ) ^ k‖) + 1
    have hB_le : ∀ k : ℕ, ‖a k‖ * s ^ k ≤ B := by
      intro k
      have hnorm : ‖a k * (s : ℂ) ^ k‖ = ‖a k‖ * s ^ k := by
        rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hs0.le]
      rw [← hnorm]
      by_cases hk : k < K
      · have hle : ‖a k * (s : ℂ) ^ k‖ ≤ ∑ j ∈ Finset.range K, ‖a j * (s : ℂ) ^ j‖ :=
          Finset.single_le_sum (f := fun j => ‖a j * (s : ℂ) ^ j‖)
            (fun _ _ => norm_nonneg _) (Finset.mem_range.mpr hk)
        dsimp only [B]; linarith
      · have hlt : dist ‖a k * (s : ℂ) ^ k‖ 0 < 1 := hK k (not_lt.mp hk)
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hlt
        have hsum_nn : 0 ≤ ∑ j ∈ Finset.range K, ‖a j * (s : ℂ) ^ j‖ :=
          Finset.sum_nonneg fun _ _ => norm_nonneg _
        dsimp only [B]; linarith
    have hgeom : Summable (fun k : ℕ => B * (r / s) ^ k) :=
      (summable_geometric_of_lt_one (div_nonneg hr0.le hs0.le) ((div_lt_one hs0).mpr hrs)).mul_left B
    have hsum_r : Summable (fun k : ℕ => ‖a k‖ * r ^ k) := by
      refine Summable.of_nonneg_of_le (fun k => mul_nonneg (norm_nonneg _) (pow_nonneg hr0.le _))
        (fun k => ?_) hgeom
      have h1 : ‖a k‖ * r ^ k = (‖a k‖ * s ^ k) * (r / s) ^ k := by
        rw [mul_assoc, ← mul_pow, mul_div_cancel₀ _ hs0.ne']
      rw [h1]
      exact mul_le_mul_of_nonneg_right (hB_le k) (pow_nonneg (div_nonneg hr0.le hs0.le) k)
    let F : ℕ → ℝ → ℂ := fun k θ =>
      a k * ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ k *
        Complex.exp (-Complex.I * (m : ℂ) * (θ : ℂ))
    have hF_norm : ∀ k θ, ‖F k θ‖ = ‖a k‖ * r ^ k := by
      intro k θ
      have h1 : ‖Complex.exp (Complex.I * (θ : ℂ))‖ = 1 := by
        rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I θ
      have h2 : ‖Complex.exp (-Complex.I * (m : ℂ) * (θ : ℂ))‖ = 1 := by
        have heq : -Complex.I * (m : ℂ) * (θ : ℂ) = (((-(m : ℝ) * θ : ℝ) : ℂ) * Complex.I) := by
          push_cast; ring
        rw [heq]; exact Complex.norm_exp_ofReal_mul_I _
      simp only [F, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr0.le,
        h1, h2, mul_one]
    have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
    let μ : Measure ℝ := volume.restrict (Set.Ioc 0 (2 * Real.pi))
    have hF_int : ∀ k : ℕ, Integrable (F k) μ := by
      intro k
      have hcont : Continuous (F k) := by
        unfold F
        fun_prop
      exact hcont.integrableOn_Ioc
    have hF_sum_norm : Summable (fun k : ℕ => ∫ θ, ‖F k θ‖ ∂μ) := by
      have heq : (fun k : ℕ => ∫ θ, ‖F k θ‖ ∂μ) = fun k : ℕ => (2 * Real.pi) * (‖a k‖ * r ^ k) := by
        funext k
        simp_rw [hF_norm k]
        change ∫ _θ in Set.Ioc 0 (2 * Real.pi), ‖a k‖ * r ^ k = _
        rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le h2pi_pos.le, sub_zero]
      rw [heq]
      exact hsum_r.mul_left (2 * Real.pi)
    have htsum_eq : ∑' k : ℕ, (∫ θ, F k θ ∂μ) = ∫ θ, (∑' k : ℕ, F k θ) ∂μ :=
      integral_tsum_of_summable_integral_norm hF_int hF_sum_norm
    have htsum_pt : ∀ θ : ℝ, (∑' k : ℕ, F k θ) =
        g ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) *
          Complex.exp (-Complex.I * (m : ℂ) * (θ : ℂ)) := by
      intro θ
      have hnorm_z : ‖(r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖ < R := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le,
          show ‖Complex.exp (Complex.I * (θ : ℂ))‖ = 1 by
            rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I θ, mul_one]
        exact hrR
      exact ((hsum _ hnorm_z).mul_right _).tsum_eq
    have hint_k : ∀ k : ℕ, (∫ θ, F k θ ∂μ) =
        if k = m then (2 * Real.pi : ℂ) * (a m * (r : ℂ) ^ m) else 0 := by
      intro k
      change ∫ θ in Set.Ioc 0 (2 * Real.pi), F k θ = _
      rw [← intervalIntegral.integral_of_le h2pi_pos.le]
      have hF_simp : ∀ θ : ℝ, F k θ =
          (a k * (r : ℂ) ^ k) * Complex.exp ((((k : ℤ) - (m : ℤ) : ℤ) : ℂ) * Complex.I * (θ : ℂ)) := by
        intro θ
        simp only [F, mul_pow, ← Complex.exp_nat_mul, mul_assoc, ← Complex.exp_add]
        congr 3
        push_cast
        ring
      simp_rw [hF_simp]
      rw [intervalIntegral.integral_const_mul]
      by_cases hkm : k = m
      · subst hkm
        simp [intervalIntegral.integral_const, Complex.real_smul]
        ring
      · rw [if_neg hkm]
        set d : ℤ := (k : ℤ) - (m : ℤ)
        have hd0 : d ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hkm)
        have hc_ne : ((d : ℂ) * Complex.I) ≠ 0 :=
          mul_ne_zero (Int.cast_ne_zero.mpr hd0) Complex.I_ne_zero
        have hderiv : ∀ θ : ℝ, HasDerivAt
            (fun x : ℝ => Complex.exp ((d : ℂ) * Complex.I * (x : ℂ)) / ((d : ℂ) * Complex.I))
            (Complex.exp ((d : ℂ) * Complex.I * (θ : ℂ))) θ := by
          intro θ
          have h1 : HasDerivAt (fun x : ℝ => (d : ℂ) * Complex.I * (x : ℂ))
              ((d : ℂ) * Complex.I) θ := by
            have hof : HasDerivAt (fun x : ℝ => (x : ℂ)) 1 θ := Complex.ofRealCLM.hasDerivAt
            simpa using hof.const_mul ((d : ℂ) * Complex.I)
          have h2 : HasDerivAt (fun x : ℝ => Complex.exp ((d : ℂ) * Complex.I * (x : ℂ)))
              (Complex.exp ((d : ℂ) * Complex.I * (θ : ℂ)) * ((d : ℂ) * Complex.I)) θ :=
            h1.cexp
          have h3 := h2.div_const ((d : ℂ) * Complex.I)
          rwa [mul_div_cancel_right₀ _ hc_ne] at h3
        have hcont : Continuous (fun θ : ℝ => Complex.exp ((d : ℂ) * Complex.I * (θ : ℂ))) := by
          fun_prop
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => hderiv θ)
          (hcont.intervalIntegrable _ _)]
        have hexp2pi : Complex.exp ((d : ℂ) * Complex.I * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
          have heq : (d : ℂ) * Complex.I * ((2 * Real.pi : ℝ) : ℂ) =
              (d : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
          rw [heq]
          exact Complex.exp_int_mul_two_pi_mul_I d
        rw [hexp2pi]
        simp
    have hlhs : ∑' k : ℕ, (∫ θ, F k θ ∂μ) = (2 * Real.pi : ℂ) * (a m * (r : ℂ) ^ m) := by
      simp_rw [hint_k, tsum_ite_eq]
    rw [hlhs] at htsum_eq
    have hrhs_eq : (∫ θ, (∑' k : ℕ, F k θ) ∂μ) =
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          g ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) *
            Complex.exp (-Complex.I * (m : ℂ) * (θ : ℂ)) := by
      simp_rw [htsum_pt]
      exact (intervalIntegral.integral_of_le h2pi_pos.le).symm
    rw [hrhs_eq] at htsum_eq
    have hnorm_le : ‖(2 * Real.pi : ℂ) * (a m * (r : ℂ) ^ m)‖ ≤ M * |2 * Real.pi - 0| := by
      rw [htsum_eq]
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun θ _ => ?_
      have hnorm_z : ‖(r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖ < R := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le,
          show ‖Complex.exp (Complex.I * (θ : ℂ))‖ = 1 by
            rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I θ, mul_one]
        exact hrR
      have h2 : ‖Complex.exp (-Complex.I * (m : ℂ) * (θ : ℂ))‖ = 1 := by
        have heq : -Complex.I * (m : ℂ) * (θ : ℂ) = (((-(m : ℝ) * θ : ℝ) : ℂ) * Complex.I) := by
          push_cast; ring
        rw [heq]; exact Complex.norm_exp_ofReal_mul_I _
      rw [norm_mul, h2, mul_one]
      exact hbound _ hnorm_z
    have hnorm_lhs : ‖(2 * Real.pi : ℂ) * (a m * (r : ℂ) ^ m)‖ =
        (2 * Real.pi) * (‖a m‖ * r ^ m) := by
      have h2pi_c : (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) := by push_cast; rfl
      rw [h2pi_c, norm_mul, norm_mul, norm_pow, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg h2pi_pos.le, Real.norm_of_nonneg hr0.le]
    rw [hnorm_lhs, sub_zero, abs_of_pos h2pi_pos] at hnorm_le
    nlinarith
  have htend : Tendsto (fun k : ℕ => ‖a m‖ * (R * (1 - 1 / ((k : ℝ) + 2))) ^ m) atTop
      (nhds (‖a m‖ * R ^ m)) := by
    have h1 : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 2)) atTop (nhds 0) := by
      have h0 : Tendsto (fun k : ℕ => 1 / (((k + 1 : ℕ) : ℝ) + 1)) atTop (nhds 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)
      refine h0.congr fun k => ?_
      push_cast; ring
    have h2 : Tendsto (fun k : ℕ => R * (1 - 1 / ((k : ℝ) + 2))) atTop (nhds (R * (1 - 0))) :=
      tendsto_const_nhds.mul (tendsto_const_nhds.sub h1)
    rw [sub_zero, mul_one] at h2
    exact tendsto_const_nhds.mul (h2.pow m)
  refine le_of_tendsto htend (Eventually.of_forall fun k => ?_)
  have hk_pos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
  have hfrac_lt : 1 / ((k : ℝ) + 2) < 1 := by
    rw [div_lt_one hk_pos]; linarith [Nat.cast_nonneg (α := ℝ) k]
  have hfrac_pos : 0 < 1 / ((k : ℝ) + 2) := by positivity
  exact hr_bound (R * (1 - 1 / ((k : ℝ) + 2))) (mul_pos hR (by linarith)) (by nlinarith)

private lemma summable_pi_geom (d : ℕ) :
    ∀ (q : Fin d → ℝ), (∀ k, 0 ≤ q k) → (∀ k, q k < 1) →
      Summable (fun i : Fin d → ℕ => ∏ k : Fin d, q k ^ i k) := by
  induction d with
  | zero =>
    intro _ _ _
    exact summable_of_hasFiniteSupport (Set.toFinite _)
  | succ d ih =>
    intro q hq0 hq1
    have h0 : Summable (fun m : ℕ => q 0 ^ m) :=
      summable_geometric_of_lt_one (hq0 0) (hq1 0)
    have htail : Summable (fun j : Fin d → ℕ => ∏ k : Fin d, q k.succ ^ j k) :=
      ih (fun k => q k.succ) (fun k => hq0 k.succ) (fun k => hq1 k.succ)
    have hprod : Summable (fun p : ℕ × (Fin d → ℕ) =>
        q 0 ^ p.1 * ∏ k : Fin d, q k.succ ^ p.2 k) := by
      rw [summable_prod_of_nonneg (fun p : ℕ × (Fin d → ℕ) =>
        mul_nonneg (pow_nonneg (hq0 0) p.1)
          (Finset.prod_nonneg fun k _ => pow_nonneg (hq0 k.succ) (p.2 k)))]
      refine ⟨fun m => htail.mul_left (q 0 ^ m), ?_⟩
      simp_rw [tsum_mul_left]
      exact h0.mul_right _
    let g : (Fin (d + 1) → ℕ) → ℕ × (Fin d → ℕ) := fun i => (i 0, fun k => i k.succ)
    have hg : Function.Injective g := by
      intro i j hij
      ext k
      refine Fin.cases ?_ ?_ k
      · exact congrArg Prod.fst hij
      · intro k'; exact congrFun (congrArg Prod.snd hij) k'
    refine (hprod.comp_injective hg).congr fun i => ?_
    simp only [Function.comp_apply, g, Fin.prod_univ_succ]

private lemma abs_summable_of_polydisc (d : ℕ) (ρ : Fin d → ℝ) (f : (Fin d → ℂ) → ℂ)
    (c : (Fin d → ℕ) → ℂ) (hρ : ∀ k, 0 < ρ k)
    (hsum : ∀ z : Fin d → ℂ, (∀ k, ‖z k‖ < ρ k) →
      HasSum (fun i : Fin d → ℕ => c i * ∏ k, z k ^ i k) (f z))
    (z : Fin d → ℂ) (hz : ∀ k, ‖z k‖ < ρ k) :
    Summable (fun i : Fin d → ℕ => ‖c i * ∏ k, z k ^ i k‖) := by
  let s : Fin d → ℝ := fun k => (‖z k‖ + ρ k) / 2
  have hs_pos : ∀ k, 0 < s k := fun k => by dsimp only [s]; linarith [norm_nonneg (z k), hρ k]
  have hzs : ∀ k, ‖z k‖ < s k := fun k => by dsimp only [s]; linarith [hz k]
  have hsρ : ∀ k, s k < ρ k := fun k => by dsimp only [s]; linarith [hz k]
  have hsum_s : Summable (fun i : Fin d → ℕ => c i * ∏ k, (s k : ℂ) ^ i k) :=
    (hsum (fun k => (s k : ℂ)) fun k => by
      simpa [Complex.norm_real, Real.norm_of_nonneg (hs_pos k).le] using hsρ k).summable
  have hfin : ({i : Fin d → ℕ | 1 ≤ ‖c i * ∏ k, (s k : ℂ) ^ i k‖} : Set _).Finite := by
    have hnorm0 : Tendsto (fun i => ‖c i * ∏ k, (s k : ℂ) ^ i k‖) cofinite (nhds 0) := by
      simpa using hsum_s.tendsto_cofinite_zero.norm
    have hev := hnorm0.eventually (gt_mem_nhds zero_lt_one)
    have hcompl : ({i : Fin d → ℕ | ¬ ‖c i * ∏ k, (s k : ℂ) ^ i k‖ < 1} : Set _).Finite := hev
    simpa [not_lt] using hcompl
  let B : ℝ := (∑ i ∈ hfin.toFinset, ‖c i * ∏ k, (s k : ℂ) ^ i k‖) + 1
  have hB_le : ∀ i : Fin d → ℕ, ‖c i * ∏ k, (s k : ℂ) ^ i k‖ ≤ B := by
    intro i
    by_cases hi : i ∈ hfin.toFinset
    · have hle := Finset.single_le_sum (f := fun j => ‖c j * ∏ k, (s k : ℂ) ^ j k‖)
        (fun _ _ => norm_nonneg _) hi
      dsimp only [B]; linarith
    · have hlt : ‖c i * ∏ k, (s k : ℂ) ^ i k‖ < 1 := by
        rw [Set.Finite.mem_toFinset] at hi
        exact not_le.mp hi
      have hnn : 0 ≤ ∑ j ∈ hfin.toFinset, ‖c j * ∏ k, (s k : ℂ) ^ j k‖ :=
        Finset.sum_nonneg fun _ _ => norm_nonneg _
      dsimp only [B]; linarith
  have hgeom : Summable (fun i : Fin d → ℕ => B * ∏ k : Fin d, (‖z k‖ / s k) ^ i k) :=
    (summable_pi_geom d (fun k => ‖z k‖ / s k)
      (fun k => div_nonneg (norm_nonneg _) (hs_pos k).le)
      (fun k => (div_lt_one (hs_pos k)).mpr (hzs k))).mul_left B
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun i => ?_) hgeom
  have hrew : ‖c i * ∏ k, z k ^ i k‖ =
      ‖c i * ∏ k, (s k : ℂ) ^ i k‖ * ∏ k : Fin d, (‖z k‖ / s k) ^ i k := by
    rw [norm_mul, norm_mul, norm_prod, norm_prod, mul_assoc]
    congr 1
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [norm_pow, norm_pow, Complex.norm_real, Real.norm_of_nonneg (hs_pos k).le,
      ← mul_pow, mul_div_cancel₀ _ (hs_pos k).ne']
  rw [hrew]
  exact mul_le_mul_of_nonneg_right (hB_le i)
    (Finset.prod_nonneg fun k _ => pow_nonneg (div_nonneg (norm_nonneg _) (hs_pos k).le) _)

private lemma cauchy_est_multivar (d : ℕ) :
    ∀ (ρ : Fin d → ℝ) (f : (Fin d → ℂ) → ℂ) (c : (Fin d → ℕ) → ℂ) (M : ℝ),
      (∀ k, 0 < ρ k) →
      (∀ z : Fin d → ℂ, (∀ k, ‖z k‖ < ρ k) →
        HasSum (fun i : Fin d → ℕ => c i * ∏ k, z k ^ i k) (f z)) →
      (∀ z : Fin d → ℂ, (∀ k, ‖z k‖ < ρ k) → ‖f z‖ ≤ M) →
      ∀ i : Fin d → ℕ, ‖c i‖ * ∏ k, ρ k ^ i k ≤ M := by
  induction d with
  | zero =>
    intro ρ f c M _ hsum hbound i
    have h0 : HasSum (fun j : Fin 0 → ℕ => c j * ∏ k, (0 : Fin 0 → ℂ) k ^ j k) (f 0) :=
      hsum 0 (fun k => k.elim0)
    have heq : c i = f 0 := by
      have h1 := h0.unique (hasSum_fintype _)
      have huniq : ∀ j : Fin 0 → ℕ, j = i := fun j => funext fun k => k.elim0
      have hsum_eq : ∑ j : Fin 0 → ℕ, c j * ∏ k, (0 : Fin 0 → ℂ) k ^ j k = c i := by
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hne; exact absurd (huniq j) hne
        · intro h; exact absurd (Finset.mem_univ i) h
      rw [hsum_eq] at h1
      exact h1.symm
    rw [heq, Finset.univ_eq_empty, Finset.prod_empty, mul_one]
    exact hbound 0 (fun k => k.elim0)
  | succ d ih =>
    intro ρ f c M hρ hsum hbound i
    let e : (Fin (d + 1) → ℕ) ≃ ℕ × (Fin d → ℕ) :=
      { toFun := fun j => (j 0, fun k => j k.succ)
        invFun := fun p => Fin.cons p.1 p.2
        left_inv := fun j => by ext k; refine Fin.cases rfl (fun _ => rfl) k
        right_inv := fun ⟨_, _⟩ => Prod.ext rfl rfl }
    let a : ℕ → (Fin d → ℂ) → ℂ := fun m w =>
      ∑' j : Fin d → ℕ, c (Fin.cons m j) * ∏ k : Fin d, w k ^ j k
    have hsplit : ∀ (w : Fin d → ℂ), (∀ k, ‖w k‖ < ρ k.succ) →
        (∀ m : ℕ, HasSum (fun j : Fin d → ℕ => c (Fin.cons m j) * ∏ k : Fin d, w k ^ j k) (a m w)) ∧
        (∀ ζ : ℂ, ‖ζ‖ < ρ 0 → HasSum (fun m : ℕ => a m w * ζ ^ m) (f (Fin.cons ζ w))) := by
      intro w hw
      have hcons_norm : ∀ (ζ : ℂ), ‖ζ‖ < ρ 0 →
          ∀ k : Fin (d + 1), ‖(Fin.cons ζ w : Fin (d + 1) → ℂ) k‖ < ρ k := by
        intro ζ hζ k
        refine Fin.cases ?_ ?_ k
        · simpa using hζ
        · intro j; simpa using hw j
      have hcons_inj :
          Function.Injective (fun p : ℕ × (Fin d → ℕ) => (Fin.cons p.1 p.2 : Fin (d + 1) → ℕ)) := by
        intro p q h
        exact Prod.ext (by simpa using congrFun h 0)
          (funext fun k => by simpa using congrFun h k.succ)
      have habs_m : ∀ (ζ : ℂ), ‖ζ‖ < ρ 0 →
          Summable (fun p : ℕ × (Fin d → ℕ) =>
            c (Fin.cons p.1 p.2) * ζ ^ p.1 * ∏ k : Fin d, w k ^ p.2 k) := by
        intro ζ hζ
        have habs := abs_summable_of_polydisc (d + 1) ρ f c hρ hsum (Fin.cons ζ w)
          (hcons_norm ζ hζ)
        have hsum_norm : Summable (fun p : ℕ × (Fin d → ℕ) =>
            ‖c (Fin.cons p.1 p.2) * ζ ^ p.1 * ∏ k : Fin d, w k ^ p.2 k‖) := by
          refine (habs.comp_injective hcons_inj).congr fun p => ?_
          simp only [Function.comp_apply, Fin.prod_univ_succ,
            Fin.cons_zero, Fin.cons_succ, mul_assoc]
        exact hsum_norm.of_norm
      have hm_sum : ∀ m : ℕ,
          HasSum (fun j : Fin d → ℕ => c (Fin.cons m j) * ∏ k : Fin d, w k ^ j k) (a m w) := by
        intro m
        have hζ0 : ‖((ρ 0 / 2 : ℝ) : ℂ)‖ < ρ 0 := by
          rw [Complex.norm_real, Real.norm_of_nonneg (by linarith [hρ 0])]; linarith [hρ 0]
        have hpair := habs_m _ hζ0
        have hslice : Summable (fun j : Fin d → ℕ =>
            c (Fin.cons m j) * ((ρ 0 / 2 : ℝ) : ℂ) ^ m * ∏ k : Fin d, w k ^ j k) :=
          hpair.prod_factor m
        have hpow_ne : (((ρ 0 / 2 : ℝ) : ℂ) ^ m) ≠ 0 :=
          pow_ne_zero m (Complex.ofReal_ne_zero.mpr (by linarith [hρ 0]))
        have hslice' : Summable (fun j : Fin d → ℕ => c (Fin.cons m j) * ∏ k : Fin d, w k ^ j k) := by
          have := hslice.mul_right (((ρ 0 / 2 : ℝ) : ℂ) ^ m)⁻¹
          refine this.congr fun j => ?_
          rw [mul_right_comm (c (Fin.cons m j)), mul_assoc, mul_inv_cancel₀ hpow_ne, mul_one]
        exact hslice'.hasSum
      refine ⟨hm_sum, fun ζ hζ => ?_⟩
      have hpair := habs_m ζ hζ
      have htot : HasSum (fun p : ℕ × (Fin d → ℕ) =>
          c (Fin.cons p.1 p.2) * ζ ^ p.1 * ∏ k : Fin d, w k ^ p.2 k) (f (Fin.cons ζ w)) := by
        have hf0 := e.symm.hasSum_iff.mpr (hsum (Fin.cons ζ w) (hcons_norm ζ hζ))
        refine hf0.congr_fun fun p => ?_
        simp only [Function.comp_apply, e, Equiv.coe_fn_symm_mk, Fin.prod_univ_succ,
          Fin.cons_zero, Fin.cons_succ, mul_assoc]
      have hrow : ∀ m : ℕ,
          ∑' j : Fin d → ℕ, (c (Fin.cons m j) * ζ ^ m * ∏ k : Fin d, w k ^ j k) = a m w * ζ ^ m := by
        intro m
        have hrew : (fun j : Fin d → ℕ => c (Fin.cons m j) * ζ ^ m * ∏ k : Fin d, w k ^ j k) =
            fun j => (c (Fin.cons m j) * ∏ k : Fin d, w k ^ j k) * ζ ^ m := by
          funext j; ring
        rw [hrew, tsum_mul_right]
      have houter : HasSum (fun m : ℕ =>
          ∑' j : Fin d → ℕ, (c (Fin.cons m j) * ζ ^ m * ∏ k : Fin d, w k ^ j k))
          (f (Fin.cons ζ w)) :=
        htot.prod_fiberwise fun m => (hpair.prod_factor m).hasSum
      simpa only [hrow] using houter
    have ha_bound : ∀ (w : Fin d → ℂ), (∀ k, ‖w k‖ < ρ k.succ) →
        ‖a (i 0) w‖ ≤ M / ρ 0 ^ i 0 := by
      intro w hw
      have h1d := cauchy_est_1d (ρ 0) (hρ 0) (fun ζ => f (Fin.cons ζ w)) (fun m => a m w) M
        (hsplit w hw).2
        (fun ζ hζ => hbound (Fin.cons ζ w) (fun k => by
          refine Fin.cases ?_ ?_ k
          · simpa using hζ
          · intro j; simpa using hw j)) (i 0)
      exact (le_div_iff₀ (pow_pos (hρ 0) (i 0))).mpr h1d
    have hih := ih (fun k => ρ k.succ) (fun w => a (i 0) w)
      (fun j => c (Fin.cons (i 0) j)) (M / ρ 0 ^ i 0) (fun k => hρ k.succ)
      (fun w hw => (hsplit w hw).1 (i 0)) ha_bound (fun k => i k.succ)
    have hi_eq : Fin.cons (i 0) (fun k : Fin d => i k.succ) = i := by
      ext k; refine Fin.cases rfl (fun _ => rfl) k
    rw [hi_eq, le_div_iff₀ (pow_pos (hρ 0) (i 0))] at hih
    rw [Fin.prod_univ_succ]
    linarith

theorem OMA.solution : type_of% @OMA.S_mo_379251.main := by
  intro d ρ f c M hρ _ hsum hbound i
  have hmul := cauchy_est_multivar d ρ f c M hρ hsum hbound i
  have hprod_pos : 0 < ∏ k : Fin d, ρ k ^ i k :=
    Finset.prod_pos fun k _ => pow_pos (hρ k) (i k)
  have hle1 : ‖c i‖ ≤ (∏ k : Fin d, ρ k ^ i k)⁻¹ * M := by
    rw [inv_mul_eq_div, le_div_iff₀ hprod_pos]
    exact hmul
  have hM_nn : 0 ≤ M := le_trans (norm_nonneg (f 0)) (hbound 0 fun k => by simpa using hρ k)
  have h2pi_ge : (1 : ℝ) ≤ (2 * Real.pi) ^ d :=
    one_le_pow₀ (by linarith [Real.pi_gt_three])
  have hinv_nn : 0 ≤ (∏ k : Fin d, ρ k ^ i k)⁻¹ * M :=
    mul_nonneg (inv_nonneg.mpr hprod_pos.le) hM_nn
  calc ‖c i‖ ≤ 1 * ((∏ k : Fin d, ρ k ^ i k)⁻¹ * M) := by simpa using hle1
    _ ≤ (2 * Real.pi) ^ d * ((∏ k : Fin d, ρ k ^ i k)⁻¹ * M) :=
        mul_le_mul_of_nonneg_right h2pi_ge hinv_nn
    _ = (2 * Real.pi) ^ d * (∏ k : Fin d, ρ k ^ i k)⁻¹ * M := by ring
