import OMAStatements.S_mo_447066

/-!
# Proof of mo-447066

We prove that every `h : SchwartzMap ℝ ℂ` factors pointwise as `h x = f x * g x` with
`f, g : SchwartzMap ℝ ℂ`.

Given `h`, choose an increasing sequence `R : ℕ → ℝ` with `R 0 = 1`, `2 * R m ≤ R (m + 1)`,
and `‖iteratedFDeriv ℝ j h x‖ ≤ ((1 + x ^ 2) ^ (2 * m))⁻¹` whenever `m ≥ 1`, `j ≤ m`,
and `|x| ≥ R m`. Using a smooth cutoff `ψ : ℝ → [0, 1]` vanishing on `[-1, 1]` and equal
to `1` on `{|t| ≥ 2}`, define `s(x) = ∑' i, ψ(x / R (i + 1))` and
`u(x) = s(x) * Real.log (1 + x ^ 2)`. Then `u` has temperate growth, `g(x) = exp(-u(x))`
is Schwartz (since `s(x) ≥ m` for `|x| ≥ R (m + 1)`), and `f(x) = exp(u(x)) * h(x)` is
Schwartz (since `s(x) ≤ m` for `|x| < R (m + 1)` offsets `exp(u(x))` against the
`(1 + x ^ 2)^(-2m)` decay of `h` and its derivatives on `[R m, R (m + 1))`).
-/

namespace OMA.S_mo_447066.Proof

open Topology
open scoped ContDiff SchwartzMap

private lemma hasTemperateGrowth_deriv {f : ℝ → ℝ} (hf : f.HasTemperateGrowth) :
    (deriv f).HasTemperateGrowth := by
  have hfderiv : (fderiv ℝ f).HasTemperateGrowth := by
    refine ⟨hf.1.fderiv_right (by simp), fun n => ?_⟩
    obtain ⟨k, C, hC⟩ := hf.2 (n + 1)
    refine ⟨k, C, fun x => ?_⟩
    rw [norm_iteratedFDeriv_fderiv]
    exact hC x
  have hcomp : ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)) ∘ fderiv ℝ f).HasTemperateGrowth :=
    (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).hasTemperateGrowth.comp hfderiv
  have h_eq : deriv f = (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)) ∘ fderiv ℝ f := by
    ext x
    exact (fderiv_apply_one_eq_deriv).symm
  rwa [h_eq]

private lemma hasTemperateGrowth_exp_iteratedDeriv {w : ℝ → ℝ} (hw : w.HasTemperateGrowth) :
    ∀ n : ℕ, ∃ P : ℝ → ℝ, P.HasTemperateGrowth ∧
      ∀ x : ℝ, iteratedDeriv n (fun y => Real.exp (w y)) x = P x * Real.exp (w x)
  | 0 => ⟨fun _ => 1, Function.HasTemperateGrowth.const 1, fun x => by simp⟩
  | n + 1 => by
    obtain ⟨P, hP, hPn⟩ := hasTemperateGrowth_exp_iteratedDeriv hw n
    refine ⟨deriv P + P * deriv w,
      (hasTemperateGrowth_deriv hP).add (hP.mul (hasTemperateGrowth_deriv hw)), fun x => ?_⟩
    rw [iteratedDeriv_succ, show iteratedDeriv n (fun y => Real.exp (w y)) =
        fun y => P y * Real.exp (w y) from funext hPn]
    have hPd : DifferentiableAt ℝ P x :=
      ((hP.1.of_le (by simp)).differentiable one_ne_zero).differentiableAt
    have hwd : DifferentiableAt ℝ w x :=
      ((hw.1.of_le (by simp)).differentiable one_ne_zero).differentiableAt
    have hexp : DifferentiableAt ℝ (fun y => Real.exp (w y)) x :=
      Real.differentiableAt_exp.comp x hwd
    rw [deriv_fun_mul hPd hexp, deriv_exp hwd]
    dsimp only [Pi.add_apply, Pi.mul_apply]
    ring

private lemma hasTemperateGrowth_log_one_add_sq :
    (fun x : ℝ => Real.log (1 + x ^ 2)).HasTemperateGrowth := by
  let L : ℝ → ℝ := fun x => Real.log (1 + x ^ 2)
  have hderiv : ∀ x : ℝ, HasDerivAt L ((2 * x) * (1 + ‖x‖ ^ 2) ^ (-1 : ℝ)) x := by
    intro x
    have h1 : HasDerivAt (fun y : ℝ => 1 + y ^ 2) (2 * x) x := by
      have hp := (hasDerivAt_id x).pow 2
      simpa using hp.const_add (1 : ℝ)
    have hpos : (1 + x ^ 2 : ℝ) ≠ 0 := by positivity
    have hlog := h1.log hpos
    refine hlog.congr_deriv ?_
    rw [Real.norm_eq_abs, sq_abs, Real.rpow_neg (by positivity), Real.rpow_one, div_eq_mul_inv]
  have hL_diff : Differentiable ℝ L := fun x => (hderiv x).differentiableAt
  let m : ℝ →L[ℝ] (ℝ →L[ℝ] ℝ) :=
    { toFun := fun a => a • ContinuousLinearMap.id ℝ ℝ
      map_add' := fun a b => by ext; simp
      map_smul' := fun c a => by ext; simp
      cont := continuous_id.smul continuous_const }
  have hfderiv_eq : fderiv ℝ L =
      fun x => m ((2 * x) * (1 + ‖x‖ ^ 2) ^ (-1 : ℝ)) := by
    ext x
    rw [(hderiv x).hasFDerivAt.fderiv]
    simp [m]
  have h_fderiv_tg : (fderiv ℝ L).HasTemperateGrowth := by
    rw [hfderiv_eq]
    have hpoly : (fun x : ℝ => (2 : ℝ) * x).HasTemperateGrowth :=
      ((Function.HasTemperateGrowth.const 2).mul Function.HasTemperateGrowth.id)
    have hinv : (fun x : ℝ => (1 + ‖x‖ ^ 2) ^ (-1 : ℝ)).HasTemperateGrowth :=
      Function.hasTemperateGrowth_one_add_norm_sq_rpow ℝ (-1)
    exact m.hasTemperateGrowth.comp (hpoly.mul hinv)
  refine Function.HasTemperateGrowth.of_fderiv h_fderiv_tg hL_diff (k := 2) (C := 1) (fun x => ?_)
  have hpos : 0 < 1 + x ^ 2 := by positivity
  have hge1 : 1 ≤ 1 + x ^ 2 := by linarith [sq_nonneg x]
  have hnn : 0 ≤ Real.log (1 + x ^ 2) := Real.log_nonneg hge1
  have hle : Real.log (1 + x ^ 2) ≤ (1 + x ^ 2) - 1 := Real.log_le_sub_one_of_pos hpos
  rw [Real.norm_of_nonneg hnn, Real.norm_eq_abs, one_mul]
  nlinarith [sq_abs x, abs_nonneg x]

private lemma choose_radii (h : SchwartzMap ℝ ℂ) :
    ∃ R : ℕ → ℝ, R 0 = 1 ∧ (∀ m : ℕ, 2 * R m ≤ R (m + 1)) ∧
      (∀ m : ℕ, 1 ≤ m → ∀ j : ℕ, j ≤ m → ∀ x : ℝ, R m ≤ |x| →
        ‖iteratedFDeriv ℝ j h x‖ ≤ ((1 + x ^ 2) ^ (2 * m))⁻¹) := by
  have hstep : ∀ m : ℕ, ∃ B : ℝ, 1 ≤ B ∧ ∀ j : ℕ, j ≤ m + 1 → ∀ x : ℝ, B ≤ |x| →
      ‖iteratedFDeriv ℝ j h x‖ ≤ ((1 + x ^ 2) ^ (2 * (m + 1)))⁻¹ := by
    intro m
    let k := 4 * (m + 1) + 1
    have hex : ∀ j : ℕ, ∃ C : ℝ, 0 ≤ C ∧
        ∀ x : ℝ, ‖x‖ ^ k * ‖iteratedFDeriv ℝ j h x‖ ≤ C := by
      intro j
      obtain ⟨C, hCpos, hC⟩ := h.decay k j
      exact ⟨C, le_of_lt hCpos, hC⟩
    choose C hCnn hC using hex
    let M : ℝ := ∑ j ∈ Finset.range (m + 2), C j
    have hMnn : 0 ≤ M := Finset.sum_nonneg (fun j _ => hCnn j)
    let B : ℝ := max 1 (2 ^ (2 * (m + 1)) * M)
    refine ⟨B, le_max_left _ _, fun j hj x hx => ?_⟩
    have hx1 : 1 ≤ |x| := (le_max_left _ _).trans hx
    have hx_pos : 0 < |x| := by linarith
    have hx_bound : 2 ^ (2 * (m + 1)) * M ≤ |x| := (le_max_right _ _).trans hx
    have hj_mem : j ∈ Finset.range (m + 2) := Finset.mem_range.mpr (by omega)
    have hCj_le_M : C j ≤ M :=
      Finset.single_le_sum (fun i _ => hCnn i) hj_mem
    have h_dec : |x| ^ k * ‖iteratedFDeriv ℝ j h x‖ ≤ M := by
      simpa only [Real.norm_eq_abs] using (hC j x).trans hCj_le_M
    have h_poly : (1 + x ^ 2) ^ (2 * (m + 1)) ≤ 2 ^ (2 * (m + 1)) * |x| ^ (4 * (m + 1)) := by
      have h1x : 1 + x ^ 2 ≤ 2 * x ^ 2 := by
        have : 1 ≤ x ^ 2 := by rw [← sq_abs]; nlinarith
        linarith
      calc
        (1 + x ^ 2) ^ (2 * (m + 1)) ≤ (2 * x ^ 2) ^ (2 * (m + 1)) :=
          pow_le_pow_left₀ (by positivity) h1x _
        _ = 2 ^ (2 * (m + 1)) * (|x| ^ 2) ^ (2 * (m + 1)) := by
          rw [mul_pow, sq_abs]
        _ = 2 ^ (2 * (m + 1)) * |x| ^ (4 * (m + 1)) := by
          rw [← pow_mul]; ring_nf
    have hpos_pow : 0 < (1 + x ^ 2) ^ (2 * (m + 1)) := by positivity
    rw [inv_eq_one_div, le_div_iff₀ hpos_pow]
    calc
      ‖iteratedFDeriv ℝ j h x‖ * (1 + x ^ 2) ^ (2 * (m + 1))
          ≤ ‖iteratedFDeriv ℝ j h x‖ * (2 ^ (2 * (m + 1)) * |x| ^ (4 * (m + 1))) := by
            gcongr
      _ = (2 ^ (2 * (m + 1)) * (|x| ^ (4 * (m + 1)) * ‖iteratedFDeriv ℝ j h x‖)) := by ring
      _ ≤ (2 ^ (2 * (m + 1)) * (M / |x|)) := by
            gcongr
            rw [le_div_iff₀ hx_pos]
            have hpow_k : |x| ^ (4 * (m + 1)) * |x| = |x| ^ k := by
              change |x| ^ (4 * (m + 1)) * |x| = |x| ^ (4 * (m + 1) + 1)
              rw [pow_succ]
            calc
              |x| ^ (4 * (m + 1)) * ‖iteratedFDeriv ℝ j h x‖ * |x|
                  = (|x| ^ (4 * (m + 1)) * |x|) * ‖iteratedFDeriv ℝ j h x‖ := by ring
              _ = |x| ^ k * ‖iteratedFDeriv ℝ j h x‖ := by rw [hpow_k]
              _ ≤ M := h_dec
      _ = (2 ^ (2 * (m + 1)) * M) / |x| := by ring
      _ ≤ |x| / |x| := by gcongr
      _ = 1 := div_self (ne_of_gt hx_pos)
  choose B hB1 hB using hstep
  let R : ℕ → ℝ := Nat.rec 1 (fun m prev => max (2 * prev) (B m))
  refine ⟨R, rfl, fun m => le_max_left _ _, fun m hm j hj x hx => ?_⟩
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0) with ⟨k, rfl⟩
  exact hB k j hj x ((le_max_right (2 * R k) (B k)).trans hx)

private lemma radii_pow_le {R : ℕ → ℝ} (hR0 : R 0 = 1) (hRstep : ∀ m, 2 * R m ≤ R (m + 1)) :
    ∀ m : ℕ, (2 : ℝ) ^ m ≤ R m := by
  intro m
  induction m with
  | zero => rw [pow_zero, hR0]
  | succ m ih =>
    calc
      (2 : ℝ) ^ (m + 1) = 2 * (2 : ℝ) ^ m := by ring
      _ ≤ 2 * R m := by gcongr
      _ ≤ R (m + 1) := hRstep m

private lemma radii_mono {R : ℕ → ℝ} (hR0 : R 0 = 1) (hRstep : ∀ m, 2 * R m ≤ R (m + 1)) :
    Monotone R := by
  have hpos : ∀ m : ℕ, 0 ≤ R m := fun m =>
    le_trans (by positivity) (radii_pow_le hR0 hRstep m)
  refine monotone_nat_of_le_succ (fun m => ?_)
  linarith [hpos m, hRstep m]

private lemma one_add_abs_le (x : ℝ) : 1 + |x| ≤ 2 * (1 + x ^ 2) := by
  nlinarith [sq_abs x, sq_nonneg (|x| - 1)]

private lemma pow_one_add_abs_le (p : ℕ) (x : ℝ) :
    (1 + |x|) ^ p ≤ 2 ^ p * (1 + x ^ 2) ^ p := by
  calc
    (1 + |x|) ^ p ≤ (2 * (1 + x ^ 2)) ^ p :=
      pow_le_pow_left₀ (by positivity) (one_add_abs_le x) p
    _ = 2 ^ p * (1 + x ^ 2) ^ p := mul_pow _ _ _

theorem prove_main (h : SchwartzMap ℝ ℂ) :
    ∃ f g : SchwartzMap ℝ ℂ, ∀ x : ℝ, f x * g x = h x := by
  obtain ⟨R, hR0, hRstep, hRdec⟩ := choose_radii h
  have hRpow : ∀ m : ℕ, (2 : ℝ) ^ m ≤ R m := radii_pow_le hR0 hRstep
  have hRmono : Monotone R := radii_mono hR0 hRstep
  have hRge1 : ∀ m : ℕ, 1 ≤ R m := fun m => by
    have : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
    linarith [hRpow m]
  let b : ContDiffBump (0 : ℝ) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  let ψ : ℝ → ℝ := fun t => 1 - b t
  have hψ_smooth : ContDiff ℝ ∞ ψ := contDiff_const.sub b.contDiff
  have hψ_tg : ψ.HasTemperateGrowth :=
    (Function.HasTemperateGrowth.const 1).sub (b.hasCompactSupport.hasTemperateGrowth b.contDiff)
  have hψ_nonneg : ∀ t : ℝ, 0 ≤ ψ t := fun t => by
    dsimp only [ψ]; linarith [b.le_one (x := t)]
  have hψ_le_one : ∀ t : ℝ, ψ t ≤ 1 := fun t => by
    dsimp only [ψ]; linarith [b.nonneg (x := t)]
  have hψ_zero : ∀ t : ℝ, |t| ≤ 1 → ψ t = 0 := fun t ht => by
    have hmem : t ∈ Metric.closedBall (0 : ℝ) 1 := by simpa [Real.dist_eq] using ht
    dsimp only [ψ]
    rw [b.one_of_mem_closedBall hmem, sub_self]
  have hψ_one : ∀ t : ℝ, 2 ≤ |t| → ψ t = 1 := fun t ht => by
    have hdist : b.rOut ≤ dist t 0 := by simpa [b, Real.dist_eq] using ht
    dsimp only [ψ]
    rw [b.zero_of_le_dist hdist, sub_zero]
  have hψ_deriv_bd : ∀ n : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ t : ℝ, ‖iteratedFDeriv ℝ n ψ t‖ ≤ B := by
    intro n
    rcases n with _ | n
    · refine ⟨1, zero_le_one, fun t => ?_⟩
      rw [norm_iteratedFDeriv_zero, Real.norm_of_nonneg (hψ_nonneg t)]
      exact hψ_le_one t
    · have hb_tg := b.hasCompactSupport.hasTemperateGrowth b.contDiff
      have hb_bd : ∃ B : ℝ, 0 ≤ B ∧ ∀ t : ℝ, ‖iteratedFDeriv ℝ (n + 1) b t‖ ≤ B := by
        let gnorm : ℝ → ℝ := fun t => ‖iteratedFDeriv ℝ (n + 1) b t‖
        have hcont : Continuous gnorm := (b.contDiff.continuous_iteratedFDeriv (mod_cast le_top)).norm
        have hsupp : HasCompactSupport gnorm := (b.hasCompactSupport.iteratedFDeriv _).norm
        obtain ⟨t0, ht0⟩ := hcont.exists_forall_ge_of_hasCompactSupport hsupp
        exact ⟨gnorm t0, norm_nonneg _, fun t => ht0 t⟩
      obtain ⟨B, hB0, hB⟩ := hb_bd
      refine ⟨B, hB0, fun t => ?_⟩
      have hψ_eq : iteratedFDeriv ℝ (n + 1) ψ t = - iteratedFDeriv ℝ (n + 1) b t := by
        have h1 : iteratedFDeriv ℝ (n + 1) (fun _ : ℝ => (1 : ℝ)) t = 0 := by
          rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero n)]
          rfl
        have hsub := iteratedFDeriv_sub_apply (f := fun _ : ℝ => (1 : ℝ)) (g := fun y : ℝ => b y)
          (i := n + 1) (x := t) (contDiff_const.contDiffAt) (b.contDiff.contDiffAt)
        change iteratedFDeriv ℝ (n + 1) ((fun _ : ℝ => (1 : ℝ)) - fun y : ℝ => b y) t = _
        rw [hsub, h1, zero_sub]
      rw [hψ_eq, norm_neg]
      exact hB t
  let φ (i : ℕ) (x : ℝ) : ℝ := ψ (x / R (i + 1))
  have hφ_smooth : ∀ i : ℕ, ContDiff ℝ ∞ (φ i) := fun i =>
    hψ_smooth.comp (contDiff_id.div_const (R (i + 1)))
  have hφ_zero_of_lt : ∀ i : ℕ, ∀ x : ℝ, |x| < R (i + 1) → φ i x = 0 := by
    intro i x hx
    apply hψ_zero
    have hRpos : 0 < R (i + 1) := by linarith [hRge1 (i + 1)]
    rw [abs_div, abs_of_pos hRpos, div_le_one hRpos]
    exact le_of_lt hx
  let s : ℝ → ℝ := fun x => ∑' i : ℕ, φ i x
  have hs_loc : ∀ M : ℕ, ∀ x : ℝ, |x| < R (M + 1) →
      s x = ∑ i ∈ Finset.range M, φ i x := by
    intro M x hx
    apply tsum_eq_sum
    intro i hi
    rw [Finset.mem_range, not_lt] at hi
    exact hφ_zero_of_lt i x (lt_of_lt_of_le hx (hRmono (by omega)))
  have h_exists_M : ∀ x : ℝ, ∃ M : ℕ, |x| < R (M + 1) := by
    intro x
    obtain ⟨M, hM⟩ := exists_nat_gt |x|
    have h2 : ((M + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (M + 1) := by
      have : ∀ k : ℕ, (k : ℝ) ≤ (2 : ℝ) ^ k := fun k => by
        induction k with
        | zero => simp
        | succ k ih =>
          have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
          push_cast
          rw [pow_succ]
          linarith
      exact this (M + 1)
    push_cast at h2
    exact ⟨M, lt_of_lt_of_le (by linarith) (h2.trans (hRpow (M + 1)))⟩
  have hs_smooth : ContDiff ℝ ∞ s := by
    rw [contDiff_iff_contDiffAt]
    intro x
    obtain ⟨M, hM⟩ := h_exists_M x
    have hball : Metric.ball (0 : ℝ) (R (M + 1)) ∈ 𝓝 x :=
      Metric.isOpen_ball.mem_nhds (Metric.mem_ball.mpr (by simpa [Real.dist_eq] using hM))
    have hev : s =ᶠ[𝓝 x] fun y => ∑ i ∈ Finset.range M, φ i y := by
      filter_upwards [hball] with y hy
      exact hs_loc M y (by simpa [Real.dist_eq] using Metric.mem_ball.mp hy)
    have hsum_cd : ContDiff ℝ ∞ (fun y => ∑ i ∈ Finset.range M, φ i y) :=
      ContDiff.sum (fun i _ => hφ_smooth i)
    exact hsum_cd.contDiffAt.congr_of_eventuallyEq hev
  have hs_tg : s.HasTemperateGrowth := by
    refine ⟨hs_smooth, fun n => ?_⟩
    obtain ⟨B, hB0, hB⟩ := hψ_deriv_bd n
    refine ⟨1, B, fun x => ?_⟩
    classical
    let M : ℕ := Nat.find (h_exists_M x)
    have hM : |x| < R (M + 1) := Nat.find_spec (h_exists_M x)
    have hball : Metric.ball (0 : ℝ) (R (M + 1)) ∈ 𝓝 x :=
      Metric.isOpen_ball.mem_nhds (Metric.mem_ball.mpr (by simpa [Real.dist_eq] using hM))
    have hev : s =ᶠ[𝓝 x] fun y => ∑ i ∈ Finset.range M, φ i y := by
      filter_upwards [hball] with y hy
      exact hs_loc M y (by simpa [Real.dist_eq] using Metric.mem_ball.mp hy)
    have hderiv_eq : iteratedFDeriv ℝ n s x =
        ∑ i ∈ Finset.range M, iteratedFDeriv ℝ n (φ i) x := by
      rw [(hev.iteratedFDeriv ℝ n).eq_of_nhds]
      exact iteratedFDeriv_fun_sum_apply (fun i _ =>
        ((hφ_smooth i).of_le (mod_cast le_top)).contDiffAt)
    have hφ_bd : ∀ i : ℕ, ‖iteratedFDeriv ℝ n (φ i) x‖ ≤ B := by
      intro i
      let L : ℝ →L[ℝ] ℝ := (R (i + 1))⁻¹ • ContinuousLinearMap.id ℝ ℝ
      have hcomp_eq : φ i = ψ ∘ L := by
        ext y
        simp only [φ, Function.comp_apply, L, smul_apply,
          ContinuousLinearMap.id_apply, smul_eq_mul, div_eq_mul_inv, mul_comm]
      rw [hcomp_eq, L.iteratedFDeriv_comp_right hψ_smooth x (mod_cast le_top)]
      have hL_norm : ‖L‖ ≤ 1 := by
        dsimp only [L]
        rw [norm_smul, ContinuousLinearMap.norm_id, mul_one, Real.norm_eq_abs, abs_inv]
        have hR1 : 1 ≤ R (i + 1) := hRge1 (i + 1)
        rw [abs_of_pos (by linarith), inv_le_one_iff₀]
        right; exact hR1
      calc
        ‖(iteratedFDeriv ℝ n ψ (L x)).compContinuousLinearMap (fun _ => L)‖
            ≤ ‖iteratedFDeriv ℝ n ψ (L x)‖ * ∏ _ : Fin n, ‖L‖ :=
              ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
        _ ≤ B * ∏ _ : Fin n, (1 : ℝ) := by
            refine mul_le_mul (hB (L x))
              (Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun _ _ => hL_norm))
              (Finset.prod_nonneg (fun _ _ => norm_nonneg _)) hB0
        _ = B := by simp
    have hM_le : (M : ℝ) ≤ 1 + ‖x‖ := by
      rcases Nat.eq_zero_or_pos M with hM0 | hMpos
      · rw [hM0, Nat.cast_zero]; positivity
      · have hprev : ¬ (|x| < R ((M - 1) + 1)) := Nat.find_min (h_exists_M x) (by omega)
        rw [not_lt, Nat.sub_add_cancel hMpos] at hprev
        have h2M : (M : ℝ) ≤ (2 : ℝ) ^ M := by
          have hpow_nat : ∀ k : ℕ, (k : ℝ) ≤ (2 : ℝ) ^ k := fun k => by
            induction k with
            | zero => simp
            | succ k ih =>
              have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
              push_cast
              rw [pow_succ]
              linarith
          exact hpow_nat M
        have hMR : (M : ℝ) ≤ R M := h2M.trans (hRpow M)
        rw [Real.norm_eq_abs]
        linarith
    calc
      ‖iteratedFDeriv ℝ n s x‖ = ‖∑ i ∈ Finset.range M, iteratedFDeriv ℝ n (φ i) x‖ := by
          rw [hderiv_eq]
      _ ≤ ∑ i ∈ Finset.range M, ‖iteratedFDeriv ℝ n (φ i) x‖ := norm_sum_le _ _
      _ ≤ ∑ _ ∈ Finset.range M, B := Finset.sum_le_sum (fun i _ => hφ_bd i)
      _ = (M : ℝ) * B := by simp [nsmul_eq_mul]
      _ ≤ (1 + ‖x‖) * B := by gcongr
      _ = B * (1 + ‖x‖) ^ 1 := by ring
  have hs_le_on_lt : ∀ m : ℕ, ∀ x : ℝ, |x| < R (m + 1) → s x ≤ m := by
    intro m x hx
    rw [hs_loc m x hx]
    calc
      ∑ i ∈ Finset.range m, φ i x ≤ ∑ _ ∈ Finset.range m, (1 : ℝ) :=
        Finset.sum_le_sum (fun i _ => hψ_le_one _)
      _ = m := by simp
  have hs_ge_on_ge : ∀ m : ℕ, ∀ x : ℝ, R (m + 1) ≤ |x| → (m : ℝ) ≤ s x := by
    intro m x hx
    have hsum_le : ∑ i ∈ Finset.range m, φ i x ≤ s x := by
      obtain ⟨M, hM⟩ := h_exists_M x
      have hm_le_M : m ≤ M := by
        by_contra hlt
        rw [not_le] at hlt
        have : R (M + 1) ≤ R (m + 1) := hRmono (by omega)
        linarith
      rw [hs_loc M x hM]
      refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hm_le_M) ?_
      intro i _ _
      exact hψ_nonneg _
    have h_eq1 : ∑ i ∈ Finset.range m, φ i x = m := by
      have hterm : ∀ i ∈ Finset.range m, φ i x = 1 := by
        intro i hi
        rw [Finset.mem_range] at hi
        apply hψ_one
        have hRpos : 0 < R (i + 1) := by linarith [hRge1 (i + 1)]
        rw [abs_div, abs_of_pos hRpos, le_div_iff₀ hRpos]
        have h2R : 2 * R (i + 1) ≤ R (m + 1) := by
          have : R (i + 2) ≤ R (m + 1) := hRmono (by omega)
          linarith [hRstep (i + 1)]
        linarith
      rw [Finset.sum_congr rfl hterm]
      simp
    linarith
  let u : ℝ → ℝ := fun x => s x * Real.log (1 + x ^ 2)
  have hu_tg : u.HasTemperateGrowth := hs_tg.mul hasTemperateGrowth_log_one_add_sq
  have hexp_neg_u_bound : ∀ m : ℕ, ∀ x : ℝ, R (m + 1) ≤ |x| →
      Real.exp (-u x) ≤ ((1 + x ^ 2) ^ m)⁻¹ := by
    intro m x hx
    have h1x : 1 ≤ 1 + x ^ 2 := by linarith [sq_nonneg x]
    have hlog_nn : 0 ≤ Real.log (1 + x ^ 2) := Real.log_nonneg h1x
    have hm_le : (m : ℝ) * Real.log (1 + x ^ 2) ≤ u x := by
      dsimp only [u]
      exact mul_le_mul_of_nonneg_right (hs_ge_on_ge m x hx) hlog_nn
    calc
      Real.exp (-u x) ≤ Real.exp (-((m : ℝ) * Real.log (1 + x ^ 2))) :=
        Real.exp_le_exp.mpr (by linarith)
      _ = (Real.exp ((m : ℝ) * Real.log (1 + x ^ 2)))⁻¹ := Real.exp_neg _
      _ = ((1 + x ^ 2) ^ m)⁻¹ := by
        rw [Real.exp_nat_mul, Real.exp_log (by linarith)]
  have hexp_u_bound : ∀ m : ℕ, ∀ x : ℝ, |x| < R (m + 1) →
      Real.exp (u x) ≤ (1 + x ^ 2) ^ m := by
    intro m x hx
    have h1x : 1 ≤ 1 + x ^ 2 := by linarith [sq_nonneg x]
    have hlog_nn : 0 ≤ Real.log (1 + x ^ 2) := Real.log_nonneg h1x
    have hu_le : u x ≤ (m : ℝ) * Real.log (1 + x ^ 2) := by
      dsimp only [u]
      exact mul_le_mul_of_nonneg_right (hs_le_on_lt m x hx) hlog_nn
    calc
      Real.exp (u x) ≤ Real.exp ((m : ℝ) * Real.log (1 + x ^ 2)) :=
        Real.exp_le_exp.mpr hu_le
      _ = (1 + x ^ 2) ^ m := by rw [Real.exp_nat_mul, Real.exp_log (by linarith)]
  let gRealFun : ℝ → ℝ := fun x => Real.exp (-u x)
  have hgReal_smooth : ContDiff ℝ ∞ gRealFun := Real.contDiff_exp.comp hu_tg.1.neg
  have hgReal_decay : ∀ k n : ℕ, ∃ C : ℝ, ∀ x : ℝ, ‖x‖ ^ k * ‖iteratedFDeriv ℝ n gRealFun x‖ ≤ C := by
    intro k n
    obtain ⟨P, hP, hPn⟩ := hasTemperateGrowth_exp_iteratedDeriv hu_tg.neg n
    obtain ⟨M, C0, hC0nn, hPbd⟩ := hP.norm_iteratedFDeriv_le_uniform 0
    have hP_le : ∀ x : ℝ, ‖P x‖ ≤ C0 * (1 + |x|) ^ M := by
      intro x
      simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hPbd 0 le_rfl x
    let p : ℕ := k + M
    have hcont : Continuous (fun x : ℝ => ‖x‖ ^ k * ‖iteratedFDeriv ℝ n gRealFun x‖) :=
      (continuous_norm.pow k).mul ((hgReal_smooth.continuous_iteratedFDeriv (mod_cast le_top)).norm)
    obtain ⟨C1, hC1⟩ := (isCompact_Icc (a := -R (p + 1)) (b := R (p + 1))).bddAbove_image
      hcont.continuousOn
    refine ⟨max C1 (C0 * 2 ^ p), fun x => ?_⟩
    by_cases hsmall : |x| < R (p + 1)
    · refine le_trans ?_ (le_max_left _ _)
      apply hC1
      refine ⟨x, ?_, rfl⟩
      rw [Set.mem_Icc, ← abs_le]
      exact le_of_lt hsmall
    · rw [not_lt] at hsmall
      refine le_trans ?_ (le_max_right _ _)
      rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
      change ‖x‖ ^ k * ‖iteratedDeriv n (fun y => Real.exp ((-u) y)) x‖ ≤ _
      rw [hPn x, norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
      have hx_le : ‖x‖ ^ k ≤ (1 + |x|) ^ k := by
        rw [Real.norm_eq_abs]
        gcongr
        linarith [abs_nonneg x]
      have h1x_pos : 0 < (1 + x ^ 2) ^ p := by positivity
      calc
        ‖x‖ ^ k * (‖P x‖ * Real.exp (-u x))
            ≤ (1 + |x|) ^ k * ((C0 * (1 + |x|) ^ M) * ((1 + x ^ 2) ^ p)⁻¹) := by
              gcongr
              · exact hP_le x
              · exact hexp_neg_u_bound p x hsmall
        _ = C0 * ((1 + |x|) ^ p * ((1 + x ^ 2) ^ p)⁻¹) := by
              rw [show p = k + M from rfl, pow_add]; ring
        _ ≤ C0 * ((2 ^ p * (1 + x ^ 2) ^ p) * ((1 + x ^ 2) ^ p)⁻¹) := by
              gcongr
              exact pow_one_add_abs_le p x
        _ = C0 * 2 ^ p := by
              rw [mul_assoc, mul_inv_cancel₀ (ne_of_gt h1x_pos), mul_one]
  let gReal : SchwartzMap ℝ ℝ := ⟨gRealFun, hgReal_smooth, hgReal_decay⟩
  let g : SchwartzMap ℝ ℂ := gReal.postcompCLM Complex.ofRealCLM
  let fFun : ℝ → ℂ := fun x => (Real.exp (u x) : ℂ) * h x
  have hf_exp_smooth : ContDiff ℝ ∞ (fun x : ℝ => (Real.exp (u x) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (Real.contDiff_exp.comp hu_tg.1)
  have hf_smooth : ContDiff ℝ ∞ fFun := hf_exp_smooth.mul (h.smooth ⊤)
  have hf_decay : ∀ k n : ℕ, ∃ C : ℝ, ∀ x : ℝ, ‖x‖ ^ k * ‖iteratedFDeriv ℝ n fFun x‖ ≤ C := by
    intro k n
    have hP_all : ∀ i ∈ Finset.range (n + 1), ∃ M C : ℕ × ℝ,
        0 ≤ C.2 ∧ (∀ x : ℝ, ‖iteratedFDeriv ℝ i (fun y => Real.exp (u y)) x‖ ≤
          C.2 * (1 + |x|) ^ M.1 * Real.exp (u x)) := by
      intro i _
      obtain ⟨P, hP, hPi⟩ := hasTemperateGrowth_exp_iteratedDeriv hu_tg i
      obtain ⟨M, C0, hC0nn, hPbd⟩ := hP.norm_iteratedFDeriv_le_uniform 0
      refine ⟨(M, 0), (0, C0), hC0nn, fun x => ?_⟩
      rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
      change ‖iteratedDeriv i (fun y => Real.exp (u y)) x‖ ≤ _
      rw [hPi x, norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
      have hP_le : ‖P x‖ ≤ C0 * (1 + |x|) ^ M := by
        simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hPbd 0 le_rfl x
      exact mul_le_mul_of_nonneg_right hP_le (Real.exp_pos _).le
    have h_uni : ∃ M0 : ℕ, ∃ C0 : ℝ, 0 ≤ C0 ∧ ∀ i ∈ Finset.range (n + 1), ∀ x : ℝ,
        (n.choose i : ℝ) * ‖iteratedFDeriv ℝ i (fun y => Real.exp (u y)) x‖ ≤
          C0 * (1 + |x|) ^ M0 * Real.exp (u x) := by
      choose Mf Cf hCfnn hPbd using hP_all
      let M0 : ℕ := (Finset.range (n + 1)).sup (fun i => if hi : i ∈ Finset.range (n + 1) then (Mf i hi).1 else 0)
      let C0 : ℝ := ∑ i ∈ Finset.range (n + 1), if hi : i ∈ Finset.range (n + 1) then
        (n.choose i : ℝ) * (Cf i hi).2 else 0
      have hC0_nn : 0 ≤ C0 := Finset.sum_nonneg (fun j hj => by
        simp only [dif_pos hj]
        exact mul_nonneg (Nat.cast_nonneg _) (hCfnn j hj))
      refine ⟨M0, C0, hC0_nn, fun i hi x => ?_⟩
      have hMi : (Mf i hi).1 ≤ M0 := by
        simpa only [dif_pos hi] using Finset.le_sup (f := fun j => if hj : j ∈ Finset.range (n + 1) then (Mf j hj).1 else 0) hi
      have hCi : (n.choose i : ℝ) * (Cf i hi).2 ≤ C0 := by
        simpa only [dif_pos hi] using Finset.single_le_sum
          (f := fun j => if hj : j ∈ Finset.range (n + 1) then (n.choose j : ℝ) * (Cf j hj).2 else 0)
          (fun j hj => by simp only [dif_pos hj]; exact mul_nonneg (Nat.cast_nonneg _) (hCfnn j hj)) hi
      have hpow_le : (1 + |x|) ^ (Mf i hi).1 ≤ (1 + |x|) ^ M0 :=
        pow_le_pow_right₀ (by linarith [abs_nonneg x]) hMi
      calc
        (n.choose i : ℝ) * ‖iteratedFDeriv ℝ i (fun y => Real.exp (u y)) x‖
            ≤ (n.choose i : ℝ) * ((Cf i hi).2 * (1 + |x|) ^ (Mf i hi).1 * Real.exp (u x)) := by
              gcongr; exact hPbd i hi x
        _ = ((n.choose i : ℝ) * (Cf i hi).2) * (1 + |x|) ^ (Mf i hi).1 * Real.exp (u x) := by ring
        _ ≤ C0 * (1 + |x|) ^ M0 * Real.exp (u x) := by
            have h1x_nn : 0 ≤ (1 + |x|) ^ (Mf i hi).1 := by positivity
            have hexp_nn : 0 ≤ Real.exp (u x) := (Real.exp_pos _).le
            exact mul_le_mul_of_nonneg_right (mul_le_mul hCi hpow_le h1x_nn hC0_nn) hexp_nn
    obtain ⟨M0, C0, hC0nn, h_uni_bd⟩ := h_uni
    let p : ℕ := k + M0
    let K : ℕ := max (p + 1) (max n 1)
    have hcont : Continuous (fun x : ℝ => ‖x‖ ^ k * ‖iteratedFDeriv ℝ n fFun x‖) :=
      (continuous_norm.pow k).mul ((hf_smooth.continuous_iteratedFDeriv (mod_cast le_top)).norm)
    obtain ⟨C1, hC1⟩ := (isCompact_Icc (a := -R K) (b := R K)).bddAbove_image
      hcont.continuousOn
    let Ctail : ℝ := (n + 1 : ℝ) * C0 * 2 ^ p
    refine ⟨max C1 Ctail, fun x => ?_⟩
    by_cases hsmall : |x| < R K
    · refine le_trans ?_ (le_max_left _ _)
      apply hC1
      refine ⟨x, ?_, rfl⟩
      rw [Set.mem_Icc, ← abs_le]
      exact le_of_lt hsmall
    · rw [not_lt] at hsmall
      refine le_trans ?_ (le_max_right _ _)
      have h_find_m : ∃ m : ℕ, |x| < R (m + 1) := h_exists_M x
      let m : ℕ := Nat.find h_find_m
      have hm_lt : |x| < R (m + 1) := Nat.find_spec h_find_m
      have hK_le_m : K ≤ m := by
        by_contra hlt
        rw [not_le] at hlt
        have : R (m + 1) ≤ R K := hRmono (by omega)
        linarith
      have hm_ge1 : 1 ≤ m := le_trans (le_trans (le_max_right n 1) (le_max_right (p + 1) _)) hK_le_m
      have hm_ge_n : n ≤ m := le_trans (le_trans (le_max_left n 1) (le_max_right (p + 1) _)) hK_le_m
      have hm_ge_p : p ≤ m := le_trans (by omega) hK_le_m
      have hm_ge : R m ≤ |x| := by
        have hmpos : 0 < m := by omega
        have := Nat.find_min h_find_m (by omega : m - 1 < m)
        rwa [not_lt, Nat.sub_add_cancel hmpos] at this
      have hleib : ‖iteratedFDeriv ℝ n fFun x‖ ≤
          ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) *
            ‖iteratedFDeriv ℝ i (fun y : ℝ => (Real.exp (u y) : ℂ)) x‖ *
            ‖iteratedFDeriv ℝ (n - i) h x‖ :=
        norm_iteratedFDeriv_mul_le hf_exp_smooth (h.smooth ⊤) x (mod_cast le_top)
      have hterm_bd : ∀ i ∈ Finset.range (n + 1),
          ‖x‖ ^ k * ((n.choose i : ℝ) *
            ‖iteratedFDeriv ℝ i (fun y : ℝ => (Real.exp (u y) : ℂ)) x‖ *
            ‖iteratedFDeriv ℝ (n - i) h x‖) ≤ C0 * 2 ^ p := by
        intro i hi
        have h_ofReal : ‖iteratedFDeriv ℝ i (fun y : ℝ => (Real.exp (u y) : ℂ)) x‖ =
            ‖iteratedFDeriv ℝ i (fun y : ℝ => Real.exp (u y)) x‖ :=
          Complex.ofRealLI.norm_iteratedFDeriv_comp_left
            ((Real.contDiff_exp.comp hu_tg.1).contDiffAt (x := x)) (i := i) (mod_cast le_top)
        have hi_sub : n - i ≤ m := by omega
        have hx_le : ‖x‖ ^ k ≤ (1 + |x|) ^ k := by
          rw [Real.norm_eq_abs]
          gcongr
          linarith [abs_nonneg x]
        have h1x_ge1 : 1 ≤ 1 + x ^ 2 := by linarith [sq_nonneg x]
        have h1x_pos : 0 < (1 + x ^ 2) ^ m := by positivity
        have hpow_pm : (1 + x ^ 2) ^ p ≤ (1 + x ^ 2) ^ m := pow_le_pow_right₀ h1x_ge1 hm_ge_p
        rw [h_ofReal]
        calc
          ‖x‖ ^ k * ((n.choose i : ℝ) *
              ‖iteratedFDeriv ℝ i (fun y => Real.exp (u y)) x‖ *
              ‖iteratedFDeriv ℝ (n - i) h x‖)
              ≤ (1 + |x|) ^ k * ((C0 * (1 + |x|) ^ M0 * Real.exp (u x)) *
                  ((1 + x ^ 2) ^ (2 * m))⁻¹) := by
                refine mul_le_mul hx_le
                  (mul_le_mul (h_uni_bd i hi x) (hRdec m hm_ge1 (n - i) hi_sub x hm_ge)
                    (norm_nonneg _) (by positivity))
                  (by positivity) (by positivity)
          _ ≤ (1 + |x|) ^ k * ((C0 * (1 + |x|) ^ M0 * (1 + x ^ 2) ^ m) *
                  ((1 + x ^ 2) ^ (2 * m))⁻¹) := by
                refine mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_left (hexp_u_bound m x hm_lt) (by positivity))
                    (by positivity))
                  (by positivity)
          _ = C0 * ((1 + |x|) ^ p * ((1 + x ^ 2) ^ m * ((1 + x ^ 2) ^ (2 * m))⁻¹)) := by
                rw [show p = k + M0 from rfl, pow_add]; ring
          _ = C0 * ((1 + |x|) ^ p * ((1 + x ^ 2) ^ m)⁻¹) := by
                have h2m : (1 + x ^ 2) ^ (2 * m) = (1 + x ^ 2) ^ m * (1 + x ^ 2) ^ m := by
                  rw [← pow_add, two_mul]
                have hne : (1 + x ^ 2) ^ m ≠ 0 := ne_of_gt h1x_pos
                rw [h2m]
                field_simp
          _ ≤ C0 * ((2 ^ p * (1 + x ^ 2) ^ p) * ((1 + x ^ 2) ^ m)⁻¹) := by
                gcongr
                exact pow_one_add_abs_le p x
          _ ≤ C0 * ((2 ^ p * (1 + x ^ 2) ^ m) * ((1 + x ^ 2) ^ m)⁻¹) := by
                gcongr
          _ = C0 * 2 ^ p := by
                rw [mul_assoc, mul_inv_cancel₀ (ne_of_gt h1x_pos), mul_one]
      calc
        ‖x‖ ^ k * ‖iteratedFDeriv ℝ n fFun x‖
            ≤ ‖x‖ ^ k * ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) *
                ‖iteratedFDeriv ℝ i (fun y : ℝ => (Real.exp (u y) : ℂ)) x‖ *
                ‖iteratedFDeriv ℝ (n - i) h x‖ := by gcongr
        _ = ∑ i ∈ Finset.range (n + 1), ‖x‖ ^ k * ((n.choose i : ℝ) *
                ‖iteratedFDeriv ℝ i (fun y : ℝ => (Real.exp (u y) : ℂ)) x‖ *
                ‖iteratedFDeriv ℝ (n - i) h x‖) := Finset.mul_sum _ _ _
        _ ≤ ∑ _ ∈ Finset.range (n + 1), C0 * 2 ^ p := Finset.sum_le_sum hterm_bd
        _ = Ctail := by
            simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Ctail]
            push_cast; ring
  let f : SchwartzMap ℝ ℂ := ⟨fFun, hf_smooth, hf_decay⟩
  refine ⟨f, g, fun x => ?_⟩
  change fFun x * (gRealFun x : ℂ) = h x
  dsimp only [fFun, gRealFun]
  rw [mul_assoc, mul_comm (h x), ← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add,
    add_neg_cancel, Real.exp_zero, Complex.ofReal_one, one_mul]

end OMA.S_mo_447066.Proof

theorem OMA.solution : type_of% @OMA.S_mo_447066.main :=
  OMA.S_mo_447066.Proof.prove_main
