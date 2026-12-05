import OMAReductions.R_CohenLenstraHeuristics_cohen_lenstra_real_quadratic_p_sylow_conjecture_R1
import Mathlib

/-!
Step H1 of the reduction CohenLenstraHeuristics.cohen_lenstra_real_quadratic_p_sylow_conjecture.R1:
the positive fundamental discriminants up to `X` number `(3 / π ^ 2) X + o(X)`.

For `r ∈ {1, 2, 3}` the squarefree `n ≤ N` with `n ≡ r (mod 4)` have density `2 / π ^ 2`:
Moebius inversion over `d ^ 2 ∣ n`, where only odd `d` contribute (`d ^ 2 ≡ 1 (mod 4)`), dominated
convergence, and `∑_{d odd} μ(d) / d ^ 2 = (4 / 3) (6 / π ^ 2)` from the even/odd split of the
Moebius series (the squarefree-density argument follows the merged proof of Erdos121 variants two).
The radicands `d ≡ 1` up to `X` and `d ≡ 2, 3` up to `X / 4` then give `2 + 1/2 + 1/2 = 3` over `π ^ 2`.
-/

open Filter Asymptotics ArithmeticFunction
open scoped BigOperators Moebius Topology

namespace A6CL

theorem sqf_indicator (n N : ℕ) (hn : 0 < n) (hN : n ≤ N) :
    (if Squarefree n then (1 : ℝ) else 0) =
      ∑ d ∈ Finset.Ioc 0 N, if d ^ 2 ∣ n then (μ d : ℝ) else 0 := by
  classical
  let r := Nat.floorRoot 2 n
  have hr : 0 < r := Nat.pos_of_ne_zero (Nat.floorRoot_ne_zero.mpr ⟨by decide, hn.ne'⟩)
  have hrdvd : r ^ 2 ∣ n := Nat.floorRoot_pow_dvd
  have hrle : r ≤ n := (le_self_pow (n := 2) (by omega : 1 ≤ r) (by decide)).trans
    (Nat.le_of_dvd hn hrdvd)
  have hfree : Squarefree n ↔ r = 1 := by
    constructor
    · intro h
      exact Nat.isUnit_iff.mp (h r (by simpa only [pow_two] using hrdvd))
    · intro he d hd
      have hd' : d ∣ r := Nat.pow_dvd_iff_dvd_floorRoot.mp (by simpa only [pow_two] using hd)
      rw [he] at hd'
      exact Nat.isUnit_iff.mpr (Nat.dvd_one.mp hd')
  have hfilter : (Finset.Ioc 0 N).filter (fun d => d ^ 2 ∣ n) = r.divisors := by
    ext d
    simp only [Finset.mem_filter, Finset.mem_Ioc, Nat.mem_divisors, Nat.pow_dvd_iff_dvd_floorRoot]
    change (0 < d ∧ d ≤ N) ∧ d ∣ r ↔ d ∣ r ∧ r ≠ 0
    constructor
    · exact fun hd => ⟨hd.2, hr.ne'⟩
    · intro hd
      exact ⟨⟨Nat.pos_of_dvd_of_pos hd.1 hr, (Nat.le_of_dvd hr hd.1).trans (hrle.trans hN)⟩, hd.1⟩
  simp only [hfree]
  rw [← Finset.sum_filter, hfilter]
  have hm := congrArg (fun f : ArithmeticFunction ℤ => f r) moebius_mul_coe_zeta
  change (μ * ArithmeticFunction.zeta : ArithmeticFunction ℤ) r = (1 : ArithmeticFunction ℤ) r at hm
  rw [coe_mul_zeta_apply, one_apply] at hm
  exact_mod_cast hm.symm

theorem floor_ratio_bounds (N q : ℕ) (hN : 0 < N) (hq : 0 < q) :
    1 / (q : ℝ) - 1 / (N : ℝ) ≤ ((N / q : ℕ) : ℝ) / (N : ℝ) ∧
      ((N / q : ℕ) : ℝ) / (N : ℝ) ≤ 1 / (q : ℝ) := by
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hfloor : N < (N / q + 1) * q := by
    apply (Nat.div_lt_iff_lt_mul hq).mp
    omega
  have hfloorR : (N : ℝ) < (((N / q : ℕ) : ℝ) + 1) * (q : ℝ) := by exact_mod_cast hfloor
  have hlt := (div_lt_iff₀ hqR).mpr hfloorR
  constructor
  · apply (le_div_iff₀ hNR).mpr
    have hid : (1 / (q : ℝ) - 1 / (N : ℝ)) * (N : ℝ) = (N : ℝ) / (q : ℝ) - 1 := by
      field_simp
    rw [hid]
    linarith
  · apply (div_le_iff₀ hNR).mpr
    simpa only [div_mul_eq_mul_div, one_mul] using
      (Nat.cast_div_le (m := N) (n := q) : ((N / q : ℕ) : ℝ) ≤ (N : ℝ) / (q : ℝ))

theorem floor_ratio_tendsto (q : ℕ) (hq : 0 < q) :
    Tendsto (fun N : ℕ => ((N / q : ℕ) : ℝ) / (N : ℝ)) atTop (𝓝 (1 / (q : ℝ))) := by
  have hlow : Tendsto (fun N : ℕ => 1 / (q : ℝ) - 1 / (N : ℝ)) atTop (𝓝 (1 / (q : ℝ))) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := 1 / (q : ℝ))).sub
      (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
    exact (floor_ratio_bounds N q hN hq).1
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
    exact (floor_ratio_bounds N q hN hq).2

theorem moebius_inv_sq_sum : (∑' d : ℕ, (μ d : ℝ) / (d : ℝ) ^ 2) = 6 / Real.pi ^ 2 := by
  have hL : LSeries (fun d : ℕ => (μ d : ℂ)) (2 : ℂ) =
      Complex.ofReal (∑' d : ℕ, (μ d : ℝ) / (d : ℝ) ^ 2) := by
    rw [Complex.ofReal_tsum, LSeries]
    apply tsum_congr
    intro d
    rcases eq_or_ne d 0 with rfl | hd
    · simp
    · rw [LSeries.term_of_ne_zero hd]
      rw [show (2 : ℂ) = ((2 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast]
      push_cast
      rfl
  have hs : 1 < (2 : ℂ).re := by norm_num
  have h := ArithmeticFunction.LSeries_zeta_mul_Lseries_moebius hs
  rw [ArithmeticFunction.LSeries_zeta_eq_riemannZeta hs, riemannZeta_two] at h
  change (Real.pi : ℂ) ^ 2 / 6 * LSeries (fun d : ℕ => (μ d : ℂ)) (2 : ℂ) = 1 at h
  rw [hL] at h
  have hr : Real.pi ^ 2 / 6 * (∑' d : ℕ, (μ d : ℝ) / (d : ℝ) ^ 2) = 1 := by
    exact_mod_cast h
  apply (eq_div_iff (pow_ne_zero _ Real.pi_ne_zero)).mpr
  nlinarith only [hr]

theorem abs_mu_le (d : ℕ) : |(μ d : ℝ)| ≤ 1 := by
  have hμZ : |μ d| ≤ 1 := by
    rw [abs_moebius]
    split_ifs <;> norm_num
  exact_mod_cast hμZ

/-- odd part of the Moebius series -/
noncomputable def oddTerm (d : ℕ) : ℝ := if Odd d then (μ d : ℝ) / (d : ℝ) ^ 2 else 0

theorem summable_inv_sq : Summable (fun d : ℕ => 1 / (d : ℝ) ^ (2 : ℕ)) :=
  Real.summable_one_div_nat_pow.mpr (by decide)

theorem norm_mu_div_le (d : ℕ) : ‖(μ d : ℝ) / (d : ℝ) ^ 2‖ ≤ 1 / (d : ℝ) ^ (2 : ℕ) := by
  rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (d : ℝ) ^ 2)]
  exact div_le_div_of_nonneg_right (abs_mu_le d) (by positivity)

theorem summable_mu_div : Summable (fun d : ℕ => (μ d : ℝ) / (d : ℝ) ^ 2) :=
  Summable.of_norm_bounded summable_inv_sq norm_mu_div_le

theorem summable_oddTerm : Summable oddTerm := by
  refine Summable.of_norm_bounded summable_inv_sq (fun d => ?_)
  unfold oddTerm
  split_ifs
  · exact norm_mu_div_le d
  · simp only [norm_zero]; positivity

theorem even_term (k : ℕ) :
    (μ (2 * k) : ℝ) / ((2 * k : ℕ) : ℝ) ^ 2 = -(1 / 4) * oddTerm k := by
  unfold oddTerm
  rcases Nat.even_or_odd k with hk | hk
  · have hno : ¬ Odd k := Nat.not_odd_iff_even.mpr hk
    rw [if_neg hno, mul_zero]
    rcases eq_or_ne k 0 with rfl | hk0
    · simp
    · have hns : ¬ Squarefree (2 * k) := by
        intro hsq
        obtain ⟨j, rfl⟩ := hk
        have h22 : 2 * 2 ∣ 2 * (j + j) := ⟨j, by ring⟩
        exact absurd (hsq 2 h22) (by decide)
      rw [moebius_eq_zero_of_not_squarefree hns]
      simp
  · rw [if_pos hk]
    have hcop : Nat.Coprime 2 k := Nat.coprime_two_left.mpr hk
    rw [isMultiplicative_moebius.map_mul_of_coprime hcop, moebius_apply_prime Nat.prime_two]
    push_cast
    have hk0 : (k : ℝ) ≠ 0 := by
      have : k ≠ 0 := by rintro rfl; exact absurd hk (by decide)
      exact_mod_cast this
    field_simp
    ring

theorem odd_term (k : ℕ) :
    (μ (2 * k + 1) : ℝ) / ((2 * k + 1 : ℕ) : ℝ) ^ 2 = oddTerm (2 * k + 1) := by
  unfold oddTerm
  rw [if_pos (odd_two_mul_add_one k)]

theorem oddTerm_even (k : ℕ) : oddTerm (2 * k) = 0 := by
  unfold oddTerm
  rw [if_neg (by simp)]

theorem tsum_oddTerm : (∑' d : ℕ, oddTerm d) = 8 / Real.pi ^ 2 := by
  have ha := summable_mu_div
  have hinj1 : Function.Injective (fun k : ℕ => 2 * k) := fun a b h => by simpa using h
  have hinj2 : Function.Injective (fun k : ℕ => 2 * k + 1) := fun a b h => by simpa using h
  have hae : Summable (fun k : ℕ => (μ (2 * k) : ℝ) / ((2 * k : ℕ) : ℝ) ^ 2) :=
    ha.comp_injective hinj1
  have hao : Summable (fun k : ℕ => (μ (2 * k + 1) : ℝ) / ((2 * k + 1 : ℕ) : ℝ) ^ 2) :=
    ha.comp_injective hinj2
  have ho := summable_oddTerm
  have hoe : Summable (fun k : ℕ => oddTerm (2 * k)) := ho.comp_injective hinj1
  have hoo : Summable (fun k : ℕ => oddTerm (2 * k + 1)) := ho.comp_injective hinj2
  have h1 : (∑' k : ℕ, (μ (2 * k) : ℝ) / ((2 * k : ℕ) : ℝ) ^ 2) +
      (∑' k : ℕ, (μ (2 * k + 1) : ℝ) / ((2 * k + 1 : ℕ) : ℝ) ^ 2) =
      ∑' d : ℕ, (μ d : ℝ) / (d : ℝ) ^ 2 := tsum_even_add_odd (f := fun d : ℕ => (μ d : ℝ) / (d : ℝ) ^ 2) hae hao
  have h2 : (∑' k : ℕ, oddTerm (2 * k)) + (∑' k : ℕ, oddTerm (2 * k + 1)) =
      ∑' d : ℕ, oddTerm d := tsum_even_add_odd (f := oddTerm) hoe hoo
  have e1 : (∑' k : ℕ, (μ (2 * k) : ℝ) / ((2 * k : ℕ) : ℝ) ^ 2) =
      -(1 / 4) * ∑' k : ℕ, oddTerm k := by
    rw [← tsum_mul_left]
    exact tsum_congr even_term
  have e2 : (∑' k : ℕ, (μ (2 * k + 1) : ℝ) / ((2 * k + 1 : ℕ) : ℝ) ^ 2) =
      ∑' k : ℕ, oddTerm (2 * k + 1) := tsum_congr odd_term
  have e3 : (∑' k : ℕ, oddTerm (2 * k)) = 0 := by
    rw [tsum_congr oddTerm_even, tsum_zero]
  rw [e1, e2, moebius_inv_sq_sum] at h1
  rw [e3, zero_add] at h2
  rw [← h2] at h1 ⊢
  have hpi : Real.pi ^ 2 ≠ 0 := pow_ne_zero _ Real.pi_ne_zero
  set S := ∑' k : ℕ, oddTerm (2 * k + 1)
  have : S = 4 / 3 * (6 / Real.pi ^ 2) := by linarith
  rw [this]
  field_simp
  ring


/-- multiples of `d ^ 2` in `(0, N]` in the class `r` mod `4` -/
def cnt (r N d : ℕ) : ℕ := ((Finset.Ioc 0 N).filter (fun n => d ^ 2 ∣ n ∧ n % 4 = r)).card

/-- squarefree numbers in `(0, N]` in the class `r` mod `4` -/
def T (r N : ℕ) : ℕ := ((Finset.Ioc 0 N).filter (fun n => Squarefree n ∧ n % 4 = r)).card

theorem T_formula (r N : ℕ) :
    (T r N : ℝ) = ∑ d ∈ Finset.Ioc 0 N, (μ d : ℝ) * (cnt r N d : ℝ) := by
  classical
  unfold T
  have hcard : (((Finset.Ioc 0 N).filter (fun n => Squarefree n ∧ n % 4 = r)).card : ℝ) =
      ∑ n ∈ Finset.Ioc 0 N, if n % 4 = r then (if Squarefree n then (1 : ℝ) else 0) else 0 := by
    rw [Finset.card_filter]
    push_cast
    refine Finset.sum_congr rfl (fun n _ => ?_)
    by_cases h1 : Squarefree n <;> by_cases h2 : n % 4 = r <;> simp [h1, h2]
  rw [hcard]
  calc _ = ∑ n ∈ Finset.Ioc 0 N, ∑ d ∈ Finset.Ioc 0 N,
        if (d ^ 2 ∣ n ∧ n % 4 = r) then (μ d : ℝ) else 0 := by
        refine Finset.sum_congr rfl (fun n hn => ?_)
        obtain ⟨hp, hN⟩ := Finset.mem_Ioc.mp hn
        rw [sqf_indicator n N hp hN]
        by_cases h : n % 4 = r
        · rw [if_pos h]
          refine Finset.sum_congr rfl (fun d _ => ?_)
          simp [h]
        · rw [if_neg h]
          symm
          apply Finset.sum_eq_zero
          intro d _
          simp [h]
    _ = ∑ d ∈ Finset.Ioc 0 N, ∑ n ∈ Finset.Ioc 0 N,
        if (d ^ 2 ∣ n ∧ n % 4 = r) then (μ d : ℝ) else 0 := Finset.sum_comm
    _ = _ := by
        refine Finset.sum_congr rfl (fun d _ => ?_)
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
        rfl

theorem cnt_eq (r N d : ℕ) (hd : 0 < d) :
    cnt r N d = ((Finset.Ioc 0 (N / d ^ 2)).filter (fun m => (d ^ 2 * m) % 4 = r)).card := by
  have hq : 0 < d ^ 2 := by positivity
  unfold cnt
  symm
  apply Finset.card_bij (fun m _ => d ^ 2 * m)
  · intro m hm
    simp only [Finset.mem_filter, Finset.mem_Ioc] at hm ⊢
    refine ⟨⟨Nat.mul_pos hq hm.1.1, ?_⟩, dvd_mul_right _ _, hm.2⟩
    have := (Nat.le_div_iff_mul_le hq).mp hm.1.2
    rw [mul_comm]
    exact this
  · intro a _ b _ h
    exact Nat.eq_of_mul_eq_mul_left hq h
  · intro n hn
    simp only [Finset.mem_filter, Finset.mem_Ioc] at hn
    obtain ⟨⟨hn0, hnN⟩, ⟨m, rfl⟩, hr⟩ := hn
    refine ⟨m, ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_Ioc]
    refine ⟨⟨Nat.pos_of_ne_zero (by rintro rfl; simp at hn0), ?_⟩, hr⟩
    apply (Nat.le_div_iff_mul_le hq).mpr
    rw [mul_comm]
    exact hnN

theorem cnt4 (r : ℕ) (hr1 : 1 ≤ r) (hr3 : r ≤ 3) (M : ℕ) :
    ((Finset.Ioc 0 M).filter (fun m => m % 4 = r)).card = (M + 4 - r) / 4 := by
  induction M with
  | zero =>
    simp only [Finset.Ioc_self, Finset.filter_empty, Finset.card_empty]
    omega
  | succ M ih =>
    rw [Finset.card_filter] at ih ⊢
    rw [Finset.sum_Ioc_succ_top (Nat.zero_le M), ih]
    split_ifs with h <;> omega

theorem cnt_odd (r N d : ℕ) (hr1 : 1 ≤ r) (hr3 : r ≤ 3) (hd : Odd d) :
    cnt r N d = (N / d ^ 2 + 4 - r) / 4 := by
  have hd0 : 0 < d := hd.pos
  have hd2 : d ^ 2 % 4 = 1 := by
    have h2 := Nat.odd_iff.mp hd
    have h4 : d % 4 = 1 ∨ d % 4 = 3 := by omega
    rw [Nat.pow_mod]
    rcases h4 with h4 | h4 <;> rw [h4]
  rw [cnt_eq r N d hd0]
  have hfil : (Finset.Ioc 0 (N / d ^ 2)).filter (fun m => (d ^ 2 * m) % 4 = r) =
      (Finset.Ioc 0 (N / d ^ 2)).filter (fun m => m % 4 = r) := by
    apply Finset.filter_congr
    intro m _
    rw [Nat.mul_mod, hd2, one_mul, Nat.mod_mod]
  rw [hfil, cnt4 r hr1 hr3]

theorem cnt_even (r N d : ℕ) (hr1 : 1 ≤ r) (hr3 : r ≤ 3) (hd : Even d) (hd0 : 0 < d) :
    cnt r N d = 0 := by
  rw [cnt_eq r N d hd0]
  apply Finset.card_eq_zero.mpr
  apply Finset.filter_eq_empty_iff.mpr
  intro m _
  obtain ⟨j, rfl⟩ := hd
  have : (j + j) ^ 2 * m = 4 * (j ^ 2 * m) := by ring
  rw [this, Nat.mul_mod_right]
  omega

theorem cnt_le (r N d : ℕ) (hd : 0 < d) : cnt r N d ≤ N / d ^ 2 := by
  rw [cnt_eq r N d hd]
  refine (Finset.card_filter_le _ _).trans ?_
  simp

theorem T_tendsto (r : ℕ) (hr1 : 1 ≤ r) (hr3 : r ≤ 3) :
    Tendsto (fun N : ℕ => (T r N : ℝ) / (N : ℝ)) atTop (𝓝 (2 / Real.pi ^ 2)) := by
  classical
  let f (N d : ℕ) : ℝ := (μ d : ℝ) * ((cnt r N d : ℝ) / (N : ℝ))
  let g (d : ℕ) : ℝ := (1 / 4) * oddTerm d
  have hpoint (d : ℕ) : Tendsto (fun N => f N d) atTop (𝓝 (g d)) := by
    rcases eq_or_ne d 0 with rfl | hd
    · simp [f, g, oddTerm]
    · have hdpos : 0 < d := Nat.pos_of_ne_zero hd
      rcases Nat.even_or_odd d with he | ho
      · have hno : ¬ Odd d := Nat.not_odd_iff_even.mpr he
        simp only [f, g, oddTerm, if_neg hno, cnt_even r _ d hr1 hr3 he hdpos]
        simp
      · have hq := floor_ratio_tendsto (d ^ 2) (by positivity)
        have hlim : Tendsto (fun N : ℕ => (cnt r N d : ℝ) / (N : ℝ)) atTop
            (𝓝 ((1 / ((d ^ 2 : ℕ) : ℝ)) / 4)) := by
          have hlow : Tendsto (fun N : ℕ => ((N / d ^ 2 : ℕ) : ℝ) / (N : ℝ) / 4 - 1 / (N : ℝ))
              atTop (𝓝 ((1 / ((d ^ 2 : ℕ) : ℝ)) / 4)) := by
            simpa only [sub_zero] using (hq.div_const 4).sub
              (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ))
          have hup : Tendsto (fun N : ℕ => ((N / d ^ 2 : ℕ) : ℝ) / (N : ℝ) / 4 + 1 / (N : ℝ))
              atTop (𝓝 ((1 / ((d ^ 2 : ℕ) : ℝ)) / 4)) := by
            simpa only [add_zero] using (hq.div_const 4).add
              (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ))
          apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hup
          · filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
            have hNR : (0 : ℝ) < N := by exact_mod_cast hN
            have hc := cnt_odd r N d hr1 hr3 ho
            have hn : N / d ^ 2 ≤ 4 * cnt r N d + 3 := by
              generalize N / d ^ 2 = M at hc ⊢
              omega
            have hnR : ((N / d ^ 2 : ℕ) : ℝ) ≤ 4 * (cnt r N d : ℝ) + 3 := by exact_mod_cast hn
            have e : ((N / d ^ 2 : ℕ) : ℝ) / (N : ℝ) / 4 - 1 / (N : ℝ) =
                (((N / d ^ 2 : ℕ) : ℝ) / 4 - 1) / (N : ℝ) := by ring
            rw [e]
            apply div_le_div_of_nonneg_right _ hNR.le
            linarith
          · filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
            have hNR : (0 : ℝ) < N := by exact_mod_cast hN
            have hc := cnt_odd r N d hr1 hr3 ho
            have hn : 4 * cnt r N d ≤ N / d ^ 2 + 3 := by
              generalize N / d ^ 2 = M at hc ⊢
              omega
            have hnR : 4 * (cnt r N d : ℝ) ≤ ((N / d ^ 2 : ℕ) : ℝ) + 3 := by exact_mod_cast hn
            have e : ((N / d ^ 2 : ℕ) : ℝ) / (N : ℝ) / 4 + 1 / (N : ℝ) =
                (((N / d ^ 2 : ℕ) : ℝ) / 4 + 1) / (N : ℝ) := by ring
            rw [e]
            apply div_le_div_of_nonneg_right _ hNR.le
            linarith
        have hgd : g d = (μ d : ℝ) * ((1 / ((d ^ 2 : ℕ) : ℝ)) / 4) := by
          simp only [g, oddTerm, if_pos ho]
          push_cast
          ring
        rw [hgd]
        exact hlim.const_mul (μ d : ℝ)
  have hdom : ∀ᶠ N : ℕ in atTop, ∀ d, ‖f N d‖ ≤ 1 / (d : ℝ) ^ (2 : ℕ) := by
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
    intro d
    rcases eq_or_ne d 0 with rfl | hd
    · simp [f]
    · have hdpos : 0 < d := Nat.pos_of_ne_zero hd
      have hupper := (floor_ratio_bounds N (d ^ 2) hN (by positivity)).2
      rw [Nat.cast_pow] at hupper
      have hNR : (0 : ℝ) < N := by exact_mod_cast hN
      have hcle : (cnt r N d : ℝ) ≤ ((N / d ^ 2 : ℕ) : ℝ) := by exact_mod_cast cnt_le r N d hdpos
      have hratio : (cnt r N d : ℝ) / (N : ℝ) ≤ 1 / (d : ℝ) ^ 2 :=
        (div_le_div_of_nonneg_right hcle hNR.le).trans hupper
      have hnonneg : 0 ≤ (cnt r N d : ℝ) / (N : ℝ) := by positivity
      change ‖(μ d : ℝ) * ((cnt r N d : ℝ) / (N : ℝ))‖ ≤ _
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hnonneg]
      exact (mul_le_mul_of_nonneg_right (abs_mu_le d) hnonneg).trans (by simpa only [one_mul] using hratio)
  have hlim := tendsto_tsum_of_dominated_convergence (f := f) (g := g) summable_inv_sq hpoint hdom
  have hcount (N : ℕ) : (T r N : ℝ) / (N : ℝ) = ∑' d, f N d := by
    have hs (d : ℕ) (hd : d ∉ Finset.Ioc 0 N) : f N d = 0 := by
      rcases eq_or_ne d 0 with rfl | hd₀
      · simp [f]
      · have hdpos := Nat.pos_of_ne_zero hd₀
        have hNd : N < d := by
          simp only [Finset.mem_Ioc, hdpos, true_and, not_le] at hd
          exact hd
        have hsquare : d ≤ d ^ 2 := le_self_pow (by omega) (by decide)
        have h0 : cnt r N d = 0 := by
          have := cnt_le r N d hdpos
          rw [Nat.div_eq_of_lt (hNd.trans_le hsquare)] at this
          omega
        simp [f, h0]
    rw [tsum_eq_sum hs, T_formula, Finset.sum_div]
    simp only [f, mul_div_assoc]
  simp_rw [← hcount] at hlim
  have hg : (∑' d : ℕ, g d) = 2 / Real.pi ^ 2 := by
    simp only [g]
    rw [tsum_mul_left, tsum_oddTerm]
    ring
  rwa [hg] at hlim


def Pn (X : ℕ) : Finset ℕ :=
  (Finset.Icc 2 X).filter (fun d => Squarefree d ∧ (if d % 4 = 1 then d else 4 * d) ≤ X)

def An (X : ℕ) : Finset ℕ := (Finset.Icc 2 X).filter (fun d => Squarefree d ∧ d % 4 = 1)

def Bn (r Y : ℕ) : Finset ℕ := (Finset.Ioc 0 Y).filter (fun n => Squarefree n ∧ n % 4 = r)

theorem realQ_card (X : ℕ) : (CohenLenstraHeuristics.realQuadRadicandsUpTo X).card = (Pn X).card := by
  classical
  have key : CohenLenstraHeuristics.realQuadRadicandsUpTo X = (Pn X).map Nat.castEmbedding := by
    ext z
    rw [Finset.mem_map]
    unfold CohenLenstraHeuristics.realQuadRadicandsUpTo Pn NumberField.quadFundDisc
    rw [Finset.mem_filter, Finset.mem_Icc]
    simp only [Finset.mem_filter, Finset.mem_Icc, Nat.castEmbedding_apply]
    constructor
    · rintro ⟨⟨h2, hX⟩, hsq, hq⟩
      lift z to ℕ using (by omega)
      refine ⟨z, ⟨⟨by omega, by omega⟩, Int.squarefree_natCast.mp hsq, ?_⟩, rfl⟩
      by_cases h : z % 4 = 1
      · have h' : (z : ℤ) % 4 = 1 := by omega
        rw [if_pos h'] at hq
        rw [if_pos h]
        simpa using hq
      · have h' : ¬ (z : ℤ) % 4 = 1 := by omega
        rw [if_neg h'] at hq
        rw [if_neg h]
        have e : (4 * (z : ℤ)).natAbs = 4 * z := by
          rw [Int.natAbs_mul]
          simp
        omega
    · rintro ⟨n, ⟨⟨h2, hX⟩, hsq, hq⟩, rfl⟩
      refine ⟨⟨by omega, by omega⟩, Int.squarefree_natCast.mpr hsq, ?_⟩
      by_cases h : n % 4 = 1
      · have h' : (n : ℤ) % 4 = 1 := by omega
        rw [if_pos h']
        rw [if_pos h] at hq
        simpa using hq
      · have h' : ¬ (n : ℤ) % 4 = 1 := by omega
        rw [if_neg h']
        rw [if_neg h] at hq
        have e : (4 * (n : ℤ)).natAbs = 4 * n := by
          rw [Int.natAbs_mul]
          simp
        omega
  rw [key, Finset.card_map]

theorem sqf_mod4 {d : ℕ} (hsq : Squarefree d) : d % 4 ≠ 0 := by
  intro h
  have h4 : 2 * 2 ∣ d := by
    have := Nat.dvd_of_mod_eq_zero h
    simpa using this
  exact absurd (hsq 2 h4) (by decide)

theorem Pn_eq (X : ℕ) : Pn X = An X ∪ (Bn 2 (X / 4) ∪ Bn 3 (X / 4)) := by
  ext d
  simp only [Pn, An, Bn, Finset.mem_union, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
  constructor
  · rintro ⟨⟨h2, hX⟩, hsq, hq⟩
    by_cases h : d % 4 = 1
    · exact Or.inl ⟨⟨h2, hX⟩, hsq, h⟩
    · rw [if_neg h] at hq
      have h0 := sqf_mod4 hsq
      right
      have h23 : d % 4 = 2 ∨ d % 4 = 3 := by omega
      rcases h23 with h23 | h23
      · exact Or.inl ⟨⟨by omega, by omega⟩, hsq, h23⟩
      · exact Or.inr ⟨⟨by omega, by omega⟩, hsq, h23⟩
  · rintro (⟨⟨h2, hX⟩, hsq, h⟩ | ⟨⟨h0, hX⟩, hsq, h⟩ | ⟨⟨h0, hX⟩, hsq, h⟩)
    · exact ⟨⟨h2, hX⟩, hsq, by rw [if_pos h]; exact hX⟩
    · refine ⟨⟨by omega, by omega⟩, hsq, ?_⟩
      rw [if_neg (by omega)]
      omega
    · refine ⟨⟨by omega, by omega⟩, hsq, ?_⟩
      rw [if_neg (by omega)]
      omega

theorem Pn_card (X : ℕ) : (Pn X).card = (An X).card + (T 2 (X / 4) + T 3 (X / 4)) := by
  rw [Pn_eq, Finset.card_union_of_disjoint, Finset.card_union_of_disjoint]
  · rfl
  · rw [Finset.disjoint_left]
    intro a ha hb
    simp only [Bn, Finset.mem_filter] at ha hb
    omega
  · rw [Finset.disjoint_left]
    intro a ha hb
    simp only [An, Bn, Finset.mem_union, Finset.mem_filter] at ha hb
    omega

theorem An_bounds (X : ℕ) : (An X).card ≤ T 1 X ∧ T 1 X ≤ (An X).card + 1 := by
  constructor
  · apply Finset.card_le_card
    intro d hd
    simp only [An, Finset.mem_filter, Finset.mem_Icc] at hd
    simp only [Finset.mem_filter, Finset.mem_Ioc]
    exact ⟨⟨by omega, hd.1.2⟩, hd.2⟩
  · refine le_trans (Finset.card_le_card ?_) (Finset.card_insert_le 1 (An X))
    intro d hd
    simp only [Finset.mem_filter, Finset.mem_Ioc] at hd
    rw [Finset.mem_insert]
    by_cases h1 : d = 1
    · exact Or.inl h1
    · right
      simp only [An, Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨by omega, hd.1.2⟩, hd.2⟩

theorem quarter_tendsto (r : ℕ) (hr1 : 1 ≤ r) (hr3 : r ≤ 3) :
    Tendsto (fun X : ℕ => (T r (X / 4) : ℝ) / (X : ℝ)) atTop (𝓝 (2 / Real.pi ^ 2 * (1 / 4))) := by
  have hc : Tendsto (fun X : ℕ => X / 4) atTop atTop :=
    tendsto_atTop_atTop.mpr (fun b => ⟨4 * b, fun n hn => by omega⟩)
  have hcomp := (T_tendsto r hr1 hr3).comp hc
  have h4 := floor_ratio_tendsto 4 (by norm_num)
  have hprod := hcomp.mul h4
  norm_num at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop 4] with X hX
  have hq : (0 : ℝ) < ((X / 4 : ℕ) : ℝ) := by
    have : 0 < X / 4 := by omega
    exact_mod_cast this
  have hX0 : (0 : ℝ) < (X : ℝ) := by
    have : 0 < X := by omega
    exact_mod_cast this
  field_simp

theorem main_limit :
    Tendsto (fun X : ℕ => ((CohenLenstraHeuristics.realQuadRadicandsUpTo X).card : ℝ) / (X : ℝ)) atTop (𝓝 (3 / Real.pi ^ 2)) := by
  have hA : Tendsto (fun X : ℕ => ((An X).card : ℝ) / (X : ℝ)) atTop (𝓝 (2 / Real.pi ^ 2)) := by
    have h1 := T_tendsto 1 le_rfl (by norm_num)
    have hlow : Tendsto (fun X : ℕ => (T 1 X : ℝ) / (X : ℝ) - 1 / (X : ℝ)) atTop
        (𝓝 (2 / Real.pi ^ 2)) := by
      simpa only [sub_zero] using h1.sub (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ))
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le hlow h1
    · intro X
      have hb := (An_bounds X).2
      have hbR : (T 1 X : ℝ) ≤ ((An X).card : ℝ) + 1 := by exact_mod_cast hb
      have e : (T 1 X : ℝ) / (X : ℝ) - 1 / (X : ℝ) = ((T 1 X : ℝ) - 1) / (X : ℝ) := by ring
      simp only
      rw [e]
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg X)
      linarith
    · intro X
      have hb := (An_bounds X).1
      have hbR : ((An X).card : ℝ) ≤ (T 1 X : ℝ) := by exact_mod_cast hb
      exact div_le_div_of_nonneg_right hbR (Nat.cast_nonneg X)
  have h2 := quarter_tendsto 2 (by norm_num) (by norm_num)
  have h3 := quarter_tendsto 3 (by norm_num) (by norm_num)
  have hsum := hA.add (h2.add h3)
  have hval : 2 / Real.pi ^ 2 + (2 / Real.pi ^ 2 * (1 / 4) + 2 / Real.pi ^ 2 * (1 / 4)) =
      3 / Real.pi ^ 2 := by ring
  rw [hval] at hsum
  refine hsum.congr (fun X => ?_)
  rw [realQ_card, Pn_card]
  push_cast
  ring

end A6CL

theorem OMA.solution : OMA.R_CohenLenstraHeuristics_cohen_lenstra_real_quadratic_p_sylow_conjecture_R1.H1 :=
  A6CL.main_limit
