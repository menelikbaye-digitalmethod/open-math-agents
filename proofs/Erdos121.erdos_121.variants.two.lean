import FormalConjectures.ErdosProblems.«121»
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Data.Nat.Factorization.Root
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues

/-! Shorter proof of Erdős Problem 121 (`k = 2`): `F 2 N ~ (6 / π^2) N`. -/

open Filter Asymptotics ArithmeticFunction
open scoped BigOperators Moebius Topology

private lemma sf_eq (N : ℕ) : Erdos121.F 2 N = ((Finset.Ioc 0 N).filter Squarefree).card := by
  classical
  set B := (Finset.Ioc 0 N).filter Squarefree
  refine IsGreatest.csSup_eq ⟨⟨B, fun _ h => Finset.mem_Icc.2 (Finset.mem_Ioc.1 (Finset.mem_filter.1 h).1),
    fun S hS hc => ?_, rfl⟩, ?_⟩
  · obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 hc
    have ha := (Finset.mem_filter.1 (hS (by simp : a ∈ ({a, b} : Finset ℕ)))).2
    have hb := (Finset.mem_filter.1 (hS (by simp : b ∈ ({a, b} : Finset ℕ)))).2
    rw [Finset.prod_pair hab]
    rintro ⟨c, h⟩
    have hc₀ : c ≠ 0 := fun hz => by simp [hz, ha.ne_zero, hb.ne_zero] at h
    refine hab (Nat.eq_of_factorization_eq ha.ne_zero hb.ne_zero fun p => ?_)
    have h1 := congrArg (·.factorization p) h
    simp only [Nat.factorization_mul ha.ne_zero hb.ne_zero, Nat.factorization_mul hc₀ hc₀,
      Finsupp.add_apply] at h1
    have := ha.natFactorization_le_one p; have := hb.natFactorization_le_one p; omega
  · rintro _ ⟨A, hA, hAsq, rfl⟩
    choose q r hp hsf using fun a : A => Nat.sq_mul_squarefree a.1
    refine Fintype.card_coe A ▸ Fintype.card_coe B ▸ Fintype.card_le_of_injective
      (fun a : A => (⟨q a, Finset.mem_filter.2 ⟨Finset.mem_Ioc.2 ⟨Nat.pos_of_ne_zero (hsf a).ne_zero,
        (Nat.le_of_dvd (Finset.mem_Icc.1 (hA a.2)).1 ⟨r a ^ 2, by rw [← hp a, mul_comm]⟩).trans
          (Finset.mem_Icc.1 (hA a.2)).2⟩, hsf a⟩⟩ : B)) fun a b hf => ?_
    by_contra hab
    have hn : a.1 ≠ b.1 := fun e => hab (Subtype.ext e)
    have hq : q a = q b := congrArg Subtype.val hf
    apply hAsq {a.1, b.1} (Finset.insert_subset a.2 (Finset.singleton_subset_iff.2 b.2)) (Finset.card_pair hn)
    rw [Finset.prod_pair hn]
    exact ⟨r a * r b * q a, by rw [← hp a, ← hp b, ← hq]; ring⟩

private lemma sf_count (N : ℕ) :
    (((Finset.Ioc 0 N).filter Squarefree).card : ℝ) =
      ∑ d ∈ Finset.Ioc 0 N, (μ d : ℝ) * ((N / d ^ 2 : ℕ) : ℝ) := by
  classical
  rw [Finset.card_filter, Nat.cast_sum]
  trans ∑ n ∈ Finset.Ioc 0 N, ∑ d ∈ Finset.Ioc 0 N, if d ^ 2 ∣ n then (μ d : ℝ) else 0
  · refine Finset.sum_congr rfl fun n hn => ?_
    obtain ⟨hp, hN⟩ := Finset.mem_Ioc.1 hn
    set r := Nat.floorRoot 2 n
    have hr : 0 < r := Nat.pos_of_ne_zero (Nat.floorRoot_ne_zero.2 ⟨by decide, hp.ne'⟩)
    have hsf : Squarefree n ↔ r = 1 :=
      ⟨fun h => Nat.isUnit_iff.1 (h r (by simpa [pow_two] using Nat.floorRoot_pow_dvd (n := 2) (a := n))),
       fun e d hd => Nat.isUnit_iff.2 (Nat.dvd_one.1 (e ▸ Nat.pow_dvd_iff_dvd_floorRoot.1 (by simpa [pow_two] using hd)))⟩
    have hf : (Finset.Ioc 0 N).filter (fun d => d ^ 2 ∣ n) = r.divisors := by
      ext d
      simp only [Finset.mem_filter, Finset.mem_Ioc, Nat.mem_divisors, Nat.pow_dvd_iff_dvd_floorRoot]
      exact ⟨fun h => ⟨h.2, hr.ne'⟩, fun h => ⟨⟨Nat.pos_of_dvd_of_pos h.1 hr,
        (Nat.le_of_dvd hr h.1).trans ((le_self_pow (by omega) (by decide : 2 ≠ 0)).trans
          ((Nat.le_of_dvd hp Nat.floorRoot_pow_dvd).trans hN))⟩, h.1⟩⟩
    rw [← Finset.sum_filter, hf]
    have hm := congrArg (fun g : ArithmeticFunction ℤ => g r) moebius_mul_coe_zeta
    rw [coe_mul_zeta_apply, one_apply] at hm
    simp only [hsf]
    exact_mod_cast hm.symm
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, Nat.Ioc_filter_dvd_card_eq_div, mul_comm]

theorem OMA.solution : type_of% @Erdos121.erdos_121.variants.two := by
  classical
  let f (N d : ℕ) : ℝ := (μ d : ℝ) * (((N / d ^ 2 : ℕ) : ℝ) / N)
  have hle (N d : ℕ) (hN : 0 < N) (hd : 0 < d) : ((N / d ^ 2 : ℕ) : ℝ) / N ≤ 1 / (d : ℝ) ^ 2 := by
    rw [div_le_iff₀ (Nat.cast_pos.2 hN), one_div_mul_eq_div]
    exact_mod_cast Nat.cast_div_le (m := N) (n := d ^ 2)
  have hpt (d : ℕ) : Tendsto (fun N => f N d) atTop (𝓝 ((μ d : ℝ) / (d : ℝ) ^ 2)) := by
    rcases eq_or_ne d 0 with rfl | hd
    · simp [f]
    · have hq : (0 : ℝ) < d ^ 2 := by positivity
      have hlo : Tendsto (fun N : ℕ => 1 / (d : ℝ) ^ 2 - 1 / N) atTop (𝓝 (1 / (d : ℝ) ^ 2)) := by
        convert (tendsto_const_nhds (x := 1 / (d : ℝ) ^ 2)).sub
          (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)) using 1; ring
      have hlim : Tendsto (fun N : ℕ => ((N / d ^ 2 : ℕ) : ℝ) / N) atTop (𝓝 (1 / (d : ℝ) ^ 2)) := by
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
        · filter_upwards [eventually_gt_atTop 0] with N hN
          have h1 : (N : ℝ) < (((N / d ^ 2 : ℕ) : ℝ) + 1) * (d : ℝ) ^ 2 := by
            exact_mod_cast (Nat.div_lt_iff_lt_mul (by positivity : 0 < d ^ 2)).1 (Nat.lt_succ_self _)
          have hN' : (0 : ℝ) < N := by exact_mod_cast hN
          rw [le_div_iff₀ hN', sub_mul, one_div_mul_eq_div, one_div_mul_cancel hN'.ne']
          linarith [(div_lt_iff₀ hq).2 h1]
        · filter_upwards [eventually_gt_atTop 0] with N hN using hle N d hN (Nat.pos_of_ne_zero hd)
      simpa only [f, mul_one_div] using hlim.const_mul (μ d : ℝ)
  have hdom : ∀ᶠ N : ℕ in atTop, ∀ d, ‖f N d‖ ≤ 1 / (d : ℝ) ^ 2 := by
    filter_upwards [eventually_gt_atTop 0] with N hN d
    rcases eq_or_ne d 0 with rfl | hd
    · simp [f]
    · have hμ : |(μ d : ℝ)| ≤ 1 := by exact_mod_cast (by rw [abs_moebius]; split_ifs <;> norm_num : |μ d| ≤ 1)
      have hnn : 0 ≤ ((N / d ^ 2 : ℕ) : ℝ) / N := by positivity
      change ‖(μ d : ℝ) * (((N / d ^ 2 : ℕ) : ℝ) / N)‖ ≤ _
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hnn]
      exact (mul_le_mul_of_nonneg_right hμ hnn).trans (by simpa only [one_mul] using hle N d hN (Nat.pos_of_ne_zero hd))
  have hlim := tendsto_tsum_of_dominated_convergence (Real.summable_one_div_nat_pow.2 (by decide)) hpt hdom
  have hsum : (∑' d : ℕ, (μ d : ℝ) / (d : ℝ) ^ 2) = 6 / Real.pi ^ 2 := by
    have hs : 1 < (2 : ℂ).re := by norm_num
    have h := ArithmeticFunction.LSeries_zeta_mul_Lseries_moebius hs
    rw [ArithmeticFunction.LSeries_zeta_eq_riemannZeta hs, riemannZeta_two] at h
    have hL : LSeries (fun d : ℕ => (μ d : ℂ)) 2 = ((∑' d : ℕ, (μ d : ℝ) / (d : ℝ) ^ 2 : ℝ) : ℂ) := by
      rw [Complex.ofReal_tsum, LSeries]; refine tsum_congr fun d => ?_
      rcases eq_or_ne d 0 with rfl | hd
      · simp
      · simp [LSeries.term_of_ne_zero hd]
    rw [show LSeries (fun d => (μ d : ℂ)) 2 = _ from hL] at h
    have hr : Real.pi ^ 2 / 6 * (∑' d : ℕ, (μ d : ℝ) / (d : ℝ) ^ 2) = 1 := by exact_mod_cast h
    exact (eq_div_iff (pow_ne_zero _ Real.pi_ne_zero)).2 (by nlinarith)
  have hcnt (N : ℕ) : (((Finset.Ioc 0 N).filter Squarefree).card : ℝ) / N = ∑' d, f N d := by
    rw [tsum_eq_sum (s := Finset.Ioc 0 N) fun d hd => ?_, sf_count, Finset.sum_div]
    · simp only [f, mul_div_assoc]
    · rcases eq_or_ne d 0 with rfl | h0
      · simp [f]
      · have hgt : N < d := by simp only [Finset.mem_Ioc, Nat.pos_of_ne_zero h0, true_and, not_le] at hd; exact hd
        simp [f, Nat.div_eq_of_lt (hgt.trans_le (le_self_pow (by omega) (by decide : 2 ≠ 0)))]
  simp_rw [← hcnt] at hlim
  rw [hsum] at hlim
  apply Asymptotics.isEquivalent_of_tendsto_one
  convert hlim.div_const (6 / Real.pi ^ 2) using 1
  · funext N; simp only [Pi.div_apply, sf_eq]; rw [div_div, mul_comm]
  · rw [div_self (by positivity : (6 / Real.pi ^ 2 : ℝ) ≠ 0)]
