import OMAStatements.S_oeis_a107742
import Mathlib

namespace Taub

open Finset Filter MeasureTheory
open scoped Topology Real

noncomputable def g (x : ℝ) : ℝ := Real.log (1 + Real.exp (-x))
noncomputable def κ : ℝ := π ^ 2 / 12

lemma κ_pos : 0 < κ := by unfold κ; positivity

lemma g_cont : Continuous g := by
  unfold g
  exact Continuous.log (by fun_prop) (fun x => by positivity)
lemma g_nonneg (x : ℝ) : 0 ≤ g x := Real.log_nonneg (by have := Real.exp_pos (-x); linarith)
lemma g_le (x : ℝ) : g x ≤ Real.exp (-x) := by
  have := Real.log_le_sub_one_of_pos (show 0 < 1 + Real.exp (-x) by positivity)
  unfold g; linarith
lemma g_anti : Antitone g := by
  intro a b h
  unfold g
  exact Real.log_le_log (by positivity) (by
    have := Real.exp_le_exp.2 (neg_le_neg h); linarith)
lemma g_le_log2 (x : ℝ) (hx : 0 ≤ x) : g x ≤ Real.log 2 := by
  have := g_anti hx
  refine this.trans (le_of_eq ?_)
  unfold g; norm_num

lemma exp_int : IntegrableOn (fun x : ℝ => Real.exp (-x)) (Set.Ioi 0) := integrableOn_exp_neg_Ioi 0

lemma g_int : IntegrableOn g (Set.Ioi 0) := by
  refine Integrable.mono' exp_int g_cont.aestronglyMeasurable ?_
  exact Eventually.of_forall fun x => by rw [Real.norm_of_nonneg (g_nonneg x)]; exact g_le x

lemma alt_sum : HasSum (fun m : ℕ => (-1 : ℝ) ^ m / ((m:ℝ) + 1) ^ 2) κ := by
  have h2 := hasSum_zeta_two
  have h1 : HasSum (fun m : ℕ => 1 / ((m:ℝ) + 1) ^ 2) (π ^ 2 / 6) := by
    have := (hasSum_nat_add_iff' 1).2 h2
    simpa using this
  have hs : Summable (fun m : ℕ => (-1 : ℝ) ^ m / ((m:ℝ) + 1) ^ 2) := by
    refine Summable.of_norm ?_
    refine h1.summable.congr fun m => ?_
    rw [norm_div, norm_pow, norm_neg, norm_one, one_pow, Real.norm_of_nonneg (by positivity)]
  -- difference = 2 * even-index part
  have hd : HasSum (fun m : ℕ => 1 / ((m:ℝ) + 1) ^ 2 - (-1 : ℝ) ^ m / ((m:ℝ) + 1) ^ 2)
      (π ^ 2 / 6 - ∑' m : ℕ, (-1 : ℝ) ^ m / ((m:ℝ) + 1) ^ 2) := h1.sub hs.hasSum
  have he : HasSum (fun m : ℕ => 1 / ((m:ℝ) + 1) ^ 2 - (-1 : ℝ) ^ m / ((m:ℝ) + 1) ^ 2)
      (0 + 1/2 * (π ^ 2 / 6)) := by
    refine HasSum.even_add_odd ?_ ?_
    · have : (fun k : ℕ => 1 / (((2 * k : ℕ) : ℝ) + 1) ^ 2 - (-1 : ℝ) ^ (2 * k) / (((2 * k : ℕ) : ℝ) + 1) ^ 2) =
          fun _ => 0 := by
        ext k; rw [pow_mul]; norm_num
      rw [this]; exact hasSum_zero
    · have e : (fun k : ℕ => 1 / (((2 * k + 1 : ℕ) : ℝ) + 1) ^ 2 -
          (-1 : ℝ) ^ (2 * k + 1) / (((2 * k + 1 : ℕ) : ℝ) + 1) ^ 2) = fun k : ℕ => 1/2 * (1 / ((k:ℝ) + 1) ^ 2) := by
        ext k
        have hp : (-1 : ℝ) ^ (2 * k + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
        rw [hp]
        have : (k:ℝ) + 1 ≠ 0 := by positivity
        push_cast
        rw [show (2 * (k:ℝ) + 1 + 1) = 2 * ((k:ℝ) + 1) by ring]
        field_simp; norm_num
      rw [e]; exact h1.mul_left (1/2)
  have := hd.unique he
  have hv : ∑' m : ℕ, (-1 : ℝ) ^ m / ((m:ℝ) + 1) ^ 2 = κ := by unfold κ; linarith
  rw [← hv]; exact hs.hasSum

lemma g_integral : ∫ x in Set.Ioi (0:ℝ), g x = κ := by
  have hF : ∀ m : ℕ, IntegrableOn (fun x : ℝ => (-1 : ℝ) ^ m * Real.exp (-((m:ℝ)+1) * x) / ((m:ℝ) + 1)) (Set.Ioi 0) := by
    intro m
    exact ((integrableOn_exp_mul_Ioi (show -((m:ℝ)+1) < 0 by
      have : (0:ℝ) ≤ m := by positivity
      linarith) 0).const_mul _).div_const _
  have hval : ∀ m : ℕ, ∫ x in Set.Ioi (0:ℝ), Real.exp (-((m:ℝ)+1) * x) = 1 / ((m:ℝ) + 1) := by
    intro m
    rw [integral_exp_mul_Ioi (by have : (0:ℝ) ≤ m := by positivity
                                 linarith)]
    rw [mul_zero, Real.exp_zero, neg_div_neg_eq]
  have h := hasSum_integral_of_summable_integral_norm hF (by
    have hsum : Summable (fun m : ℕ => 1 / ((m:ℝ) + 1) ^ 2) := by
      have := (hasSum_nat_add_iff' 1).2 hasSum_zeta_two
      simpa using this.summable
    refine hsum.congr fun m => ?_
    have e : ∀ x : ℝ, ‖(-1 : ℝ) ^ m * Real.exp (-((m:ℝ)+1) * x) / ((m:ℝ) + 1)‖ =
        Real.exp (-((m:ℝ)+1) * x) / ((m:ℝ) + 1) := by
      intro x
      rw [norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
        Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_of_nonneg (by positivity)]
    simp only [e]
    rw [integral_div, hval]
    field_simp)
  have e1 : ∀ m : ℕ, ∫ x in Set.Ioi (0:ℝ), (-1 : ℝ) ^ m * Real.exp (-((m:ℝ)+1) * x) / ((m:ℝ) + 1) =
      (-1 : ℝ) ^ m / ((m:ℝ) + 1) ^ 2 := by
    intro m
    rw [integral_div, integral_const_mul, hval]
    field_simp
  simp only [e1] at h
  have e2 : ∫ x in Set.Ioi (0:ℝ), ∑' m : ℕ, (-1 : ℝ) ^ m * Real.exp (-((m:ℝ)+1) * x) / ((m:ℝ) + 1) =
      ∫ x in Set.Ioi (0:ℝ), g x := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    have hx0 : 0 < x := hx
    have hlt : Real.exp (-x) < 1 := by
      rw [← Real.exp_zero]; exact Real.exp_lt_exp.2 (by linarith)
    have := Real.hasSum_pow_div_log_of_abs_lt_one (x := -Real.exp (-x)) (by
      rw [abs_neg, abs_of_pos (Real.exp_pos _)]; exact hlt)
    have h3 := this.neg
    rw [neg_neg, sub_neg_eq_add] at h3
    refine HasSum.tsum_eq ?_
    have e3 : (fun m : ℕ => (-1 : ℝ) ^ m * Real.exp (-((m:ℝ)+1) * x) / ((m:ℝ) + 1)) =
        fun m : ℕ => -((-Real.exp (-x)) ^ (m+1) / ((m:ℝ) + 1)) := by
      ext m
      rw [neg_pow (Real.exp (-x)) (m+1), ← Real.exp_nat_mul, pow_succ (-1 : ℝ)]
      push_cast
      rw [show ((m:ℝ)+1) * -x = -((m:ℝ)+1) * x by ring]; ring
    rw [e3]; exact h3
  rw [← e2]
  exact h.unique alt_sum

/-- sums over a progression -/
noncomputable def h (u : ℝ) (I : ℕ) : ℝ := ∑ i ∈ range I, g ((i+1 : ℕ) * u)

lemma scaled (u : ℝ) (hu : 0 < u) (a b : ℝ) : ∫ x in a..b, g (x * u) = (1/u) * ∫ x in (a*u)..(b*u), g x := by
  rw [intervalIntegral.integral_comp_mul_right _ hu.ne', smul_eq_mul, one_div]

lemma anti_scaled (u : ℝ) (hu : 0 < u) (s : Set ℝ) : AntitoneOn (fun x => g (x * u)) s :=
  fun a _ b _ hab => g_anti (mul_le_mul_of_nonneg_right hab hu.le)

lemma int_le_κ (a : ℝ) (ha : 0 ≤ a) : ∫ x in (0:ℝ)..a, g x ≤ κ := by
  rw [intervalIntegral.integral_of_le ha, ← g_integral]
  exact setIntegral_mono_set g_int (Eventually.of_forall fun x => g_nonneg x)
    (Set.Ioc_subset_Ioi_self.eventuallyLE)

lemma h_upper (u : ℝ) (hu : 0 < u) (I : ℕ) : h u I ≤ κ / u := by
  have := (anti_scaled u hu (Set.Icc 0 (0 + I))).sum_le_integral
  simp only [zero_add] at this
  unfold h
  refine this.trans ?_
  rw [scaled u hu, zero_mul, one_div, div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (int_le_κ _ (by positivity)) (by positivity)

lemma h_upper2 (u : ℝ) (hu : 1 ≤ u) (I : ℕ) : h u I ≤ 2 * Real.exp (-u) := by
  unfold h
  have e : ∀ i ∈ range I, g ((i+1 : ℕ) * u) ≤ Real.exp (-u) * (1/2) ^ i := by
    intro i _
    refine (g_le _).trans ?_
    have : Real.exp (-u) ≤ 1/2 := by
      have h1 := Real.add_one_le_exp u
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
      norm_num; linarith
    calc Real.exp (-((i+1 : ℕ) * u)) = Real.exp (-u) * Real.exp (-u) ^ i := by
          rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.exp_pos _).le this i) (Real.exp_pos _).le
  refine (sum_le_sum e).trans ?_
  rw [← mul_sum, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  have := Summable.sum_le_tsum (f := fun i : ℕ => ((1:ℝ)/2)^i) (range I) (fun i _ => by positivity)
    (summable_geometric_of_lt_one (by norm_num) (by norm_num))
  rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)] at this
  norm_num at this ⊢
  exact this

lemma h_lower (u : ℝ) (hu : 0 < u) (I : ℕ) : (κ - Real.exp (-((I+1) * u))) / u - Real.log 2 ≤ h u I := by
  have := (anti_scaled u hu (Set.Icc 1 (1 + I))).integral_le_sum
  have e : ∑ i ∈ range I, g ((1 + (i:ℝ)) * u) = h u I := by
    unfold h; exact sum_congr rfl fun i _ => by congr 2; push_cast; ring
  rw [e, scaled u hu, one_mul] at this
  refine le_trans ?_ this
  set v := (1 + (I:ℝ)) * u with hv
  have huv : u ≤ v := by rw [hv]; nlinarith [Nat.cast_nonneg (α := ℝ) I]
  have hg : ∀ a b, IntervalIntegrable g volume a b := fun a b => g_cont.intervalIntegrable a b
  have s1 : (∫ x in (0:ℝ)..u, g x) + ∫ x in u..v, g x = ∫ x in (0:ℝ)..v, g x :=
    intervalIntegral.integral_add_adjacent_intervals (hg _ _) (hg _ _)
  have s2 : (∫ x in (0:ℝ)..v, g x) + ∫ x in Set.Ioi v, g x = κ := by
    rw [← g_integral, intervalIntegral.integral_of_le (by linarith),
      ← setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi (g_int.mono_set Set.Ioc_subset_Ioi_self)
        (g_int.mono_set (Set.Ioi_subset_Ioi (by linarith))), Set.Ioc_union_Ioi_eq_Ioi (by linarith)]
  have s3 : ∫ x in (0:ℝ)..u, g x ≤ u * Real.log 2 := by
    have := intervalIntegral.integral_mono_on hu.le (hg 0 u) (intervalIntegrable_const (c := Real.log 2))
      (fun x hx => g_le_log2 x hx.1)
    rwa [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at this
  have s4 : ∫ x in Set.Ioi v, g x ≤ Real.exp (-v) := by
    rw [← integral_exp_neg_Ioi v]
    exact setIntegral_mono (g_int.mono_set (Set.Ioi_subset_Ioi (by linarith))) (integrableOn_exp_neg_Ioi v) g_le
  have e2 : ((I:ℝ)+1) * u = v := by rw [hv]; ring
  rw [e2]
  have : (κ - Real.exp (-v)) / u - Real.log 2 = (1/u) * (κ - Real.exp (-v) - u * Real.log 2) := by field_simp
  rw [this]
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

/-! ### the divisor-weighted sums -/

noncomputable def E (K : ℕ) (t : ℝ) : ℝ := ∑ k ∈ Icc 1 K, (Nat.divisors k).card * g (k * t)

lemma E_eq (K : ℕ) (t : ℝ) : E K t = ∑ j ∈ Icc 1 K, h (j * t) (K / j) := by
  unfold E
  have e1 : ∀ k ∈ Icc 1 K, ((Nat.divisors k).card : ℝ) * g (k * t) = ∑ j ∈ Icc 1 K, if j ∣ k then g (k * t) else 0 := by
    intro k hk
    obtain ⟨h1, h2⟩ := mem_Icc.1 hk
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    congr 3
    ext j
    simp only [Nat.mem_divisors, mem_filter, mem_Icc]
    constructor
    · rintro ⟨hd, _⟩
      exact ⟨⟨Nat.pos_of_dvd_of_pos hd h1, (Nat.le_of_dvd h1 hd).trans h2⟩, hd⟩
    · rintro ⟨_, hd⟩; exact ⟨hd, by omega⟩
  rw [sum_congr rfl e1, sum_comm]
  refine sum_congr rfl fun j hj => ?_
  obtain ⟨h1, h2⟩ := mem_Icc.1 hj
  rw [← sum_filter]
  unfold h
  symm
  refine sum_nbij (fun i => j * (i+1)) ?_ ?_ ?_ ?_
  · intro i hi
    have : i + 1 ≤ K / j := mem_range.1 hi
    have := (Nat.le_div_iff_mul_le h1).1 this
    simp only [mem_filter, mem_Icc]
    exact ⟨⟨Nat.mul_pos h1 (by omega), by linarith⟩, dvd_mul_right _ _⟩
  · intro a _ b _ hab
    have : j * (a+1) = j * (b+1) := hab
    have := Nat.eq_of_mul_eq_mul_left h1 this
    omega
  · intro k hk
    simp only [coe_filter, mem_Icc, Set.mem_setOf_eq] at hk
    obtain ⟨⟨k1, k2⟩, ⟨q, rfl⟩⟩ := hk
    have hq : 0 < q := Nat.pos_of_mul_pos_left (by linarith : 0 < j * q) |> fun _ => by
      rcases Nat.eq_zero_or_pos q with rfl | hq
      · simp at k1
      · exact hq
    refine ⟨q - 1, ?_, ?_⟩
    · simp only [coe_range, Set.mem_Iio]
      have : q ≤ K / j := (Nat.le_div_iff_mul_le h1).2 (by linarith)
      omega
    · simp only; rw [Nat.sub_add_cancel hq]
  · intro i _
    congr 1; push_cast; ring

lemma exp_sum (K : ℕ) (t : ℝ) (ht : 0 < t) : ∑ j ∈ Icc 1 K, Real.exp (-(j * t)) ≤ 1 / t := by
  have := (show AntitoneOn (fun x : ℝ => Real.exp (-(x * t))) (Set.Icc 0 (0 + K)) from
    fun a _ b _ hab => Real.exp_le_exp.2 (by nlinarith)).sum_le_integral
  simp only [zero_add] at this
  have e : ∑ j ∈ Icc 1 K, Real.exp (-(j * t)) = ∑ i ∈ range K, Real.exp (-(((i+1 : ℕ) : ℝ) * t)) := by
    rw [range_eq_Ico, sum_Ico_add' (fun j : ℕ => Real.exp (-((j:ℝ) * t))) 0 K 1]
    rfl
  rw [e]
  refine this.trans ?_
  have e2 : ∀ x : ℝ, Real.exp (-(x * t)) = Real.exp ((-t) * x) := fun x => by congr 1; ring
  simp only [e2]
  rw [intervalIntegral.integral_comp_mul_left (fun x => Real.exp x) (by linarith : (-t) ≠ 0), integral_exp,
    smul_eq_mul, mul_zero, Real.exp_zero]
  have hp := Real.exp_pos (-t * K)
  have e3 : (-t)⁻¹ * (Real.exp (-t * K) - 1) = (1 - Real.exp (-t * K)) / t := by
    rw [inv_neg]; field_simp; ring
  rw [e3]
  exact div_le_div_of_nonneg_right (by linarith) ht.le

lemma harm (m : ℕ) : ∑ j ∈ Icc 1 m, 1 / (j:ℝ) = (harmonic m : ℝ) := by
  rw [harmonic_eq_sum_Icc]; push_cast
  exact sum_congr rfl fun j _ => by rw [one_div]

lemma E_upper (K : ℕ) (t : ℝ) (ht : 0 < t) (ht1 : t ≤ 1) :
    E K t ≤ (1 / t) * (κ * (1 + Real.log (1 / t)) + 2) := by
  rw [E_eq]
  have hκ := κ_pos
  set J := ⌊1 / t⌋₊ with hJ
  have hJ1 : (J:ℝ) ≤ 1 / t := Nat.floor_le (by positivity)
  have hb : ∀ j ∈ Icc 1 K, h (j * t) (K / j) ≤ (if j ≤ J then κ / t * (1 / j) else 0) + 2 * Real.exp (-(j * t)) := by
    intro j hj
    have h1 : 1 ≤ j := (mem_Icc.1 hj).1
    have hj0 : (0:ℝ) < j := by exact_mod_cast h1
    have hx := Real.exp_pos (-((j:ℝ) * t))
    by_cases hc : j ≤ J
    · rw [if_pos hc]
      have := h_upper (j * t) (by positivity) (K / j)
      have e : κ / (j * t) = κ / t * (1 / j) := by field_simp
      rw [e] at this
      linarith
    · rw [if_neg hc, zero_add]
      refine h_upper2 _ ?_ _
      have : 1 / t < j := by
        have := Nat.lt_floor_add_one (1 / t)
        rw [← hJ] at this
        have h2 : ((J + 1 : ℕ) : ℝ) ≤ j := by exact_mod_cast (by omega : J + 1 ≤ j)
        push_cast at h2; linarith
      rw [div_lt_iff₀ ht] at this
      exact this.le
  refine (sum_le_sum hb).trans ?_
  rw [sum_add_distrib, ← mul_sum, ← sum_filter, ← mul_sum]
  have hs : ∑ j ∈ (Icc 1 K).filter (fun j => j ≤ J), 1 / (j:ℝ) ≤ 1 + Real.log (1 / t) := by
    calc _ ≤ ∑ j ∈ Icc 1 J, 1 / (j:ℝ) := by
          refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
          intro j hj
          simp only [mem_filter, mem_Icc] at hj ⊢
          omega
      _ = (harmonic J : ℝ) := harm J
      _ ≤ 1 + Real.log J := harmonic_le_one_add_log J
      _ ≤ _ := by
          have : 0 < J := Nat.floor_pos.2 (by rw [le_div_iff₀ ht]; linarith)
          have hJ0 : (0:ℝ) < J := by exact_mod_cast this
          have := Real.log_le_log hJ0 hJ1
          linarith
  have hx := exp_sum K t ht
  calc _ ≤ κ / t * (1 + Real.log (1 / t)) + 2 * (1 / t) :=
        add_le_add (mul_le_mul_of_nonneg_left hs (by positivity)) (by linarith)
    _ = _ := by ring

lemma E_lower (K : ℕ) (t : ℝ) (ht : 0 < t) (ht1 : t ≤ 1) (hK : 1 ≤ K * t) (hκK : Real.exp (-(K * t)) ≤ κ) :
    (1 / t) * ((κ - Real.exp (-(K * t))) * Real.log (1 / t) - 1) ≤ E K t := by
  rw [E_eq]
  set J := ⌊1 / t⌋₊ with hJ
  have hJ1 : (J:ℝ) ≤ 1 / t := Nat.floor_le (by positivity)
  have hJ2 : 1 / t < J + 1 := Nat.lt_floor_add_one _
  have hJK : J ≤ K := by
    have : (J:ℝ) ≤ K := hJ1.trans (by rw [div_le_iff₀ ht]; exact hK)
    exact_mod_cast this
  set ρ := κ - Real.exp (-(K * t)) with hρ
  have hρ0 : 0 ≤ ρ := by linarith
  have hb : ∀ j ∈ Icc 1 J, ρ / t * (1 / j) - Real.log 2 ≤ h (j * t) (K / j) := by
    intro j hj
    obtain ⟨h1, _⟩ := mem_Icc.1 hj
    have hj0 : (0:ℝ) < j := by exact_mod_cast h1
    refine le_trans ?_ (h_lower (j * t) (by positivity) (K / j))
    have hdiv : (K:ℝ) ≤ (((K / j : ℕ) : ℝ) + 1) * j := by
      have := Nat.lt_div_mul_add (a := K) h1
      have h3 : K ≤ (K / j + 1) * j := by rw [add_mul, one_mul]; omega
      exact_mod_cast h3
    have : Real.exp (-((((K / j : ℕ) : ℝ) + 1) * (j * t))) ≤ Real.exp (-(K * t)) := by
      apply Real.exp_le_exp.2
      have := mul_le_mul_of_nonneg_right hdiv ht.le
      linarith
    have e : ρ / t * (1 / j) = ρ / (j * t) := by field_simp
    rw [e]
    have := div_le_div_of_nonneg_right (show ρ ≤ κ - Real.exp (-((((K / j : ℕ) : ℝ) + 1) * (j * t))) by linarith)
      (show (0:ℝ) ≤ j * t by positivity)
    linarith
  have hsub : ∑ j ∈ Icc 1 J, h (j * t) (K / j) ≤ ∑ j ∈ Icc 1 K, h (j * t) (K / j) := by
    refine sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc le_rfl hJK) fun j _ _ => ?_
    unfold h; exact sum_nonneg fun _ _ => g_nonneg _
  refine le_trans ?_ ((sum_le_sum hb).trans hsub)
  rw [sum_sub_distrib, ← mul_sum, harm, sum_const, Nat.card_Icc, nsmul_eq_mul, Nat.add_sub_cancel]
  have hlog : Real.log (1 / t) ≤ (harmonic J : ℝ) := by
    refine le_trans ?_ (log_add_one_le_harmonic J)
    exact Real.log_le_log (by positivity) (by push_cast; linarith)
  have h1 : ρ / t * Real.log (1 / t) ≤ ρ / t * (harmonic J : ℝ) := mul_le_mul_of_nonneg_left hlog (by positivity)
  have h2 : (J:ℝ) * Real.log 2 ≤ 1 / t * 1 := by
    refine mul_le_mul hJ1 ?_ (Real.log_nonneg (by norm_num)) (by positivity)
    have := Real.log_two_lt_d9; linarith
  calc _ = ρ / t * Real.log (1 / t) - 1 / t * 1 := by ring
    _ ≤ _ := by linarith


/-! ### polynomials -/

open Polynomial in
noncomputable def A (n : ℕ) : ℕ[X] := (range (n+1)).prod fun k => ((1 : ℕ[X]) + X ^ (k+1)) ^ (Nat.divisors (k+1)).card
open Polynomial in
noncomputable def Q (n : ℕ) : ℕ[X] := (range (n+1)).prod fun k => ((1 : ℕ[X]) + X ^ (k+1)) ^ ((Nat.divisors (k+1)).card - 1)
open Polynomial in
noncomputable def R (n : ℕ) : ℕ[X] := (range (n+1)).prod fun k => ((1 : ℕ[X]) + X ^ (k+1))

lemma A_eq (n : ℕ) : A n = Q n * R n := by
  unfold A Q R
  rw [← prod_mul_distrib]
  refine prod_congr rfl fun k _ => ?_
  have : 0 < (Nat.divisors (k+1)).card := card_pos.2 ⟨1, by simp⟩
  rw [← pow_succ, Nat.sub_add_cancel this]

open Polynomial in
lemma R_coeff (n m : ℕ) (hm : m ≤ n) : 1 ≤ (R n).coeff m := by
  have h0 : ∀ S : Finset ℕ, (S.prod fun k => ((1 : ℕ[X]) + X ^ (k+1))).coeff 0 = 1 := by
    intro S
    rw [coeff_zero_prod]
    exact prod_eq_one fun k _ => by simp
  rcases Nat.eq_zero_or_pos m with rfl | hpos
  · unfold R; rw [h0]
  · unfold R
    rw [← mul_prod_erase (range (n+1)) _ (mem_range.2 (show m - 1 < n + 1 by omega)), Nat.sub_add_cancel hpos,
      add_mul, one_mul, coeff_add]
    have := coeff_X_pow_mul (((range (n+1)).erase (m-1)).prod fun k => ((1 : ℕ[X]) + X ^ (k+1))) m 0
    rw [zero_add, h0] at this
    omega

lemma coeff_le (n m : ℕ) (hm : m ≤ n) : (Q n).coeff m ≤ (A n).coeff n := by
  rw [A_eq, Polynomial.coeff_mul]
  have hmem : (m, n - m) ∈ antidiagonal n := by rw [HasAntidiagonal.mem_antidiagonal]; simp only; omega
  have := single_le_sum (f := fun x : ℕ × ℕ => (Q n).coeff x.1 * (R n).coeff x.2) (fun _ _ => Nat.zero_le _) hmem
  refine le_trans ?_ this
  exact Nat.le_mul_of_pos_right _ (R_coeff n (n-m) (by omega))

open Polynomial in
noncomputable def ev (p : ℕ[X]) (t : ℝ) : ℝ := (p.map (Nat.castRingHom ℝ)).eval (Real.exp (-t))

open Polynomial in
lemma ev_sum (p : ℕ[X]) (t : ℝ) : ev p t = ∑ m ∈ range (p.natDegree + 1), (p.coeff m : ℝ) * Real.exp (-(m * t)) := by
  unfold ev
  rw [eval_map, eval₂_eq_sum_range]
  refine sum_congr rfl fun m _ => ?_
  rw [← Real.exp_nat_mul]
  simp only [eq_natCast]
  congr 2; ring

open Polynomial in
lemma ev_prod (e : ℕ → ℕ) (n : ℕ) (t : ℝ) :
    ev ((range (n+1)).prod fun k => ((1 : ℕ[X]) + X ^ (k+1)) ^ e (k+1)) t =
    ∏ k ∈ range (n+1), (1 + Real.exp (-((k+1 : ℕ) * t))) ^ e (k+1) := by
  unfold ev
  rw [Polynomial.map_prod, eval_prod]
  refine prod_congr rfl fun k _ => ?_
  simp only [Polynomial.map_pow, Polynomial.map_add, Polynomial.map_one, Polynomial.map_X, eval_pow, eval_add,
    eval_one, eval_X]
  rw [← Real.exp_nat_mul]
  congr 3; ring

lemma ev_pos (e : ℕ → ℕ) (n : ℕ) (t : ℝ) :
    0 < ∏ k ∈ range (n+1), (1 + Real.exp (-((k+1 : ℕ) * t))) ^ e (k+1) :=
  prod_pos fun k _ => by positivity

lemma Q_pos (n : ℕ) (t : ℝ) : 0 < ev (Q n) t := by
  unfold Q; rw [ev_prod (fun k => (Nat.divisors k).card - 1)]; exact ev_pos (fun k => (Nat.divisors k).card - 1) _ _

lemma icc1 (f : ℕ → ℝ) (n : ℕ) : ∑ k ∈ Icc 1 n, f k = ∑ k ∈ range n, f (k+1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_Icc_succ_top (by omega), ih, sum_range_succ]

lemma log_prod (e : ℕ → ℕ) (n : ℕ) (t : ℝ) :
    Real.log (∏ k ∈ range (n+1), (1 + Real.exp (-((k+1 : ℕ) * t))) ^ e (k+1)) =
    ∑ k ∈ Icc 1 (n+1), (e k : ℝ) * g (k * t) := by
  rw [Real.log_prod (fun k _ => by positivity), icc1]
  refine sum_congr rfl fun k _ => ?_
  rw [Real.log_pow]; rfl

lemma logA (n : ℕ) (t : ℝ) : Real.log (ev (A n) t) = E (n+1) t := by
  unfold A; rw [ev_prod (fun k => (Nat.divisors k).card), log_prod (fun k => (Nat.divisors k).card)]; rfl

lemma logQ (n : ℕ) (t : ℝ) : Real.log (ev (Q n) t) = E (n+1) t - h t (n+1) := by
  unfold Q; rw [ev_prod (fun k => (Nat.divisors k).card - 1), log_prod (fun k => (Nat.divisors k).card - 1)]
  unfold E h
  rw [← icc1 (fun k => g (k * t)), ← sum_sub_distrib]
  refine sum_congr rfl fun k hk => ?_
  have h1 := (mem_Icc.1 hk).1
  have : 0 < (Nat.divisors k).card := card_pos.2 ⟨1, by simp; omega⟩
  rw [Nat.cast_sub this]; push_cast; ring

lemma a_eq (n : ℕ) : OMA.S_oeis_a107742.a n = (A n).coeff n := rfl

lemma a_pos (n : ℕ) : 1 ≤ (A n).coeff n := by
  have h0 := coeff_le n 0 (by omega)
  have : (Q n).coeff 0 = 1 := by
    unfold Q
    rw [Polynomial.coeff_zero_prod]
    refine prod_eq_one fun k _ => ?_
    rw [Polynomial.coeff_zero_eq_eval_zero]
    simp
  omega

/-- upper bound for the coefficient -/
lemma a_upper (n : ℕ) (t : ℝ) : Real.log ((A n).coeff n) ≤ E (n+1) t + n * t := by
  have hA : 0 < ev (A n) t := by unfold A; rw [ev_prod (fun k => (Nat.divisors k).card)]; exact ev_pos (fun k => (Nat.divisors k).card) _ _
  have h1 : ((A n).coeff n : ℝ) * Real.exp (-(n * t)) ≤ ev (A n) t := by
    rw [ev_sum]
    by_cases hn : n ∈ range ((A n).natDegree + 1)
    · exact single_le_sum (f := fun m : ℕ => ((A n).coeff m : ℝ) * Real.exp (-(m * t)))
        (fun _ _ => by positivity) hn
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by simpa using hn)]
      simp only [Nat.cast_zero, zero_mul]
      exact sum_nonneg fun _ _ => by positivity
  have ha : (0:ℝ) < (A n).coeff n := by exact_mod_cast a_pos n
  have h2 := Real.log_le_log (by positivity) h1
  rw [Real.log_mul ha.ne' (Real.exp_pos _).ne', Real.log_exp, logA] at h2
  linarith

/-- three-way split -/
lemma split (n : ℕ) (T T1 T2 M : ℝ) (h1 : T1 ≤ T) (h2 : T ≤ T2) (hT : 0 ≤ T) :
    ev (Q n) T ≤ Real.exp (-((T - T1) * n)) * ev (Q n) T1 + Real.exp ((T2 - T) * M) * ev (Q n) T2
      + (n+1) * ((A n).coeff n : ℝ) * Real.exp (-(M * T)) := by
  set b : ℕ → ℝ := fun m => ((Q n).coeff m : ℝ) with hb
  have hb0 : ∀ m, 0 ≤ b m := fun m => by rw [hb]; positivity
  have hterm : ∀ m : ℕ, b m * Real.exp (-(m * T)) ≤
      Real.exp (-((T - T1) * n)) * (b m * Real.exp (-(m * T1))) +
      Real.exp ((T2 - T) * M) * (b m * Real.exp (-(m * T2))) +
      (if m ≤ n then ((A n).coeff n : ℝ) * Real.exp (-(M * T)) else 0) := by
    intro m
    have p1 : 0 ≤ Real.exp (-((T - T1) * n)) * (b m * Real.exp (-(m * T1))) :=
      mul_nonneg (Real.exp_pos _).le (mul_nonneg (hb0 m) (Real.exp_pos _).le)
    have p2 : 0 ≤ Real.exp ((T2 - T) * M) * (b m * Real.exp (-(m * T2))) :=
      mul_nonneg (Real.exp_pos _).le (mul_nonneg (hb0 m) (Real.exp_pos _).le)
    by_cases hm : m ≤ n
    · rw [if_pos hm]
      have p3 : (0:ℝ) ≤ ((A n).coeff n : ℝ) * Real.exp (-(M * T)) := by positivity
      by_cases hM : (m:ℝ) ≤ M
      · have : b m * Real.exp (-(m * T)) ≤ Real.exp ((T2 - T) * M) * (b m * Real.exp (-(m * T2))) := by
          rw [mul_left_comm, ← Real.exp_add]
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (hb0 m)
          nlinarith
        linarith
      · have : b m * Real.exp (-(m * T)) ≤ ((A n).coeff n : ℝ) * Real.exp (-(M * T)) := by
          refine mul_le_mul ?_ (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (by positivity)
          · rw [hb]; simp only; exact_mod_cast coeff_le n m hm
          · have := mul_le_mul_of_nonneg_right (not_le.1 hM).le hT
            linarith
        linarith
    · rw [if_neg hm, add_zero]
      have hmn : (n:ℝ) ≤ m := by exact_mod_cast (by omega : n ≤ m)
      have : b m * Real.exp (-(m * T)) ≤ Real.exp (-((T - T1) * n)) * (b m * Real.exp (-(m * T1))) := by
        rw [mul_left_comm, ← Real.exp_add]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (hb0 m)
        nlinarith
      linarith
  rw [ev_sum, ev_sum, ev_sum]
  refine (sum_le_sum fun m _ => hterm m).trans ?_
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum]
  refine add_le_add le_rfl ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  have : ((range ((Q n).natDegree + 1)).filter (fun m => m ≤ n)).card ≤ n + 1 := by
    rw [← card_range (n+1)]
    refine card_le_card fun m hm => ?_
    have := (mem_filter.1 hm).2
    exact mem_range.2 (by omega)
  exact_mod_cast this

/-! ### scaling -/

noncomputable def t0 (n : ℕ) : ℝ := Real.sqrt (κ * Real.log n / (2 * n))
noncomputable def w (n : ℕ) : ℝ := Real.sqrt (κ * Real.log n * n / 2)

lemma Lpos (n : ℕ) (hn : 2 ≤ n) : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn)

lemma t0_pos (n : ℕ) (hn : 2 ≤ n) : 0 < t0 n := by
  have := Lpos n hn
  have := κ_pos
  have : (0:ℝ) < n := by positivity
  unfold t0; positivity

lemma w_pos (n : ℕ) (hn : 2 ≤ n) : 0 < w n := by
  have := Lpos n hn
  have := κ_pos
  have : (0:ℝ) < n := by positivity
  unfold w; positivity

lemma t0_n (n : ℕ) (hn : 2 ≤ n) : t0 n * n = w n := by
  have := Lpos n hn
  have := κ_pos
  have hn0 : (0:ℝ) < n := by positivity
  unfold t0 w
  rw [show κ * Real.log n * n / 2 = (κ * Real.log n / (2 * n)) * (n:ℝ) ^ 2 by field_simp,
    Real.sqrt_mul (by positivity), Real.sqrt_sq hn0.le]

lemma t0_w (n : ℕ) (hn : 2 ≤ n) : t0 n * w n = κ * Real.log n / 2 := by
  have h0 := Lpos n hn
  have := κ_pos
  have hn0 : (0:ℝ) < n := by positivity
  rw [← t0_n n hn]
  have : t0 n * t0 n = κ * Real.log n / (2 * n) := by unfold t0; exact Real.mul_self_sqrt (by positivity)
  rw [← mul_assoc, this]; field_simp

lemma L_atTop : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

lemma w_atTop : Tendsto w atTop atTop := by
  have h1 : Tendsto (fun n : ℕ => κ * Real.log n * n / 2) atTop atTop :=
    ((L_atTop.const_mul_atTop κ_pos).atTop_mul_atTop₀ tendsto_natCast_atTop_atTop).atTop_div_const (by norm_num)
  exact Real.tendsto_sqrt_atTop.comp h1

lemma t0_zero : Tendsto t0 atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ => κ / 2 * (Real.log n / n)) atTop (𝓝 (κ / 2 * 0)) := by
    have := (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero).comp (tendsto_natCast_atTop_atTop (R := ℝ))
    exact this.const_mul _
  have h2 := (Real.continuous_sqrt.tendsto _).comp h1
  rw [mul_zero, Real.sqrt_zero] at h2
  refine h2.congr fun n => ?_
  simp only [Function.comp, t0]
  congr 1
  rw [div_mul_div_comm]

lemma invL : Tendsto (fun n : ℕ => 1 / Real.log n) atTop (𝓝 0) := L_atTop.const_div_atTop 1

lemma loglog : Tendsto (fun n : ℕ => Real.log (Real.log n) / Real.log n) atTop (𝓝 0) :=
  (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero).comp L_atTop

lemma ell (c : ℝ) (hc : 0 < c) : Tendsto (fun n : ℕ => Real.log (1 / (c * t0 n)) / Real.log n) atTop (𝓝 (1/2)) := by
  have h1 := (((invL.const_mul (-Real.log c - 1/2 * Real.log (κ/2))).sub (loglog.const_mul (1/2))).add_const (1/2))
  norm_num at h1
  refine Tendsto.congr' ?_ (by norm_num; exact h1)
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hL := Lpos n hn
  have hκ := κ_pos
  have hn0 : (0:ℝ) < n := by positivity
  have ht := t0_pos n hn
  have e : Real.log (t0 n) = 1/2 * (Real.log (κ/2) + Real.log (Real.log n) - Real.log n) := by
    unfold t0
    rw [Real.log_sqrt (by positivity), show κ * Real.log n / (2 * n) = (κ/2) * Real.log n / n by field_simp,
      Real.log_div (by positivity) hn0.ne', Real.log_mul (by positivity) hL.ne']
    ring
  rw [show Real.log (1 / (c * t0 n)) = -Real.log (c * t0 n) by rw [one_div, Real.log_inv],
    Real.log_mul hc.ne' ht.ne', e]
  field_simp
  ring

lemma conv (c : ℝ) (hc : 0 < c) : Tendsto (fun n => E (n+1) (c * t0 n) / w n) atTop (𝓝 (1/c)) ∧
    Tendsto (fun n => Real.log (ev (Q n) (c * t0 n)) / w n) atTop (𝓝 (1/c)) := by
  have hκ := κ_pos
  have hl := ell c hc
  have hup : Tendsto (fun n : ℕ => 2 / (c * κ) * (κ * (1 / Real.log n + Real.log (1 / (c * t0 n)) / Real.log n)
      + 2 * (1 / Real.log n))) atTop (𝓝 (1/c)) := by
    have := (((invL.add hl).const_mul κ).add (invL.const_mul 2)).const_mul (2 / (c * κ))
    have e : 2 / (c * κ) * (κ * (0 + 1/2) + 2 * 0) = 1/c := by field_simp; ring
    rwa [e] at this
  have hexp : Tendsto (fun n : ℕ => Real.exp (-(((n+1 : ℕ) : ℝ) * (c * t0 n)))) atTop (𝓝 0) := by
    refine Real.tendsto_exp_neg_atTop_nhds_zero.comp ?_
    refine tendsto_atTop_mono' atTop ?_ (w_atTop.const_mul_atTop hc)
    filter_upwards [eventually_ge_atTop 2] with n hn
    have := t0_pos n hn
    rw [← t0_n n hn]; push_cast; nlinarith
  have hlo : Tendsto (fun n : ℕ => 2 / (c * κ) * ((κ - Real.exp (-(((n+1 : ℕ) : ℝ) * (c * t0 n)))) *
      (Real.log (1 / (c * t0 n)) / Real.log n) - (1 + κ) * (1 / Real.log n))) atTop (𝓝 (1/c)) := by
    have := (((hexp.const_sub κ).mul hl).sub (invL.const_mul (1 + κ))).const_mul (2 / (c * κ))
    have e : 2 / (c * κ) * ((κ - 0) * (1/2) - (1 + κ) * 0) = 1/c := by field_simp; ring
    rwa [e] at this
  have ht1 : ∀ᶠ n in atTop, c * t0 n ≤ 1 := by
    have := t0_zero.const_mul c
    rw [mul_zero] at this
    filter_upwards [this.eventually (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))] with n hn using hn.le
  have hK1 : ∀ᶠ n : ℕ in atTop, 1 ≤ ((n+1 : ℕ) : ℝ) * (c * t0 n) := by
    filter_upwards [(w_atTop.const_mul_atTop hc).eventually_ge_atTop 1, eventually_ge_atTop 2] with n h1 hn
    have := t0_pos n hn
    rw [← t0_n n hn] at h1; push_cast; nlinarith
  have hK2 : ∀ᶠ n : ℕ in atTop, Real.exp (-(((n+1 : ℕ) : ℝ) * (c * t0 n))) ≤ κ := by
    filter_upwards [hexp.eventually (gt_mem_nhds hκ)] with n hn using hn.le
  have key : ∀ n, 2 ≤ n → ∀ y, (1 / (c * t0 n) * y) / w n = 2 / (c * κ) * (y / Real.log n) := by
    intro n hn y
    have h1 := t0_w n hn
    have h2 := Lpos n hn
    have h3 := t0_pos n hn
    have h4 := w_pos n hn
    have : Real.log n = 2 * (t0 n * w n) / κ := by rw [h1]; field_simp
    rw [this]; field_simp
  have U : ∀ᶠ n in atTop, E (n+1) (c * t0 n) / w n ≤ 2 / (c * κ) * (κ * (1 / Real.log n +
      Real.log (1 / (c * t0 n)) / Real.log n) + 2 * (1 / Real.log n)) := by
    filter_upwards [ht1, eventually_ge_atTop 2] with n h1 hn
    have h3 := t0_pos n hn
    have := div_le_div_of_nonneg_right (E_upper (n+1) (c * t0 n) (by positivity) h1) (w_pos n hn).le
    rw [key n hn] at this
    refine this.trans (le_of_eq ?_)
    have := (Lpos n hn).ne'
    field_simp
  have Lw : ∀ᶠ n in atTop, 2 / (c * κ) * ((κ - Real.exp (-(((n+1 : ℕ) : ℝ) * (c * t0 n)))) *
      (Real.log (1 / (c * t0 n)) / Real.log n) - (1 + κ) * (1 / Real.log n)) ≤
      Real.log (ev (Q n) (c * t0 n)) / w n := by
    filter_upwards [ht1, hK1, hK2, eventually_ge_atTop 2] with n h1 h2 h2' hn
    have h3 := t0_pos n hn
    have a1 := E_lower (n+1) (c * t0 n) (by positivity) h1 h2 h2'
    have a2 := h_upper (c * t0 n) (by positivity) (n+1)
    have a3 : 1 / (c * t0 n) * ((κ - Real.exp (-(((n+1 : ℕ) : ℝ) * (c * t0 n)))) * Real.log (1 / (c * t0 n)) - (1 + κ)) ≤
        Real.log (ev (Q n) (c * t0 n)) := by
      rw [logQ]
      have : κ / (c * t0 n) = 1 / (c * t0 n) * κ := by ring
      rw [this] at a2
      linarith
    have := div_le_div_of_nonneg_right a3 (w_pos n hn).le
    rw [key n hn] at this
    refine le_trans (le_of_eq ?_) this
    have := (Lpos n hn).ne'
    field_simp
  have QE : ∀ᶠ n in atTop, Real.log (ev (Q n) (c * t0 n)) / w n ≤ E (n+1) (c * t0 n) / w n := by
    filter_upwards [eventually_ge_atTop 2] with n hn
    refine div_le_div_of_nonneg_right ?_ (w_pos n hn).le
    rw [logQ]
    have : 0 ≤ h (c * t0 n) (n+1) := sum_nonneg fun _ _ => g_nonneg _
    linarith
  constructor
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hup ?_ U
    filter_upwards [Lw, QE] with n a b using a.trans b
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hup Lw ?_
    filter_upwards [U, QE] with n a b using b.trans a

/-- if the log-ratio has negative limit (per w) then the quantity is eventually at most a third -/
lemma third (u v : ℕ → ℝ) (hv : ∀ n, 0 < v n) (hu : ∀ n, 0 < u n) (l : ℝ) (hl : l < 0)
    (h : Tendsto (fun n => (Real.log (u n) - Real.log (v n)) / w n) atTop (𝓝 l)) :
    ∀ᶠ n in atTop, u n ≤ v n / 3 := by
  have h1 : Tendsto (fun n => (Real.log (u n) - Real.log (v n)) / w n * w n) atTop atBot :=
    h.neg_mul_atTop hl w_atTop
  filter_upwards [h1.eventually_le_atBot (-Real.log 3), eventually_ge_atTop 2] with n hn h2
  rw [div_mul_cancel₀ _ (w_pos n h2).ne'] at hn
  have : Real.log (u n) ≤ Real.log (v n / 3) := by
    rw [Real.log_div (hv n).ne' (by norm_num)]; linarith
  exact (Real.log_le_log_iff (hu n) (by have := hv n; positivity)).1 this

lemma lower (δ : ℝ) (hδ : 0 < δ) (c : ℝ) (hc : c < 1 / (1 + δ) + 1 / (1 + δ) ^ 3) :
    ∀ᶠ n in atTop, c < Real.log ((A n).coeff n) / w n := by
  have hd : 0 < 1 + δ := by linarith
  have q1 := (conv (1 + δ) hd).2
  have q0 := (conv 1 one_pos).2
  have q2 := (conv ((1 + δ) ^ 2) (by positivity)).2
  -- first tail
  have T1 : ∀ᶠ n in atTop, Real.exp (-(δ * w n)) * ev (Q n) (1 * t0 n) ≤ ev (Q n) ((1 + δ) * t0 n) / 3 := by
    refine third _ _ (fun n => Q_pos n _) (fun n => mul_pos (Real.exp_pos _) (Q_pos n _))
      (-δ + 1 / 1 - 1 / (1 + δ)) ?_ ?_
    · have : 1 - δ ^ 2 < 1 := by nlinarith
      have e : -δ + 1 / 1 - 1 / (1 + δ) = -(δ ^ 2) / (1 + δ) := by field_simp; ring
      rw [e]; exact div_neg_of_neg_of_pos (by nlinarith) hd
    · refine ((q0.const_add (-δ)).sub q1).congr' ?_
      filter_upwards [eventually_ge_atTop 2] with n hn
      rw [Real.log_mul (Real.exp_pos _).ne' (Q_pos n _).ne', Real.log_exp]
      have := (w_pos n hn).ne'
      field_simp
  have T2 : ∀ᶠ n in atTop, Real.exp (δ / (1 + δ) ^ 3 * w n) * ev (Q n) ((1 + δ) ^ 2 * t0 n) ≤
      ev (Q n) ((1 + δ) * t0 n) / 3 := by
    refine third _ _ (fun n => Q_pos n _) (fun n => mul_pos (Real.exp_pos _) (Q_pos n _))
      (δ / (1 + δ) ^ 3 + 1 / (1 + δ) ^ 2 - 1 / (1 + δ)) ?_ ?_
    · have e : δ / (1 + δ) ^ 3 + 1 / (1 + δ) ^ 2 - 1 / (1 + δ) = -(δ ^ 2) / (1 + δ) ^ 3 := by field_simp; ring
      rw [e]; exact div_neg_of_neg_of_pos (by nlinarith) (by positivity)
    · refine ((q2.const_add (δ / (1 + δ) ^ 3)).sub q1).congr' ?_
      filter_upwards [eventually_ge_atTop 2] with n hn
      rw [Real.log_mul (Real.exp_pos _).ne' (Q_pos n _).ne', Real.log_exp]
      have := (w_pos n hn).ne'
      field_simp
  have hlow : Tendsto (fun n => Real.log (ev (Q n) ((1 + δ) * t0 n)) / w n + 1 / (1 + δ) ^ 3 - 6 / κ * t0 n) atTop
      (𝓝 (1 / (1 + δ) + 1 / (1 + δ) ^ 3)) := by
    have := (q1.add_const (1 / (1 + δ) ^ 3)).sub (t0_zero.const_mul (6 / κ))
    rwa [mul_zero, sub_zero] at this
  filter_upwards [T1, T2, hlow.eventually (lt_mem_nhds hc), eventually_ge_atTop 3] with n h1 h2 h3 hn
  have hn2 : 2 ≤ n := by omega
  have ht := t0_pos n hn2
  have hw := w_pos n hn2
  have hκ := κ_pos
  have hn0 : (0:ℝ) < n := by positivity
  refine h3.trans_le ?_
  have hs := split n ((1 + δ) * t0 n) (1 * t0 n) ((1 + δ) ^ 2 * t0 n) (n / (1 + δ) ^ 4)
    (by nlinarith) (by nlinarith [mul_pos hδ ht, mul_pos (mul_pos hδ hδ) ht]) (by positivity)
  have e1 : ((1 + δ) * t0 n - 1 * t0 n) * n = δ * w n := by rw [← t0_n n hn2]; ring
  have e2 : ((1 + δ) ^ 2 * t0 n - (1 + δ) * t0 n) * (n / (1 + δ) ^ 4) = δ / (1 + δ) ^ 3 * w n := by
    rw [← t0_n n hn2]; field_simp; ring
  have e3 : n / (1 + δ) ^ 4 * ((1 + δ) * t0 n) = 1 / (1 + δ) ^ 3 * w n := by
    rw [← t0_n n hn2]; field_simp
  rw [e1, e2, e3] at hs
  have hq := Q_pos n ((1 + δ) * t0 n)
  have hmid : ev (Q n) ((1 + δ) * t0 n) ≤ (3 * (n + 1)) * ((A n).coeff n : ℝ) * Real.exp (-(1 / (1 + δ) ^ 3 * w n)) := by
    linarith
  have ha : (0:ℝ) < (A n).coeff n := by exact_mod_cast a_pos n
  have hl := Real.log_le_log hq hmid
  rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_mul (by positivity) ha.ne', Real.log_exp] at hl
  have hlog3 : Real.log (3 * ((n:ℝ) + 1)) ≤ 3 * Real.log n := by
    rw [show (3:ℝ) * Real.log n = Real.log ((n:ℝ) ^ 3) by rw [Real.log_pow]; norm_num]
    refine Real.log_le_log (by positivity) ?_
    have : (3:ℝ) ≤ n := by exact_mod_cast hn
    nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ n - 3) hn0.le, mul_nonneg (by linarith : (0:ℝ) ≤ n - 3) (sq_nonneg (n:ℝ))]
  have hLw : Real.log n = 2 / κ * t0 n * w n := by
    have := t0_w n hn2
    rw [mul_assoc, this]; field_simp
  rw [le_div_iff₀ hw]
  have : (Real.log (ev (Q n) ((1 + δ) * t0 n)) / w n + 1 / (1 + δ) ^ 3 - 6 / κ * t0 n) * w n =
      Real.log (ev (Q n) ((1 + δ) * t0 n)) + 1 / (1 + δ) ^ 3 * w n - 3 * (2 / κ * t0 n * w n) := by
    field_simp
    ring
  rw [this, ← hLw]
  linarith

theorem limit : Tendsto (fun n => Real.log ((A n).coeff n) / w n) atTop (𝓝 2) := by
  rw [tendsto_order]
  constructor
  · intro c hc
    have hcont : Tendsto (fun δ : ℝ => 1 / (1 + δ) + 1 / (1 + δ) ^ 3) (𝓝[>] 0) (𝓝 2) := by
      have : ContinuousAt (fun δ : ℝ => 1 / (1 + δ) + 1 / (1 + δ) ^ 3) 0 := by
        refine ContinuousAt.add ?_ ?_
        · exact ContinuousAt.div continuousAt_const (by fun_prop) (by norm_num)
        · exact ContinuousAt.div continuousAt_const (by fun_prop) (by norm_num)
      have h : Tendsto (fun δ : ℝ => 1 / (1 + δ) + 1 / (1 + δ) ^ 3) (𝓝 0) (𝓝 (1 / (1 + 0) + 1 / (1 + 0) ^ 3)) :=
        this.tendsto
      rw [show (1:ℝ) / (1 + 0) + 1 / (1 + 0) ^ 3 = 2 by norm_num] at h
      exact h.mono_left nhdsWithin_le_nhds
    obtain ⟨δ, h1, h2⟩ := ((hcont.eventually (lt_mem_nhds hc)).and self_mem_nhdsWithin).exists
    exact lower δ h2 c h1
  · intro c hc
    have q := ((conv 1 one_pos).1).add_const 1
    norm_num at q
    filter_upwards [q.eventually (gt_mem_nhds hc), eventually_ge_atTop 2] with n h1 hn
    refine lt_of_le_of_lt ?_ h1
    have hw := w_pos n hn
    have := a_upper n (t0 n)
    rw [div_le_iff₀ hw, add_mul, one_mul, div_mul_cancel₀ _ hw.ne']
    rw [← t0_n n hn]; linarith

end Taub

open Taub Filter in
theorem OMA.solution : type_of% @OMA.S_oeis_a107742.main := by
  have h := limit.mul_const (Real.pi / 2)
  rw [show (2:ℝ) * (Real.pi / 2) = Real.pi by ring] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hL := Lpos n hn
  have hn0 : (0:ℝ) < n := by positivity
  have hw : w n = Real.pi / 2 * Real.sqrt ((n:ℝ) * Real.log n / 6) := by
    unfold w κ
    rw [show Real.pi ^ 2 / 12 * Real.log n * n / 2 = (Real.pi / 2) ^ 2 * ((n:ℝ) * Real.log n / 6) by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  rw [a_eq, hw]
  have : 0 < Real.sqrt ((n:ℝ) * Real.log n / 6) := by positivity
  have := Real.pi_pos
  field_simp
