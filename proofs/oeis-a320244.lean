import OMAStatements.S_oeis_a320244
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

section
variable (p : ℕ → ℕ)

open Polynomial in
noncomputable def B (q : ℕ → ℕ → ℕ) (n : ℕ) : ℕ[X] :=
  ∏ k ∈ range n, ∏ r ∈ range (n+1), ((1 : ℕ[X]) + X ^ ((k+1) * 2 ^ r)) ^ q (k+1) r
def qA (k r : ℕ) : ℕ := p r * (Nat.divisors k).card
def qQ (k r : ℕ) : ℕ := if r = 0 then p 0 * (Nat.divisors k).card - 1 else p r * (Nat.divisors k).card
noncomputable def A (n : ℕ) := B (qA p) n
noncomputable def Q (n : ℕ) := B (qQ p) n
open Polynomial in
noncomputable def R (n : ℕ) : ℕ[X] := (range n).prod fun k => ((1 : ℕ[X]) + X ^ (k+1))

variable (hp0 : 1 ≤ p 0)

lemma dpos (k : ℕ) : 0 < (Nat.divisors (k+1)).card := card_pos.2 ⟨1, by simp⟩

include hp0 in
lemma A_eq (n : ℕ) : A p n = Q p n * R n := by
  unfold A Q R B
  rw [← prod_mul_distrib]
  refine prod_congr rfl fun k _ => ?_
  rw [prod_range_succ', prod_range_succ' (fun r => ((1 : Polynomial ℕ) + Polynomial.X ^ ((k+1) * 2 ^ r)) ^ qQ p (k+1) r)]
  have : 0 < p 0 * (Nat.divisors (k+1)).card := Nat.mul_pos hp0 (dpos k)
  have e1 : qA p (k+1) 0 = qQ p (k+1) 0 + 1 := by unfold qA qQ; rw [if_pos rfl]; omega
  have e2 : ∀ r, qA p (k+1) (r+1) = qQ p (k+1) (r+1) := by intro r; unfold qA qQ; rw [if_neg (by omega)]
  simp only [e1, e2, pow_zero, mul_one, pow_succ _ (qQ p (k+1) 0)]
  ring

open Polynomial in
lemma R_coeff (n m : ℕ) (hm : m ≤ n) : 1 ≤ (R n).coeff m := by
  have h0 : ∀ S : Finset ℕ, (S.prod fun k => ((1 : ℕ[X]) + X ^ (k+1))).coeff 0 = 1 := by
    intro S
    rw [coeff_zero_prod]
    exact prod_eq_one fun k _ => by simp
  rcases Nat.eq_zero_or_pos m with rfl | hpos
  · unfold R; rw [h0]
  · unfold R
    rw [← mul_prod_erase (range n) _ (mem_range.2 (show m - 1 < n by omega)), Nat.sub_add_cancel hpos,
      add_mul, one_mul, coeff_add]
    have := coeff_X_pow_mul (((range n).erase (m-1)).prod fun k => ((1 : ℕ[X]) + X ^ (k+1))) m 0
    rw [zero_add, h0] at this
    omega

include hp0 in
lemma coeff_le (n m : ℕ) (hm : m ≤ n) : (Q p n).coeff m ≤ (A p n).coeff n := by
  rw [A_eq p hp0, Polynomial.coeff_mul]
  have hmem : (m, n - m) ∈ antidiagonal n := by rw [HasAntidiagonal.mem_antidiagonal]; simp only; omega
  have := single_le_sum (f := fun x : ℕ × ℕ => (Q p n).coeff x.1 * (R n).coeff x.2) (fun _ _ => Nat.zero_le _) hmem
  refine le_trans ?_ this
  exact Nat.le_mul_of_pos_right _ (R_coeff n (n-m) (by omega))

open Polynomial in
noncomputable def ev (P : ℕ[X]) (t : ℝ) : ℝ := (P.map (Nat.castRingHom ℝ)).eval (Real.exp (-t))

open Polynomial in
lemma ev_sum (P : ℕ[X]) (t : ℝ) : ev P t = ∑ m ∈ range (P.natDegree + 1), (P.coeff m : ℝ) * Real.exp (-(m * t)) := by
  unfold ev
  rw [eval_map, eval₂_eq_sum_range]
  refine sum_congr rfl fun m _ => ?_
  rw [← Real.exp_nat_mul]
  simp only [eq_natCast]
  congr 2; ring

open Polynomial in
lemma ev_B (q : ℕ → ℕ → ℕ) (n : ℕ) (t : ℝ) :
    ev (B q n) t = ∏ k ∈ range n, ∏ r ∈ range (n+1), (1 + Real.exp (-((k+1 : ℕ) * (2 ^ r * t)))) ^ q (k+1) r := by
  unfold ev B
  rw [Polynomial.map_prod, eval_prod]
  refine prod_congr rfl fun k _ => ?_
  rw [Polynomial.map_prod, eval_prod]
  refine prod_congr rfl fun r _ => ?_
  simp only [Polynomial.map_pow, Polynomial.map_add, Polynomial.map_one, Polynomial.map_X, eval_pow, eval_add,
    eval_one, eval_X]
  rw [← Real.exp_nat_mul]
  congr 3; push_cast; ring

lemma B_pos (q : ℕ → ℕ → ℕ) (n : ℕ) (t : ℝ) : 0 < ev (B q n) t := by
  rw [ev_B]; exact prod_pos fun k _ => prod_pos fun r _ => by positivity

lemma Q_pos (n : ℕ) (t : ℝ) : 0 < ev (Q p n) t := B_pos _ _ _

lemma icc1 (f : ℕ → ℝ) (n : ℕ) : ∑ k ∈ Icc 1 n, f k = ∑ k ∈ range n, f (k+1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_Icc_succ_top (by omega), ih, sum_range_succ]

lemma log_B (q : ℕ → ℕ → ℕ) (n : ℕ) (t : ℝ) : Real.log (ev (B q n) t) =
    ∑ r ∈ range (n+1), ∑ k ∈ range n, (q (k+1) r : ℝ) * g ((k+1 : ℕ) * (2 ^ r * t)) := by
  rw [ev_B, Real.log_prod (fun k _ => (prod_pos fun r _ => by positivity).ne'), sum_comm]
  refine sum_congr rfl fun k _ => ?_
  rw [Real.log_prod (fun r _ => by positivity)]
  refine sum_congr rfl fun r _ => ?_
  rw [Real.log_pow]; rfl

lemma E_range (n : ℕ) (t : ℝ) : E n t = ∑ k ∈ range n, ((Nat.divisors (k+1)).card : ℝ) * g ((k+1 : ℕ) * t) :=
  icc1 (fun k => ((Nat.divisors k).card : ℝ) * g (k * t)) n

/-- the total logarithm -/
noncomputable def Λ (n : ℕ) (t : ℝ) : ℝ := ∑ r ∈ range (n+1), (p r : ℝ) * E n (2 ^ r * t)

lemma logA (n : ℕ) (t : ℝ) : Real.log (ev (A p n) t) = Λ p n t := by
  unfold A Λ
  rw [log_B]
  refine sum_congr rfl fun r _ => ?_
  rw [E_range, mul_sum]
  refine sum_congr rfl fun k _ => ?_
  unfold qA; push_cast; ring

include hp0 in
lemma logQ (n : ℕ) (t : ℝ) : Real.log (ev (Q p n) t) = Λ p n t - h t n := by
  unfold Q Λ
  rw [log_B, sum_range_succ', sum_range_succ' (fun r => (p r : ℝ) * E n (2 ^ r * t))]
  have e1 : ∑ r ∈ range n, ∑ k ∈ range n, (qQ p (k+1) (r+1) : ℝ) * g ((k+1 : ℕ) * (2 ^ (r+1) * t)) =
      ∑ r ∈ range n, (p (r+1) : ℝ) * E n (2 ^ (r+1) * t) := by
    refine sum_congr rfl fun r _ => ?_
    rw [E_range, mul_sum]
    refine sum_congr rfl fun k _ => ?_
    unfold qQ; rw [if_neg (by omega)]; push_cast; ring
  have e2 : ∑ k ∈ range n, (qQ p (k+1) 0 : ℝ) * g ((k+1 : ℕ) * (2 ^ 0 * t)) = p 0 * E n (2 ^ 0 * t) - h t n := by
    rw [E_range, mul_sum]
    unfold h
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun k _ => ?_
    have : 0 < p 0 * (Nat.divisors (k+1)).card := Nat.mul_pos hp0 (dpos k)
    unfold qQ
    rw [if_pos rfl, Nat.cast_sub this]; push_cast; ring_nf
  rw [e1, e2]; ring

include hp0 in
lemma a_pos (n : ℕ) : 1 ≤ (A p n).coeff n := by
  have h0 := coeff_le p hp0 n 0 (by omega)
  have : (Q p n).coeff 0 = 1 := by
    unfold Q B
    rw [Polynomial.coeff_zero_prod]
    refine prod_eq_one fun k _ => ?_
    rw [Polynomial.coeff_zero_prod]
    refine prod_eq_one fun r _ => ?_
    rw [Polynomial.coeff_zero_eq_eval_zero]
    simp
  omega

include hp0 in
/-- upper bound for the coefficient -/
lemma a_upper (n : ℕ) (t : ℝ) : Real.log ((A p n).coeff n) ≤ Λ p n t + n * t := by
  have hA : 0 < ev (A p n) t := B_pos _ _ _
  have h1 : ((A p n).coeff n : ℝ) * Real.exp (-(n * t)) ≤ ev (A p n) t := by
    rw [ev_sum]
    by_cases hn : n ∈ range ((A p n).natDegree + 1)
    · exact single_le_sum (f := fun m : ℕ => ((A p n).coeff m : ℝ) * Real.exp (-(m * t)))
        (fun _ _ => by positivity) hn
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by simpa using hn)]
      simp only [Nat.cast_zero, zero_mul]
      exact sum_nonneg fun _ _ => by positivity
  have ha : (0:ℝ) < (A p n).coeff n := by exact_mod_cast a_pos p hp0 n
  have h2 := Real.log_le_log (by positivity) h1
  rw [Real.log_mul ha.ne' (Real.exp_pos _).ne', Real.log_exp, logA] at h2
  linarith

include hp0 in
/-- three-way split -/
lemma split (n : ℕ) (T T1 T2 M : ℝ) (h1 : T1 ≤ T) (h2 : T ≤ T2) (hT : 0 ≤ T) :
    ev (Q p n) T ≤ Real.exp (-((T - T1) * n)) * ev (Q p n) T1 + Real.exp ((T2 - T) * M) * ev (Q p n) T2
      + (n+1) * ((A p n).coeff n : ℝ) * Real.exp (-(M * T)) := by
  set b : ℕ → ℝ := fun m => ((Q p n).coeff m : ℝ) with hb
  have hb0 : ∀ m, 0 ≤ b m := fun m => by rw [hb]; positivity
  have hterm : ∀ m : ℕ, b m * Real.exp (-(m * T)) ≤
      Real.exp (-((T - T1) * n)) * (b m * Real.exp (-(m * T1))) +
      Real.exp ((T2 - T) * M) * (b m * Real.exp (-(m * T2))) +
      (if m ≤ n then ((A p n).coeff n : ℝ) * Real.exp (-(M * T)) else 0) := by
    intro m
    have p1 : 0 ≤ Real.exp (-((T - T1) * n)) * (b m * Real.exp (-(m * T1))) :=
      mul_nonneg (Real.exp_pos _).le (mul_nonneg (hb0 m) (Real.exp_pos _).le)
    have p2 : 0 ≤ Real.exp ((T2 - T) * M) * (b m * Real.exp (-(m * T2))) :=
      mul_nonneg (Real.exp_pos _).le (mul_nonneg (hb0 m) (Real.exp_pos _).le)
    by_cases hm : m ≤ n
    · rw [if_pos hm]
      have p3 : (0:ℝ) ≤ ((A p n).coeff n : ℝ) * Real.exp (-(M * T)) := by positivity
      by_cases hM : (m:ℝ) ≤ M
      · have : b m * Real.exp (-(m * T)) ≤ Real.exp ((T2 - T) * M) * (b m * Real.exp (-(m * T2))) := by
          rw [mul_left_comm, ← Real.exp_add]
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (hb0 m)
          nlinarith
        linarith
      · have : b m * Real.exp (-(m * T)) ≤ ((A p n).coeff n : ℝ) * Real.exp (-(M * T)) := by
          refine mul_le_mul ?_ (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (by positivity)
          · rw [hb]; simp only; exact_mod_cast coeff_le p hp0 n m hm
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
  have : ((range ((Q p n).natDegree + 1)).filter (fun m => m ≤ n)).card ≤ n + 1 := by
    rw [← card_range (n+1)]
    refine card_le_card fun m hm => ?_
    have := (mem_filter.1 hm).2
    exact mem_range.2 (by omega)
  exact_mod_cast this

end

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

lemma conv (c : ℝ) (hc : 0 < c) : Tendsto (fun n => E n (c * t0 n) / w n) atTop (𝓝 (1/c)) ∧
    Tendsto (fun n => (E n (c * t0 n) - h (c * t0 n) n) / w n) atTop (𝓝 (1/c)) := by
  have hκ := κ_pos
  have hl := ell c hc
  have hup : Tendsto (fun n : ℕ => 2 / (c * κ) * (κ * (1 / Real.log n + Real.log (1 / (c * t0 n)) / Real.log n)
      + 2 * (1 / Real.log n))) atTop (𝓝 (1/c)) := by
    have := (((invL.add hl).const_mul κ).add (invL.const_mul 2)).const_mul (2 / (c * κ))
    have e : 2 / (c * κ) * (κ * (0 + 1/2) + 2 * 0) = 1/c := by field_simp; ring
    rwa [e] at this
  have hexp : Tendsto (fun n : ℕ => Real.exp (-((n : ℝ) * (c * t0 n)))) atTop (𝓝 0) := by
    refine Real.tendsto_exp_neg_atTop_nhds_zero.comp ?_
    refine tendsto_atTop_mono' atTop ?_ (w_atTop.const_mul_atTop hc)
    filter_upwards [eventually_ge_atTop 2] with n hn
    have := t0_pos n hn
    rw [← t0_n n hn]; nlinarith
  have hlo : Tendsto (fun n : ℕ => 2 / (c * κ) * ((κ - Real.exp (-((n : ℝ) * (c * t0 n)))) *
      (Real.log (1 / (c * t0 n)) / Real.log n) - (1 + κ) * (1 / Real.log n))) atTop (𝓝 (1/c)) := by
    have := (((hexp.const_sub κ).mul hl).sub (invL.const_mul (1 + κ))).const_mul (2 / (c * κ))
    have e : 2 / (c * κ) * ((κ - 0) * (1/2) - (1 + κ) * 0) = 1/c := by field_simp; ring
    rwa [e] at this
  have ht1 : ∀ᶠ n : ℕ in atTop, c * t0 n ≤ 1 := by
    have := t0_zero.const_mul c
    rw [mul_zero] at this
    filter_upwards [this.eventually (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))] with n hn using hn.le
  have hK1 : ∀ᶠ n : ℕ in atTop, 1 ≤ (n : ℝ) * (c * t0 n) := by
    filter_upwards [(w_atTop.const_mul_atTop hc).eventually_ge_atTop 1, eventually_ge_atTop 2] with n h1 hn
    have := t0_pos n hn
    rw [← t0_n n hn] at h1; nlinarith
  have hK2 : ∀ᶠ n : ℕ in atTop, Real.exp (-((n : ℝ) * (c * t0 n))) ≤ κ := by
    filter_upwards [hexp.eventually (gt_mem_nhds hκ)] with n hn using hn.le
  have key : ∀ n, 2 ≤ n → ∀ y, (1 / (c * t0 n) * y) / w n = 2 / (c * κ) * (y / Real.log n) := by
    intro n hn y
    have h1 := t0_w n hn
    have h2 := Lpos n hn
    have h3 := t0_pos n hn
    have h4 := w_pos n hn
    have : Real.log n = 2 * (t0 n * w n) / κ := by rw [h1]; field_simp
    rw [this]; field_simp
  have U : ∀ᶠ n : ℕ in atTop, E n (c * t0 n) / w n ≤ 2 / (c * κ) * (κ * (1 / Real.log n +
      Real.log (1 / (c * t0 n)) / Real.log n) + 2 * (1 / Real.log n)) := by
    filter_upwards [ht1, eventually_ge_atTop 2] with n h1 hn
    have h3 := t0_pos n hn
    have := div_le_div_of_nonneg_right (E_upper n (c * t0 n) (by positivity) h1) (w_pos n hn).le
    rw [key n hn] at this
    refine this.trans (le_of_eq ?_)
    have := (Lpos n hn).ne'
    field_simp
  have Lw : ∀ᶠ n : ℕ in atTop, 2 / (c * κ) * ((κ - Real.exp (-((n : ℝ) * (c * t0 n)))) *
      (Real.log (1 / (c * t0 n)) / Real.log n) - (1 + κ) * (1 / Real.log n)) ≤
      (E n (c * t0 n) - h (c * t0 n) n) / w n := by
    filter_upwards [ht1, hK1, hK2, eventually_ge_atTop 2] with n h1 h2 h2' hn
    have h3 := t0_pos n hn
    have a1 := E_lower n (c * t0 n) (by positivity) h1 h2 h2'
    have a2 := h_upper (c * t0 n) (by positivity) n
    have a3 : 1 / (c * t0 n) * ((κ - Real.exp (-((n : ℝ) * (c * t0 n)))) * Real.log (1 / (c * t0 n)) - (1 + κ)) ≤
        E n (c * t0 n) - h (c * t0 n) n := by
      have : κ / (c * t0 n) = 1 / (c * t0 n) * κ := by ring
      rw [this] at a2
      linarith
    have := div_le_div_of_nonneg_right a3 (w_pos n hn).le
    rw [key n hn] at this
    refine le_trans (le_of_eq ?_) this
    have := (Lpos n hn).ne'
    field_simp
  have QE : ∀ᶠ n : ℕ in atTop, (E n (c * t0 n) - h (c * t0 n) n) / w n ≤ E n (c * t0 n) / w n := by
    filter_upwards [eventually_ge_atTop 2] with n hn
    refine div_le_div_of_nonneg_right ?_ (w_pos n hn).le
    have : 0 ≤ h (c * t0 n) n := sum_nonneg fun _ _ => g_nonneg _
    linarith
  constructor
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hup ?_ U
    filter_upwards [Lw, QE] with n a b using a.trans b
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hup Lw ?_
    filter_upwards [U, QE] with n a b using b.trans a


/-- crude bound for all t, used for domination -/
lemma E_dom (K : ℕ) (t : ℝ) (ht : 0 < t) (ht1 : t ≤ 1) (r : ℕ) :
    E K (2 ^ r * t) ≤ (1/2) ^ r * ((1 / t) * (κ * (1 + Real.log (1 / t)) + 2)) := by
  have hκ := κ_pos
  have hr : (1:ℝ) ≤ 2 ^ r := one_le_pow₀ (by norm_num)
  have hL : 0 ≤ Real.log (1 / t) := Real.log_nonneg (by rw [le_div_iff₀ ht]; linarith)
  have e0 : (1/2 : ℝ) ^ r * ((1 / t) * (κ * (1 + Real.log (1 / t)) + 2)) =
      (1 / (2 ^ r * t)) * (κ * (1 + Real.log (1 / t)) + 2) := by
    rw [one_div_pow]; field_simp
  rw [e0]
  by_cases hs : 2 ^ r * t ≤ 1
  · refine (E_upper K (2 ^ r * t) (by positivity) hs).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have : Real.log (1 / (2 ^ r * t)) ≤ Real.log (1 / t) := by
      refine Real.log_le_log (by positivity) ?_
      refine one_div_le_one_div_of_le ht ?_
      nlinarith
    have := mul_le_mul_of_nonneg_left this hκ.le
    linarith
  · have hs' := (not_le.1 hs).le
    rw [E_eq]
    have hb : ∀ j ∈ Icc 1 K, h (j * (2 ^ r * t)) (K / j) ≤ 2 * Real.exp (-(j * (2 ^ r * t))) := by
      intro j hj
      have : (1:ℝ) ≤ j := by exact_mod_cast (mem_Icc.1 hj).1
      exact h_upper2 _ (by nlinarith) _
    refine (sum_le_sum hb).trans ?_
    rw [← mul_sum]
    have := exp_sum K (2 ^ r * t) (by positivity)
    have h3 : 0 ≤ κ * (1 + Real.log (1 / t)) := by positivity
    calc 2 * ∑ j ∈ Icc 1 K, Real.exp (-(j * (2 ^ r * t))) ≤ 2 * (1 / (2 ^ r * t)) := by linarith
      _ ≤ (1 / (2 ^ r * t)) * (κ * (1 + Real.log (1 / t)) + 2) := by
          have : 0 < 1 / (2 ^ r * t) := by positivity
          nlinarith

lemma E_nonneg (K : ℕ) (t : ℝ) : 0 ≤ E K t := sum_nonneg fun _ _ => mul_nonneg (by positivity) (g_nonneg _)

section
variable (p : ℕ → ℕ) (hp0 : 1 ≤ p 0) (PP : ℕ) (hP : ∀ r, p r ≤ PP) (l : ℝ)
  (hl : HasSum (fun r : ℕ => (p r : ℝ) * (1/2) ^ r) l)

include hP hl in
lemma convΛ (c : ℝ) (hc : 0 < c) : Tendsto (fun n => Λ p n (c * t0 n) / w n) atTop (𝓝 (l/c)) := by
  have hκ := κ_pos
  -- dominated convergence
  have hbig : Tendsto (fun n : ℕ => 2 / (c * κ) * (κ * (1 / Real.log n + Real.log (1 / (c * t0 n)) / Real.log n)
      + 2 * (1 / Real.log n))) atTop (𝓝 (1/c)) := by
    have := (((invL.add (ell c hc)).const_mul κ).add (invL.const_mul 2)).const_mul (2 / (c * κ))
    have e : 2 / (c * κ) * (κ * (0 + 1/2) + 2 * 0) = 1/c := by field_simp; ring
    rwa [e] at this
  have ht1 : ∀ᶠ n in atTop, c * t0 n ≤ 1 := by
    have := t0_zero.const_mul c
    rw [mul_zero] at this
    filter_upwards [this.eventually (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))] with n hn using hn.le
  set F : ℕ → ℕ → ℝ := fun n r => if r < n + 1 then (p r : ℝ) * (E n (2 ^ r * (c * t0 n)) / w n) else 0 with hF
  have hsumF : ∀ n, ∑' r, F n r = Λ p n (c * t0 n) / w n := by
    intro n
    rw [tsum_eq_sum (s := range (n+1)) (fun r hr => by
      rw [hF]; simp only; rw [if_neg (by simpa using hr)])]
    unfold Λ
    rw [sum_div]
    refine sum_congr rfl fun r hr => ?_
    rw [hF]; simp only; rw [if_pos (mem_range.1 hr), mul_div_assoc]
  have hlim : ∀ r, Tendsto (fun n => F n r) atTop (𝓝 ((p r : ℝ) * (1/2) ^ r / c)) := by
    intro r
    have := ((conv (2 ^ r * c) (by positivity)).1).const_mul (p r : ℝ)
    have e : (p r : ℝ) * (1 / (2 ^ r * c)) = (p r : ℝ) * (1/2) ^ r / c := by rw [one_div_pow]; field_simp
    rw [e] at this
    refine this.congr' ?_
    filter_upwards [eventually_ge_atTop r] with n hn
    rw [hF]; simp only; rw [if_pos (by omega), mul_assoc]
  have hdom : ∀ᶠ n in atTop, ∀ r, ‖F n r‖ ≤ (PP : ℝ) * (1/2) ^ r * (1/c + 1) := by
    filter_upwards [ht1, eventually_ge_atTop 2, hbig.eventually (gt_mem_nhds (show 1/c < 1/c + 1 by linarith))]
      with n h1 hn h2 r
    have h3 := t0_pos n hn
    have hw := w_pos n hn
    have hLn := Lpos n hn
    rw [hF]; simp only
    split_ifs with hr
    · rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (div_nonneg (E_nonneg _ _) hw.le))]
      have hd := div_le_div_of_nonneg_right (E_dom n (c * t0 n) (by positivity) h1 r) hw.le
      have e : (1/2 : ℝ) ^ r * ((1 / (c * t0 n)) * (κ * (1 + Real.log (1 / (c * t0 n))) + 2)) / w n =
          (1/2) ^ r * (2 / (c * κ) * (κ * (1 / Real.log n + Real.log (1 / (c * t0 n)) / Real.log n)
            + 2 * (1 / Real.log n))) := by
        have h1 := t0_w n hn
        have hL : Real.log n = 2 * (t0 n * w n) / κ := by rw [h1]; field_simp
        have hLne := hLn.ne'
        have : (1 / (c * t0 n)) / w n = 2 / (c * κ) * (1 / Real.log n) := by rw [hL]; field_simp
        calc _ = (1/2 : ℝ) ^ r * (((1 / (c * t0 n)) / w n) * (κ * (1 + Real.log (1 / (c * t0 n))) + 2)) := by ring
          _ = _ := by rw [this]; field_simp
      rw [e] at hd
      have hpr : (p r : ℝ) ≤ PP := by exact_mod_cast hP r
      calc (p r : ℝ) * (E n (2 ^ r * (c * t0 n)) / w n) ≤ PP * ((1/2) ^ r * (1/c + 1)) := by
            refine mul_le_mul hpr (hd.trans ?_) (div_nonneg (E_nonneg _ _) hw.le) (by positivity)
            exact mul_le_mul_of_nonneg_left h2.le (by positivity)
        _ = _ := by ring
    · rw [norm_zero]; positivity
  have hs : Summable (fun r : ℕ => (PP : ℝ) * (1/2) ^ r * (1/c + 1)) :=
    ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _).mul_right _
  have := tendsto_tsum_of_dominated_convergence hs hlim hdom
  simp only [hsumF] at this
  rwa [(hl.div_const c).tsum_eq] at this

include hp0 hP hl in
lemma convQ (c : ℝ) (hc : 0 < c) : Tendsto (fun n => Real.log (ev (Q p n) (c * t0 n)) / w n) atTop (𝓝 (l/c)) := by
  have h1 := convΛ p PP hP l hl c hc
  have h2 := ((conv c hc).1).sub (conv c hc).2
  rw [sub_self] at h2
  have := h1.sub h2
  rw [sub_zero] at this
  refine this.congr fun n => ?_
  rw [logQ p hp0]; ring

end

noncomputable def s0 (l : ℝ) (n : ℕ) : ℝ := Real.sqrt l * t0 n
noncomputable def v (l : ℝ) (n : ℕ) : ℝ := Real.sqrt l * w n

lemma s0_pos (l : ℝ) (hl0 : 0 < l) (n : ℕ) (hn : 2 ≤ n) : 0 < s0 l n := mul_pos (Real.sqrt_pos.2 hl0) (t0_pos n hn)
lemma v_pos (l : ℝ) (hl0 : 0 < l) (n : ℕ) (hn : 2 ≤ n) : 0 < v l n := mul_pos (Real.sqrt_pos.2 hl0) (w_pos n hn)
lemma s0_n (l : ℝ) (n : ℕ) (hn : 2 ≤ n) : s0 l n * n = v l n := by
  unfold s0 v; rw [← t0_n n hn]; ring
lemma s0_v (l : ℝ) (hl0 : 0 < l) (n : ℕ) (hn : 2 ≤ n) : s0 l n * v l n = κ * l * Real.log n / 2 := by
  unfold s0 v
  have h1 := t0_w n hn
  have h2 : Real.sqrt l * Real.sqrt l = l := Real.mul_self_sqrt hl0.le
  linear_combination (t0 n * w n) * h2 + l * h1
lemma s0_zero (l : ℝ) : Tendsto (s0 l) atTop (𝓝 0) := by
  have := t0_zero.const_mul (Real.sqrt l)
  rwa [mul_zero] at this
lemma v_atTop (l : ℝ) (hl0 : 0 < l) : Tendsto (v l) atTop atTop := w_atTop.const_mul_atTop (Real.sqrt_pos.2 hl0)

/-- if the log-ratio has negative limit (per w) then the quantity is eventually at most a third -/
lemma third (l : ℝ) (hl0 : 0 < l) (u y : ℕ → ℝ) (hy : ∀ n, 0 < y n) (hu : ∀ n, 0 < u n) (z : ℝ) (hz : z < 0)
    (h : Tendsto (fun n => (Real.log (u n) - Real.log (y n)) / v l n) atTop (𝓝 z)) :
    ∀ᶠ n in atTop, u n ≤ y n / 3 := by
  have h1 : Tendsto (fun n => (Real.log (u n) - Real.log (y n)) / v l n * v l n) atTop atBot :=
    h.neg_mul_atTop hz (v_atTop l hl0)
  filter_upwards [h1.eventually_le_atBot (-Real.log 3), eventually_ge_atTop 2] with n hn h2
  rw [div_mul_cancel₀ _ (v_pos l hl0 n h2).ne'] at hn
  have : Real.log (u n) ≤ Real.log (y n / 3) := by
    rw [Real.log_div (hy n).ne' (by norm_num)]; linarith
  exact (Real.log_le_log_iff (hu n) (by have := hy n; positivity)).1 this

section
variable (p : ℕ → ℕ) (hp0 : 1 ≤ p 0) (PP : ℕ) (hP : ∀ r, p r ≤ PP) (l : ℝ)
  (hl : HasSum (fun r : ℕ => (p r : ℝ) * (1/2) ^ r) l) (hl0 : 0 < l)

include hP hl hl0 in
lemma convSΛ (c : ℝ) (hc : 0 < c) : Tendsto (fun n => Λ p n (c * s0 l n) / v l n) atTop (𝓝 (1/c)) := by
  have hs := Real.sqrt_pos.2 hl0
  have h := (convΛ p PP hP l hl (c * Real.sqrt l) (by positivity)).div_const (Real.sqrt l)
  have e : l / (c * Real.sqrt l) / Real.sqrt l = 1 / c := by
    have h2 : Real.sqrt l * Real.sqrt l = l := Real.mul_self_sqrt hl0.le
    rw [div_div, mul_assoc, h2]; field_simp
  rw [e] at h
  refine h.congr fun n => ?_
  unfold s0 v
  rw [div_div, mul_assoc, mul_comm (w n)]

include hp0 hP hl hl0 in
lemma convS (c : ℝ) (hc : 0 < c) : Tendsto (fun n => Real.log (ev (Q p n) (c * s0 l n)) / v l n) atTop (𝓝 (1/c)) := by
  have hs := Real.sqrt_pos.2 hl0
  have h := (convQ p hp0 PP hP l hl (c * Real.sqrt l) (by positivity)).div_const (Real.sqrt l)
  have e : l / (c * Real.sqrt l) / Real.sqrt l = 1 / c := by
    have h2 : Real.sqrt l * Real.sqrt l = l := Real.mul_self_sqrt hl0.le
    rw [div_div, mul_assoc, h2]; field_simp
  rw [e] at h
  refine h.congr fun n => ?_
  unfold s0 v
  rw [div_div, mul_assoc, mul_comm (w n)]

include hp0 hP hl hl0 in
lemma lower (δ : ℝ) (hδ : 0 < δ) (c : ℝ) (hc : c < 1 / (1 + δ) + 1 / (1 + δ) ^ 3) :
    ∀ᶠ n in atTop, c < Real.log ((A p n).coeff n) / v l n := by
  have hd : 0 < 1 + δ := by linarith
  have q1 := convS p hp0 PP hP l hl hl0 (1 + δ) hd
  have q0 := convS p hp0 PP hP l hl hl0 1 one_pos
  have q2 := convS p hp0 PP hP l hl hl0 ((1 + δ) ^ 2) (by positivity)
  -- first tail
  have T1 : ∀ᶠ n in atTop, Real.exp (-(δ * v l n)) * ev (Q p n) (1 * s0 l n) ≤ ev (Q p n) ((1 + δ) * s0 l n) / 3 := by
    refine third l hl0 _ _ (fun n => Q_pos p n _) (fun n => mul_pos (Real.exp_pos _) (Q_pos p n _))
      (-δ + 1 / 1 - 1 / (1 + δ)) ?_ ?_
    · have : 1 - δ ^ 2 < 1 := by nlinarith
      have e : -δ + 1 / 1 - 1 / (1 + δ) = -(δ ^ 2) / (1 + δ) := by field_simp; ring
      rw [e]; exact div_neg_of_neg_of_pos (by nlinarith) hd
    · refine ((q0.const_add (-δ)).sub q1).congr' ?_
      filter_upwards [eventually_ge_atTop 2] with n hn
      rw [Real.log_mul (Real.exp_pos _).ne' (Q_pos p n _).ne', Real.log_exp]
      have := (v_pos l hl0 n hn).ne'
      field_simp
  have T2 : ∀ᶠ n in atTop, Real.exp (δ / (1 + δ) ^ 3 * v l n) * ev (Q p n) ((1 + δ) ^ 2 * s0 l n) ≤
      ev (Q p n) ((1 + δ) * s0 l n) / 3 := by
    refine third l hl0 _ _ (fun n => Q_pos p n _) (fun n => mul_pos (Real.exp_pos _) (Q_pos p n _))
      (δ / (1 + δ) ^ 3 + 1 / (1 + δ) ^ 2 - 1 / (1 + δ)) ?_ ?_
    · have e : δ / (1 + δ) ^ 3 + 1 / (1 + δ) ^ 2 - 1 / (1 + δ) = -(δ ^ 2) / (1 + δ) ^ 3 := by field_simp; ring
      rw [e]; exact div_neg_of_neg_of_pos (by nlinarith) (by positivity)
    · refine ((q2.const_add (δ / (1 + δ) ^ 3)).sub q1).congr' ?_
      filter_upwards [eventually_ge_atTop 2] with n hn
      rw [Real.log_mul (Real.exp_pos _).ne' (Q_pos p n _).ne', Real.log_exp]
      have := (v_pos l hl0 n hn).ne'
      field_simp
  have hlow : Tendsto (fun n => Real.log (ev (Q p n) ((1 + δ) * s0 l n)) / v l n + 1 / (1 + δ) ^ 3 - 6 / (κ * l) * s0 l n) atTop
      (𝓝 (1 / (1 + δ) + 1 / (1 + δ) ^ 3)) := by
    have := (q1.add_const (1 / (1 + δ) ^ 3)).sub ((s0_zero l).const_mul (6 / (κ * l)))
    rwa [mul_zero, sub_zero] at this
  filter_upwards [T1, T2, hlow.eventually (lt_mem_nhds hc), eventually_ge_atTop 3] with n h1 h2 h3 hn
  have hn2 : 2 ≤ n := by omega
  have ht := s0_pos l hl0 n hn2
  have hw := v_pos l hl0 n hn2
  have hκ := κ_pos
  have hn0 : (0:ℝ) < n := by positivity
  refine h3.trans_le ?_
  have hs := split p hp0 n ((1 + δ) * s0 l n) (1 * s0 l n) ((1 + δ) ^ 2 * s0 l n) (n / (1 + δ) ^ 4)
    (by nlinarith) (by nlinarith [mul_pos hδ ht, mul_pos (mul_pos hδ hδ) ht]) (by positivity)
  have e1 : ((1 + δ) * s0 l n - 1 * s0 l n) * n = δ * v l n := by rw [← s0_n l n hn2]; ring
  have e2 : ((1 + δ) ^ 2 * s0 l n - (1 + δ) * s0 l n) * (n / (1 + δ) ^ 4) = δ / (1 + δ) ^ 3 * v l n := by
    rw [← s0_n l n hn2]; field_simp; ring
  have e3 : n / (1 + δ) ^ 4 * ((1 + δ) * s0 l n) = 1 / (1 + δ) ^ 3 * v l n := by
    rw [← s0_n l n hn2]; field_simp
  rw [e1, e2, e3] at hs
  have hq := Q_pos p n ((1 + δ) * s0 l n)
  have hmid : ev (Q p n) ((1 + δ) * s0 l n) ≤ (3 * (n + 1)) * ((A p n).coeff n : ℝ) * Real.exp (-(1 / (1 + δ) ^ 3 * v l n)) := by
    linarith
  have ha : (0:ℝ) < (A p n).coeff n := by exact_mod_cast a_pos p hp0 n
  have hl := Real.log_le_log hq hmid
  rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_mul (by positivity) ha.ne', Real.log_exp] at hl
  have hlog3 : Real.log (3 * ((n:ℝ) + 1)) ≤ 3 * Real.log n := by
    rw [show (3:ℝ) * Real.log n = Real.log ((n:ℝ) ^ 3) by rw [Real.log_pow]; norm_num]
    refine Real.log_le_log (by positivity) ?_
    have : (3:ℝ) ≤ n := by exact_mod_cast hn
    nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ n - 3) hn0.le, mul_nonneg (by linarith : (0:ℝ) ≤ n - 3) (sq_nonneg (n:ℝ))]
  have hLw : Real.log n = 2 / (κ * l) * s0 l n * v l n := by
    have := s0_v l hl0 n hn2
    rw [mul_assoc, this]; field_simp
  rw [le_div_iff₀ hw]
  have : (Real.log (ev (Q p n) ((1 + δ) * s0 l n)) / v l n + 1 / (1 + δ) ^ 3 - 6 / (κ * l) * s0 l n) * v l n =
      Real.log (ev (Q p n) ((1 + δ) * s0 l n)) + 1 / (1 + δ) ^ 3 * v l n - 3 * (2 / (κ * l) * s0 l n * v l n) := by
    field_simp
    ring
  rw [this, ← hLw]
  linarith

include hp0 hP hl hl0 in
theorem limit : Tendsto (fun n => Real.log ((A p n).coeff n) / v l n) atTop (𝓝 2) := by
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
    exact lower p hp0 PP hP l hl hl0 δ h2 c h1
  · intro c hc
    have q := (convSΛ p PP hP l hl hl0 1 one_pos).add_const 1
    norm_num at q
    filter_upwards [q.eventually (gt_mem_nhds hc), eventually_ge_atTop 2] with n h1 hn
    refine lt_of_le_of_lt ?_ h1
    have hw := v_pos l hl0 n hn
    have := a_upper p hp0 n (s0 l n)
    rw [div_le_iff₀ hw, add_mul, one_mul, div_mul_cancel₀ _ hw.ne']
    rw [← s0_n l n hn]; linarith


include hp0 hP hl hl0 in
theorem equiv (b : ℕ → ℝ) (hb : ∀ n, b n = ((A p n).coeff n : ℝ)) :
    Asymptotics.IsEquivalent atTop (fun n => Real.log (b n))
      (fun n : ℕ => π * Real.sqrt (l * ((n:ℝ) * Real.log n) / 6)) := by
  have h := limit p hp0 PP hP l hl hl0
  have hw : ∀ n : ℕ, 2 ≤ n → v l n = π / 2 * Real.sqrt (l * ((n:ℝ) * Real.log n) / 6) := by
    intro n hn
    have hL := Lpos n hn
    have hn0 : (0:ℝ) < n := by positivity
    unfold v w κ
    rw [← Real.sqrt_mul hl0.le, show l * (π ^ 2 / 12 * Real.log n * n / 2) = (π / 2) ^ 2 * (l * ((n:ℝ) * Real.log n) / 6) by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  rw [Asymptotics.isEquivalent_iff_tendsto_one]
  · have h2 := h.div_const 2
    rw [div_self (by norm_num)] at h2
    refine h2.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hL := Lpos n hn
    have hn0 : (0:ℝ) < n := by positivity
    simp only [Pi.div_apply]
    rw [hb, hw n hn, div_div]
    congr 1; ring
  · filter_upwards [eventually_ge_atTop 2] with n hn
    have hL := Lpos n hn
    have hn0 : (0:ℝ) < n := by positivity
    positivity

end

/-! ### passing from truncated products to power series -/

open PowerSeries in
lemma coeff_congr (n : ℕ) (S : Finset ℕ) (F G : ℕ → ℚ⟦X⟧) (h : ∀ m ∈ S, (X : ℚ⟦X⟧) ^ (n+1) ∣ F m - G m) :
    coeff n (∏ m ∈ S, F m) = coeff n (∏ m ∈ S, G m) := by
  let I := Ideal.span {(X : ℚ⟦X⟧) ^ (n+1)}
  let ψ := Ideal.Quotient.mk I
  have h1 : ψ (∏ m ∈ S, F m) = ψ (∏ m ∈ S, G m) := by
    rw [map_prod, map_prod]
    exact prod_congr rfl fun m hm => by
      rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]; exact h m hm
  rw [Ideal.Quotient.eq, Ideal.mem_span_singleton, X_pow_dvd_iff] at h1
  have := h1 n (Nat.lt_succ_self n)
  rwa [map_sub, sub_eq_zero] at this

open PowerSeries in
lemma geo_trunc (m n : ℕ) (hm : 0 < m) : (X : ℚ⟦X⟧) ^ (n+1) ∣
    (1 - (X : ℚ⟦X⟧) ^ m)⁻¹ - ∏ r ∈ range (n+1), (1 + (X : ℚ⟦X⟧) ^ (m * 2 ^ r)) := by
  have hinv : (1 - (X : ℚ⟦X⟧) ^ m)⁻¹ * (1 - X ^ m) = 1 := PowerSeries.inv_mul_cancel _ (by simp [hm.ne'])
  have htel : ∀ R, (1 - (X : ℚ⟦X⟧) ^ m) * ∏ r ∈ range R, (1 + (X : ℚ⟦X⟧) ^ (m * 2 ^ r)) = 1 - X ^ (m * 2 ^ R) := by
    intro R
    induction R with
    | zero => simp
    | succ R ih =>
      rw [prod_range_succ, ← mul_assoc, ih, pow_succ, ← mul_assoc, pow_mul _ _ 2]; ring
  have e : (1 - (X : ℚ⟦X⟧) ^ m)⁻¹ - ∏ r ∈ range (n+1), (1 + (X : ℚ⟦X⟧) ^ (m * 2 ^ r)) =
      (1 - (X : ℚ⟦X⟧) ^ m)⁻¹ * X ^ (m * 2 ^ (n+1)) := by
    have := htel (n+1)
    linear_combination (∏ r ∈ range (n+1), (1 + (X : ℚ⟦X⟧) ^ (m * 2 ^ r))) * hinv - (1 - (X : ℚ⟦X⟧) ^ m)⁻¹ * this
  rw [e]
  refine Dvd.dvd.mul_left (pow_dvd_pow _ ?_) _
  have : n + 1 < 2 ^ (n+1) := Nat.lt_two_pow_self
  nlinarith

lemma iccP {E : Type*} [CommMonoid E] (f : ℕ → E) (n : ℕ) : ∏ k ∈ Icc 1 n, f k = ∏ k ∈ range n, f (k+1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [prod_Icc_succ_top (by omega), ih, prod_range_succ]

/-- the coefficient of the polynomial, as a power series coefficient over ℚ -/
lemma coeff_A (p : ℕ → ℕ) (n : ℕ) : ((A p n).coeff n : ℚ) = PowerSeries.coeff n
    (∏ m ∈ Icc 1 n, ∏ r ∈ range (n+1), (1 + (PowerSeries.X : PowerSeries ℚ) ^ (m * 2 ^ r)) ^ (p r * (Nat.divisors m).card)) := by
  let ψ : Polynomial ℕ →+* PowerSeries ℚ :=
    (Polynomial.coeToPowerSeries.ringHom).comp (Polynomial.mapRingHom (Nat.castRingHom ℚ))
  have h0 : ((A p n).coeff n : ℚ) = PowerSeries.coeff n (ψ (A p n)) := by
    simp only [ψ, RingHom.comp_apply, Polynomial.coe_mapRingHom, Polynomial.coeToPowerSeries.ringHom_apply,
      Polynomial.coeff_coe, Polynomial.coeff_map, eq_natCast]
  have hX : ψ Polynomial.X = PowerSeries.X := by simp [ψ]
  rw [h0]
  congr 1
  rw [iccP]
  unfold A B qA
  rw [map_prod]
  refine prod_congr rfl fun k _ => ?_
  rw [map_prod]
  refine prod_congr rfl fun r _ => ?_
  rw [map_pow, map_add, map_one, map_pow, hX]

def pp (c e r : ℕ) : ℕ := c + (if r = 0 then e else 0)

lemma prodp {M : Type*} [CommMonoid M] (c e d n : ℕ) (y : ℕ → M) :
    ∏ r ∈ range (n+1), y r ^ (pp c e r * d) = (∏ r ∈ range (n+1), y r) ^ (c * d) * y 0 ^ (e * d) := by
  rw [prod_range_succ', prod_range_succ' y, mul_pow, ← prod_pow]
  have : ∀ r, pp c e (r+1) = c := by intro r; unfold pp; simp
  simp only [this]
  have h0 : pp c e 0 = c + e := by unfold pp; simp
  rw [h0, add_mul, pow_add, mul_assoc]

lemma pp_sum (c e : ℕ) : HasSum (fun r : ℕ => (pp c e r : ℝ) * (1/2) ^ r) (2 * c + e) := by
  have h1 : HasSum (fun r : ℕ => (c : ℝ) * (1/2) ^ r) (c * 2) := by
    have := (hasSum_geometric_of_lt_one (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)).mul_left (c:ℝ)
    norm_num at this ⊢
    exact this
  have h2 : HasSum (fun r : ℕ => if r = 0 then (e : ℝ) else 0) e := by
    have := hasSum_ite_eq (0:ℕ) (e:ℝ)
    exact this
  have := h1.add h2
  rw [mul_comm (c:ℝ) 2] at this
  have e1 : (fun r : ℕ => (pp c e r : ℝ) * (1/2) ^ r) = fun r : ℕ => (c : ℝ) * (1/2) ^ r + (if r = 0 then (e:ℝ) else 0) := by
    ext r; unfold pp
    by_cases h : r = 0
    · subst h; simp
    · simp [h]
  rw [e1]; exact this

open PowerSeries in
theorem fam (c e : ℕ) (hce : 1 ≤ c + e) (b : ℕ → ℝ)
    (hb : ∀ n, b n = ((coeff n (∏ m ∈ Icc 1 n, (((1 - (X : ℚ⟦X⟧) ^ m)⁻¹) ^ (c * (Nat.divisors m).card) *
      (1 + (X : ℚ⟦X⟧) ^ m) ^ (e * (Nat.divisors m).card))) : ℚ) : ℝ)) :
    Asymptotics.IsEquivalent atTop (fun n => Real.log (b n))
      (fun n : ℕ => Real.pi * Real.sqrt ((2 * (c:ℝ) + e) * ((n:ℝ) * Real.log n) / 6)) := by
  have hl0 : (0:ℝ) < 2 * c + e := by
    have : (1:ℝ) ≤ c + e := by exact_mod_cast hce
    have : (0:ℝ) ≤ c := by positivity
    linarith
  refine equiv (pp c e) (by unfold pp; simpa using hce) (c + e) (fun r => by unfold pp; split_ifs <;> omega)
    (2 * c + e) (pp_sum c e) hl0 b fun n => ?_
  rw [hb]
  have h := coeff_A (pp c e) n
  have : coeff n (∏ m ∈ Icc 1 n, (((1 - (X : ℚ⟦X⟧) ^ m)⁻¹) ^ (c * (Nat.divisors m).card) *
      (1 + (X : ℚ⟦X⟧) ^ m) ^ (e * (Nat.divisors m).card))) = ((A (pp c e) n).coeff n : ℚ) := by
    rw [h]
    refine coeff_congr n _ _ _ fun m hm => ?_
    have hm1 := (mem_Icc.1 hm).1
    rw [prodp c e _ n (fun r => (1 + (X : ℚ⟦X⟧) ^ (m * 2 ^ r))), pow_zero, mul_one, ← sub_mul]
    exact Dvd.dvd.mul_right ((geo_trunc m n hm1).trans (sub_dvd_pow_sub_pow _ _ _)) _
  rw [this]; norm_cast

open PowerSeries in
lemma geom_map (m : ℕ) (hm : 0 < m) : (PowerSeries.mk fun i => if m ∣ i then (1:ℚ) else 0) = (1 - (X : ℚ⟦X⟧) ^ m)⁻¹ := by
  rw [PowerSeries.eq_inv_iff_mul_eq_one (by simp [hm.ne'])]
  ext i
  rw [mul_sub, mul_one, map_sub, coeff_mk, coeff_mul_X_pow', coeff_mk, coeff_one]
  by_cases hi : m ≤ i
  · have hi0 : i ≠ 0 := by omega
    have : m ∣ i - m ↔ m ∣ i := by
      constructor
      · intro h
        have := dvd_add h (dvd_refl m)
        rwa [Nat.sub_add_cancel hi] at this
      · intro h; exact Nat.dvd_sub h dvd_rfl
    simp [this, hi, hi0]
  · rw [if_neg hi, sub_zero]
    by_cases h0 : i = 0
    · simp [h0]
    · rw [if_neg h0, if_neg]
      intro h
      exact hi (Nat.le_of_dvd (by omega) h)

end Taub

open Taub PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a320244.main := by
  have h := fam 1 2 (by norm_num) (fun n => (OMA.S_oeis_a320244.a n : ℝ)) (fun n => by
    have h1 : ((OMA.S_oeis_a320244.a n : ℕ) : ℚ) = coeff n (PowerSeries.map (Nat.castRingHom ℚ)
        (∏ m ∈ Finset.Icc 1 n, (((1 + (X : PowerSeries ℕ) ^ m) ^ 2 * OMA.S_oeis_a320244.geom m) ^
          (Nat.divisors m).card))) := by
      rw [coeff_map]; rfl
    rw [map_prod] at h1
    have h2 : ∏ m ∈ Finset.Icc 1 n, PowerSeries.map (Nat.castRingHom ℚ)
        (((1 + (X : PowerSeries ℕ) ^ m) ^ 2 * OMA.S_oeis_a320244.geom m) ^ (Nat.divisors m).card) =
        ∏ m ∈ Finset.Icc 1 n, (((1 - (X : ℚ⟦X⟧) ^ m)⁻¹) ^ (1 * (Nat.divisors m).card) *
      (1 + (X : ℚ⟦X⟧) ^ m) ^ (2 * (Nat.divisors m).card)) := by
      refine Finset.prod_congr rfl fun m hm => ?_
      have hg : PowerSeries.map (Nat.castRingHom ℚ) (OMA.S_oeis_a320244.geom m) = (1 - (X : ℚ⟦X⟧) ^ m)⁻¹ := by
        rw [← geom_map m (Finset.mem_Icc.1 hm).1]
        ext i
        unfold OMA.S_oeis_a320244.geom
        rw [coeff_map, coeff_mk, coeff_mk]
        split_ifs <;> simp
      rw [map_pow, map_mul, hg, map_pow, map_add, map_one, map_pow, PowerSeries.map_X, mul_pow, ← pow_mul, one_mul, mul_comm]
    rw [h2] at h1
    rw [← h1]; norm_cast)
  have e : (fun n : ℕ => Real.pi * Real.sqrt ((2 * ((1:ℕ):ℝ) + ((2:ℕ):ℝ)) * ((n:ℝ) * Real.log n) / 6)) =
      fun n : ℕ => Real.pi * Real.sqrt (2 * (n : ℝ) * Real.log (n : ℝ) / 3) := by
    ext n; congr 2; push_cast; ring
  rw [e] at h
  exact h
