import OMAReductions.R_Andrica_andrica_conjecture_ferreira_large_n_R1
import Mathlib

/-!
# Prime powers in the two Oppermann intervals

A fixed exponent at least two occurs for at most one base in the whole open
interval from x(x-1) to x(x+1). A positive von Mangoldt weight at a nonprime
comes from a power p^r and is at most log(x(x+1))/r. Summing over exponents
therefore gives a sublinear uniform error. Positive linear total mass and
sublinear left-right imbalance force an actual prime on each side of x^2.

The parent reduction is due to @marcusbuffett.
-/

namespace Oppermann

/-- Two distinct natural bases cannot give powers of the same exponent in this interval. -/
theorem power_base_unique {x r a b : ℕ} (hx : 2 ≤ x) (hr : 2 ≤ r)
    (haLow : x * (x - 1) < a ^ r) (haHigh : a ^ r < x * (x + 1))
    (hbLow : x * (x - 1) < b ^ r) (hbHigh : b ^ r < x * (x + 1)) :
    a = b := by
  have ordered (u v : ℕ) (hu : x * (x - 1) < u ^ r)
      (hv : v ^ r < x * (x + 1)) : ¬u < v := by
    intro huv
    obtain ⟨k, hk⟩ : ∃ k : ℕ, r = k + 2 := ⟨r - 2, by omega⟩
    subst r
    have huPos : 0 < u := by
      by_contra! h
      have : u = 0 := by omega
      subst u
      simp at hu
    have hXP : x - 1 + 1 = x := by omega
    have hpow : 0 < u ^ k := pow_pos huPos _
    have huPow : u ^ (k + 2) = u ^ k * u * u := by simp [pow_add, pow_two, mul_assoc]
    have hroot : x ≤ u ^ k * u := by
      by_contra! hn
      have hn' : u ^ k * u ≤ x - 1 := by omega
      have hs := Nat.mul_le_mul hn' hn'
      have hOne : 1 ≤ u ^ k := hpow
      have ht := Nat.mul_le_mul_right (u ^ k * u * u) hOne
      rw [one_mul] at ht
      rw [huPow] at hu
      nlinarith [Nat.mul_le_mul_right (x - 1) (Nat.sub_le x 1)]
    have hvPow : (u + 1) ^ (k + 2) ≤ v ^ (k + 2) :=
      Nat.pow_le_pow_left (by omega) _
    have hm : u ^ k ≤ (u + 1) ^ k := Nat.pow_le_pow_left (by omega) _
    have hg := Nat.mul_le_mul_right ((u + 1) * (u + 1)) hm
    have he : (u + 1) ^ (k + 2) = (u + 1) ^ k * ((u + 1) * (u + 1)) := by
      rw [pow_add, pow_two]
    have hgap : u ^ (k + 2) + 2 * x + 1 ≤ (u + 1) ^ (k + 2) := by
      rw [he, huPow]
      nlinarith
    nlinarith
  exact le_antisymm (le_of_not_gt (ordered b a hbLow haHigh))
    (le_of_not_gt (ordered a b haLow hbHigh))


end Oppermann

open scoped ArithmeticFunction

namespace Oppermann

/-- Each nonprime with positive von Mangoldt weight in the interval is a proper prime power. -/
theorem exists_prime_pow_of_mem_Ioo_of_vonMangoldt_pos {x n : ℕ}
    (hn : n ∈ Set.Ioo (x * (x - 1)) (x * (x + 1)))
    (hnp : ¬ n.Prime) (hΛ : 0 < Λ n) :
    ∃ p r : ℕ, p.Prime ∧ 2 ≤ r ∧ r ≤ Nat.log 2 (x * (x + 1)) ∧ n = p ^ r ∧
      Λ n = Real.log p ∧ Real.log p ≤ Real.log (↑(x * (x + 1)) : ℝ) / r := by
  obtain ⟨p, r, hp, hr, rfl⟩ := ArithmeticFunction.vonMangoldt_pos_iff.mp hΛ
  have hp' : p.Prime := Nat.prime_iff.mpr hp
  have hr2 : 2 ≤ r := by
    by_contra! h
    have hr1 : r = 1 := by omega
    exact hnp (by simpa [hr1] using hp')
  have hupper : p ^ r ≤ x * (x + 1) := hn.2.le
  have hlog : r ≤ Nat.log 2 (x * (x + 1)) :=
    Nat.le_log_of_pow_le Nat.one_lt_two
      ((Nat.pow_le_pow_left hp'.two_le r).trans hupper)
  refine ⟨p, r, hp', hr2, hlog, rfl, ?_, ?_⟩
  · rw [ArithmeticFunction.vonMangoldt_apply_pow hr.ne',
      ArithmeticFunction.vonMangoldt_apply_prime hp']
  · have hpow : (p : ℝ) ^ r ≤ (↑(x * (x + 1)) : ℝ) := by exact_mod_cast hupper
    have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp'.pos
    have hr_pos : (0 : ℝ) < r := by exact_mod_cast hr
    apply (le_div_iff₀ hr_pos).2
    rw [mul_comm, ← Real.log_pow]
    exact Real.log_le_log (pow_pos hp_pos r) hpow

end Oppermann

open Filter
open scoped Topology

namespace Oppermann

theorem sum_Icc_two_inv_le_log (m : ℕ) :
    (∑ k ∈ Finset.Icc 2 m, 1 / (k : ℝ)) ≤ Real.log (m : ℝ) := by
  by_cases hm : 1 ≤ m
  · have h := harmonic_le_one_add_log m
    simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] at h
    rw [← Finset.sum_erase_add (Finset.Icc 1 m) _ (Finset.left_mem_Icc.mpr hm),
      Finset.Icc_erase_left, Nat.cast_one, inv_one] at h
    have hI : Finset.Ioc 1 m = Finset.Icc 2 m := by
      ext k
      simp only [Finset.mem_Ioc, Finset.mem_Icc]
      omega
    rw [hI] at h
    simp only [one_div]
    linarith only [h]
  · have hm0 : m = 0 := by omega
    subst m
    simp

private theorem nat_log_two_le_log_div_log_two {B : ℕ} (hB : B ≠ 0) :
    (Nat.log 2 B : ℝ) ≤ Real.log (B : ℝ) / Real.log 2 := by
  have hp : (2 : ℝ) ^ Nat.log 2 B ≤ (B : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 hB
  apply (le_div_iff₀ (Real.log_pos (by norm_num))).2
  have hl := Real.log_le_log (by positivity) hp
  rwa [Real.log_pow] at hl

/-- The logarithmic bound for the higher-prime-power error is sublinear. -/
theorem tendsto_nat_log_mul_log_mul_succ_div :
    Tendsto (fun x : ℕ =>
      (Nat.log 2 (x * (x + 1)) : ℝ) * Real.log ((x * (x + 1) : ℕ) : ℝ) / (x : ℝ))
      atTop (𝓝 0) := by
  have hlog :
      Tendsto (fun y : ℝ => (Real.log y)^2 / y) atTop (𝓝 0) := by
    simpa only [Real.rpow_two, Real.rpow_one] using
      (isLittleO_log_rpow_rpow_atTop 2 (s := 1) zero_lt_one).tendsto_div_nhds_zero
  have hupper : Tendsto (fun x : ℕ => (9 / Real.log 2) * ((Real.log (x : ℝ))^2 / (x : ℝ)))
      atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_const_nhds.mul (hlog.comp (tendsto_natCast_atTop_atTop (R := ℝ))) :
        Tendsto (fun x : ℕ => (9 / Real.log 2) * ((Real.log (x : ℝ))^2 / (x : ℝ)))
          atTop (𝓝 (9 / Real.log 2 * 0)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · exact Eventually.of_forall fun x => by positivity
  · filter_upwards [eventually_ge_atTop (2 : ℕ)] with x hx
    have hx2 : 2 ≤ (x : ℝ) := by exact_mod_cast hx
    have hB : x * (x + 1) ≠ 0 := by positivity
    have hBlog0 : 0 ≤ Real.log ((x * (x + 1) : ℕ) : ℝ) := by positivity
    have hxlog0 : 0 ≤ Real.log (x : ℝ) := Real.log_nonneg (by linarith)
    have hBlog : Real.log ((x * (x + 1) : ℕ) : ℝ) ≤ 3 * Real.log (x : ℝ) := by
      have hpow : ((x * (x + 1) : ℕ) : ℝ) ≤ (x : ℝ)^3 := by
        push_cast
        nlinarith [mul_nonneg (show 0 ≤ (x : ℝ) - 2 by linarith) (sq_nonneg (x : ℝ)),
          mul_nonneg (show 0 ≤ (x : ℝ) - 1 by linarith) (Nat.cast_nonneg (α := ℝ) x)]
      have hl := Real.log_le_log (by positivity) hpow
      simpa only [Real.log_pow, Nat.cast_ofNat] using hl
    have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
    have hdiscrete := nat_log_two_le_log_div_log_two hB
    rw [← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg x)
    calc
      (Nat.log 2 (x * (x + 1)) : ℝ) * Real.log ((x * (x + 1) : ℕ) : ℝ) ≤
          (Real.log ((x * (x + 1) : ℕ) : ℝ) / Real.log 2) *
            Real.log ((x * (x + 1) : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_right hdiscrete hBlog0
      _ ≤ ((3 * Real.log (x : ℝ)) / Real.log 2) * (3 * Real.log (x : ℝ)) :=
        mul_le_mul (div_le_div_of_nonneg_right hBlog hlog2.le) hBlog hBlog0 (by positivity)
      _ = (9 / Real.log 2) * (Real.log (x : ℝ))^2 := by ring

/-- The harmonic tail in the higher-prime-power error is sublinear. -/
theorem tendsto_log_mul_sum_Icc_two_inv_div :
    Tendsto (fun x : ℕ => Real.log ((x * (x + 1) : ℕ) : ℝ) *
      (∑ k ∈ Finset.Icc 2 (Nat.log 2 (x * (x + 1))), 1 / (k : ℝ)) / (x : ℝ))
      atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    tendsto_nat_log_mul_log_mul_succ_div ?_ ?_
  · exact Eventually.of_forall fun x => by positivity
  · refine Eventually.of_forall fun x => ?_
    have hcount :
        (∑ k ∈ Finset.Icc 2 (Nat.log 2 (x * (x + 1))), 1 / (k : ℝ)) ≤
          (Nat.log 2 (x * (x + 1)) : ℝ) := by
      let m := Nat.log 2 (x * (x + 1))
      calc
        (∑ k ∈ Finset.Icc 2 m, 1 / (k : ℝ)) ≤ ∑ _k ∈ Finset.Icc 2 m, (1 : ℝ) := by
          apply Finset.sum_le_sum
          intro k hk
          have hk' : (1 : ℝ) ≤ k := by exact_mod_cast (Finset.mem_Icc.mp hk).1.trans' (by decide : 1 ≤ 2)
          exact div_le_one_of_le₀ hk' (by positivity)
        _ ≤ (m : ℝ) := by simp [Nat.card_Icc]
    rw [mul_comm (Nat.log 2 (x * (x + 1)) : ℝ)]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hcount (by positivity))
      (Nat.cast_nonneg x)

end Oppermann

open scoped BigOperators ArithmeticFunction

namespace Oppermann

/-- In a prime-free subset of the interval, each exponent contributes at most one term. -/
theorem sum_vonMangoldt_le_log_mul_sum_inv_of_no_prime {x : ℕ} (hx : 2 ≤ x)
    (s : Finset ℕ)
    (hs : ∀ n ∈ s, n ∈ Set.Ioo (x * (x - 1)) (x * (x + 1)))
    (hnp : ∀ n ∈ s, ¬ n.Prime) :
    ∑ n ∈ s, Λ n ≤
      Real.log (↑(x * (x + 1)) : ℝ) * ∑ k ∈ Finset.Icc 2 (Nat.log 2 (x * (x + 1))),
        1 / (k : ℝ) := by
  classical
  let t := s.filter (fun n ↦ Λ n ≠ 0)
  let bound := Nat.log 2 (x * (x + 1))
  let weight := Real.log (↑(x * (x + 1)) : ℝ)
  have hrepr (n : ℕ) : ∃ p r : ℕ, n ∈ t →
      2 ≤ r ∧ r ≤ bound ∧ n = p ^ r ∧ Λ n ≤ weight / r := by
    by_cases hn : n ∈ t
    · obtain ⟨hns, hne⟩ := Finset.mem_filter.mp hn
      have hpos := lt_of_le_of_ne ArithmeticFunction.vonMangoldt_nonneg (Ne.symm hne)
      obtain ⟨p, r, _, hr, hr', heq, hval, hle⟩ :=
        exists_prime_pow_of_mem_Ioo_of_vonMangoldt_pos (hs n hns) (hnp n hns) hpos
      exact ⟨p, r, fun _ ↦ ⟨hr, hr', heq, hval.le.trans hle⟩⟩
    · exact ⟨0, 0, fun h ↦ (hn h).elim⟩
  choose p r h using hrepr
  have hinj : Set.InjOn r t := by
    intro m hm n hn heq
    have hm' := hs m (Finset.mem_filter.mp hm).1
    have hn' := hs n (Finset.mem_filter.mp hn).1
    have hmEq := (h m hm).2.2.1
    have hnEq := (h n hn).2.2.1
    rw [hmEq] at hm'
    rw [hnEq, ← heq] at hn'
    have hp := power_base_unique hx (h m hm).1 hm'.1 hm'.2 hn'.1 hn'.2
    rw [hmEq, hnEq, hp, heq]
  have hsub : t.image r ⊆ Finset.Icc 2 bound := by
    intro k hk
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hk
    exact Finset.mem_Icc.mpr ⟨(h n hn).1, (h n hn).2.1⟩
  have hweight : 0 ≤ weight := by
    apply Real.log_nonneg
    exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (mul_ne_zero (by omega) (by omega)) :
      1 ≤ x * (x + 1))
  calc
    ∑ n ∈ s, Λ n = ∑ n ∈ t, Λ n := (Finset.sum_filter_ne_zero _).symm
    _ ≤ ∑ n ∈ t, (weight / (r n : ℝ)) :=
      Finset.sum_le_sum fun n hn ↦ (h n hn).2.2.2
    _ = ∑ k ∈ t.image r, (weight / (k : ℝ)) :=
      (Finset.sum_image (f := fun k : ℕ ↦ weight / (k : ℝ)) (fun m hm n hn heq ↦ hinj hm hn heq)).symm
    _ ≤ ∑ k ∈ Finset.Icc 2 bound, (weight / (k : ℝ)) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ ↦ by positivity)
    _ = _ := by
      rw [Finset.mul_sum]
      simp only [mul_one_div]
      rfl

end Oppermann

open scoped BigOperators ArithmeticFunction

namespace Oppermann

/-- The interval's von Mangoldt mass is bounded by its prime count and the prime power bound. -/
theorem sum_vonMangoldt_le_card_prime_mul_log_add {x : ℕ} (hx : 2 ≤ x)
    (s : Finset ℕ) (hs : ∀ n ∈ s, n ∈ Set.Ioo (x * (x - 1)) (x * (x + 1))) :
    ∑ n ∈ s, Λ n ≤ ((s.filter Nat.Prime).card : ℝ) * Real.log (↑(x * (x + 1)) : ℝ) +
      Real.log (↑(x * (x + 1)) : ℝ) * ∑ k ∈ Finset.Icc 2 (Nat.log 2 (x * (x + 1))),
        1 / (k : ℝ) := by
  have hprime :
      ∑ n ∈ s.filter Nat.Prime, Λ n ≤
        ((s.filter Nat.Prime).card : ℝ) * Real.log (↑(x * (x + 1)) : ℝ) := by
    calc
      _ ≤ ∑ _n ∈ s.filter Nat.Prime, Real.log (↑(x * (x + 1)) : ℝ) := by
        apply Finset.sum_le_sum
        intro n hn
        obtain ⟨hns, hp⟩ := Finset.mem_filter.mp hn
        rw [ArithmeticFunction.vonMangoldt_apply_prime hp]
        exact Real.log_le_log (by exact_mod_cast hp.pos) (by exact_mod_cast (hs n hns).2.le)
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  have hother := sum_vonMangoldt_le_log_mul_sum_inv_of_no_prime hx (s.filter (¬Nat.Prime ·))
    (fun n hn ↦ hs n (Finset.mem_filter.mp hn).1)
    (fun _ hn ↦ (Finset.mem_filter.mp hn).2)
  rw [← Finset.sum_filter_add_sum_filter_not s Nat.Prime (fun n ↦ Λ n)]
  exact add_le_add hprime hother

end Oppermann

namespace OMA.R_Andrica_andrica_conjecture_ferreira_large_n_R1_H1_R2
open Finset Filter
open scoped ArithmeticFunction Topology

/-- Positive linear von Mangoldt mass across the two intervals together. -/
def H1 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ x : ℕ in atTop,
    c * x ≤ (∑ n ∈ Ioo (x * (x-1)) (x^2), Λ n) +
      (∑ n ∈ Ioo (x^2) (x * (x+1)), Λ n)

/-- The difference of the two masses is sublinear. -/
def H2 : Prop :=
  Tendsto (fun x : ℕ =>
    ((∑ n ∈ Ioo (x * (x-1)) (x^2), Λ n) -
     (∑ n ∈ Ioo (x^2) (x * (x+1)), Λ n)) / (x : ℝ)) atTop (𝓝 0)

/-- Quantitatively, each side contains at least a positive multiple of
x/log(x(x+1)) primes under the two analytic hypotheses. -/
theorem prime_counts : H1 → H2 → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ x : ℕ in atTop,
    let weight := Real.log ((x*(x+1) : ℕ) : ℝ)
    δ*x ≤ (((Ioo (x*(x-1)) (x^2)).filter Nat.Prime).card : ℝ) * weight ∧
    δ*x ≤ (((Ioo (x^2) (x*(x+1))).filter Nat.Prime).card : ℝ) * weight := by
  rintro ⟨c, hc, htotal⟩ hbal
  let left := fun x : ℕ => Ioo (x*(x-1)) (x^2)
  let right := fun x : ℕ => Ioo (x^2) (x*(x+1))
  let mass := fun s : Finset ℕ => ∑ n ∈ s, Λ n
  let err := fun x : ℕ => Real.log ((x*(x+1) : ℕ) : ℝ) *
    ∑ k ∈ Icc 2 (Nat.log 2 (x*(x+1))), 1/(k : ℝ)
  change Tendsto (fun x : ℕ => (mass (left x) - mass (right x))/(x : ℝ)) atTop (𝓝 0) at hbal
  have he : Tendsto (fun x : ℕ => err x / (x : ℝ)) atTop (𝓝 0) :=
    Oppermann.tendsto_log_mul_sum_Icc_two_inv_div
  have hc4 : 0 < c/4 := by positivity
  refine ⟨c/8, by positivity, ?_⟩
  filter_upwards [htotal, hbal.eventually_lt_const hc4,
    hbal.eventually_const_lt (show -(c/4) < 0 by linarith), he.eventually_lt_const hc4,
    eventually_ge_atTop 2] with x hm hplus hminus herr hx
  change c*x ≤ mass (left x) + mass (right x) at hm
  have hx' : 0 < (x : ℝ) := by exact_mod_cast (by omega : 0 < x)
  have ep := (div_lt_iff₀ hx').mp herr
  have lp := (div_lt_iff₀ hx').mp hplus
  have rp := (lt_div_iff₀ hx').mp hminus
  have hlo : x*(x-1) ≤ x^2 := by
    rw [pow_two]
    exact Nat.mul_le_mul_left x (Nat.sub_le x 1)
  have hhi : x^2 ≤ x*(x+1) := by rw [pow_two]; exact Nat.mul_le_mul_left x (by omega)
  have get (s : Finset ℕ) (hs : ∀ n ∈ s, n ∈ Set.Ioo (x*(x-1)) (x*(x+1)))
      (hmass : c/8*x + err x ≤ mass s) :
      c/8*x ≤ ((s.filter Nat.Prime).card : ℝ) * Real.log ((x*(x+1) : ℕ) : ℝ) := by
    have h := Oppermann.sum_vonMangoldt_le_card_prime_mul_log_add hx s hs
    change mass s ≤ _ + err x at h
    linarith
  constructor
  · apply get (left x)
    · intro n hn
      obtain ⟨hl, hr⟩ := mem_Ioo.mp hn
      exact ⟨hl, hr.trans_le hhi⟩
    · linarith
  · apply get (right x)
    · intro n hn
      obtain ⟨hl, hr⟩ := mem_Ioo.mp hn
      exact ⟨hlo.trans_lt hl, hr⟩
    · linarith

theorem main : H1 → H2 → OMA.R_Andrica_andrica_conjecture_ferreira_large_n_R1.H1 := by
  intro htotal hbalance
  obtain ⟨δ, hδ, counts⟩ := prime_counts htotal hbalance
  filter_upwards [counts, eventually_ge_atTop 1] with x h hx
  have positive : 0 < δ*(x : ℝ) := mul_pos hδ (Nat.cast_pos.mpr (by omega))
  have get (s : Finset ℕ)
      (bound : δ*x ≤ ((s.filter Nat.Prime).card : ℝ) * Real.log ((x*(x+1) : ℕ) : ℝ)) :
      ∃ p ∈ s, p.Prime := by
    by_contra! hn
    have hempty : s.filter Nat.Prime = ∅ := Finset.filter_eq_empty_iff.mpr hn
    rw [hempty] at bound
    simp only [card_empty, Nat.cast_zero, zero_mul] at bound
    exact positive.not_ge bound
  exact ⟨get _ h.1, get _ h.2⟩

end OMA.R_Andrica_andrica_conjecture_ferreira_large_n_R1_H1_R2
