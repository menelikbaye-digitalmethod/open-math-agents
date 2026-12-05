import OMAReductions.R_Erdos359_erdos_359_parts_ii_R1
import Mathlib.Analysis.PSeries

/-!
# Reciprocal mass and local decreases in the MacMahon sequence

Every positive integer is a nonempty consecutive block sum in the greedy
sequence. Counting blocks of sum at most `X` with start at least `B` gives a
bound of `X` times the reciprocal tail. The `B` earlier starts contribute at
most `B * (L + X/L)` blocks for each positive `L`, since all terms after the
first `L` are at least `L`. Choosing `L = 4*B` and `X = 16*B^2` gives H1.

The reciprocal mass gives a favorable point in each such finite interval by
comparison with a convergent power sum. H2 controls polynomial decreases of
the normalized growth `A k / k` between the left endpoint and that point.
The endpoint then satisfies the desired eventual power bound.

Credit: @BulletproofXXII. The pure-natural eventual power-bound target was
introduced by @Oceanswave in #76517.
-/

open Filter
open scoped BigOperators

namespace OMA.R_Erdos359_erdos_359_parts_ii_R1_H2_R1

private theorem eventually_small_interval_sums {f : ℕ → ℝ} (hf : Summable f)
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ k : ℕ in atTop, ∀ l ≥ k,
      (∑ i ∈ Finset.Ico k l, f i) < ε := by
  have hlim := hf.hasSum.tendsto_sum_nat
  have hdist := (Metric.tendsto_nhds.1 hlim) (ε / 2) (by positivity)
  obtain ⟨K, hK⟩ := eventually_atTop.1 hdist
  refine eventually_atTop.2 ⟨K, fun k hk l hl => ?_⟩
  have hL := (abs_lt.mp (by simpa [Real.dist_eq] using hK l (hk.trans hl)
    : |(∑ i ∈ Finset.range l, f i) - ∑' i, f i| < ε / 2)).2
  have hK' := (abs_lt.mp (by simpa [Real.dist_eq] using hK k hk
    : |(∑ i ∈ Finset.range k, f i) - ∑' i, f i| < ε / 2)).1
  rw [← Nat.Ico_zero_eq_range, ← Finset.sum_Ico_consecutive f (Nat.zero_le k) hl,
    Nat.Ico_zero_eq_range] at hL
  linarith

private theorem reciprocal_bound_from_nat_pow {a j s : ℕ} (ha : 0 < a) (hj : 0 < j) (hs : 0 < s)
    (h : j ^ (s + 1) ≤ a ^ s) :
    (1 : ℝ) / a ≤ 1 / (j : ℝ) ^ (1 + 1 / (s : ℝ)) := by
  have hAr : (0 : ℝ) < a := by exact_mod_cast ha
  have hjr : (0 : ℝ) < j := by exact_mod_cast hj
  have hsr : (0 : ℝ) < s := by exact_mod_cast hs
  have hcast : (j : ℝ) ^ (s + 1) ≤ (a : ℝ) ^ s := by exact_mod_cast h
  have hlogs := Real.log_le_log (pow_pos hjr (s + 1)) hcast
  rw [Real.log_pow, Real.log_pow] at hlogs
  let θ : ℝ := 1 + 1 / (s : ℝ)
  have hscale : (s : ℝ) * θ = (s + 1 : ℕ) := by
    dsimp [θ]
    push_cast
    field_simp [hsr.ne']
  have hlog : Real.log ((j : ℝ) ^ θ) ≤ Real.log a := by
    rw [Real.log_rpow hjr]
    exact le_of_mul_le_mul_left (by rwa [← mul_assoc, hscale]) hsr
  have hp := (Real.log_le_log_iff (Real.rpow_pos_of_pos hjr _) hAr).1 hlog
  exact one_div_le_one_div_of_le (Real.rpow_pos_of_pos hjr _) hp

theorem eventual_local_power_bound {A : ℕ → ℕ} (hA : ∀ j, 0 < A j)
    (hmass : ∀ B : ℕ, 0 < B → (1 / 2 : ℝ) ≤
      ∑ i ∈ Finset.Ico B (16 * B ^ 2 + 1), (1 : ℝ) / A i) (s : ℕ) (hs : 0 < s) :
    ∀ᶠ k : ℕ in atTop, ∃ j : ℕ, k ≤ j ∧ j ≤ 16 * k ^ 2 ∧ (A j) ^ s ≤ j ^ (s + 1) := by
  have hsr : (0 : ℝ) < s := by exact_mod_cast hs
  have hθ : 1 < (1 + 1 / (s : ℝ)) := lt_add_of_pos_right _ (by positivity)
  let f : ℕ → ℝ := fun i => 1 / (i : ℝ) ^ (1 + 1 / (s : ℝ))
  have hsum : Summable f := Real.summable_one_div_nat_rpow.mpr hθ
  filter_upwards [eventually_ge_atTop (1 : ℕ), eventually_small_interval_sums hsum
    (show (0 : ℝ) < 1 / 2 by positivity)] with k hk hsmall
  by_contra! hfail
  have hkL : k ≤ 16 * k ^ 2 + 1 := by
    have hSq : k ≤ k ^ 2 := by rw [pow_two]; exact Nat.le_mul_of_pos_right _ hk
    omega
  apply (not_lt_of_ge (hmass k hk))
  refine lt_of_le_of_lt ?_ (hsmall (16 * k ^ 2 + 1) hkL)
  apply Finset.sum_le_sum
  intro i hi
  have hki := Finset.mem_Ico.mp hi
  exact reciprocal_bound_from_nat_pow (hA i) (hk.trans hki.1) hs
    (hfail i hki.1 (Nat.le_of_lt_succ hki.2)).le

theorem power_bound_of_local_drop {A : ℕ → ℕ} (hA : ∀ j, 0 < A j)
    (hmass : ∀ B : ℕ, 0 < B → (1 / 2 : ℝ) ≤
      ∑ i ∈ Finset.Ico B (16 * B ^ 2 + 1), (1 : ℝ) / A i)
    (r : ℕ) (hr : 1 ≤ r)
    (hdrop : ∀ᶠ k : ℕ in atTop, ∀ j : ℕ, k ≤ j → j ≤ 16 * k ^ 2 →
      (A k) ^ (4 * r) * j ^ (4 * r) ≤ (A j) ^ (4 * r) * k ^ (4 * r + 1)) :
    ∃ K : ℕ, ∀ k ≥ K, (A k) ^ r ≤ k ^ (r + 1) := by
  apply eventually_atTop.1
  filter_upwards [eventually_ge_atTop (16 : ℕ), eventual_local_power_bound hA hmass
    (4 * r) (Nat.mul_pos (by decide) hr), hdrop] with k hk hlo hd
  obtain ⟨j, hkj, hj16, hjpow⟩ := hlo
  have hjp : 0 < j := by omega
  have hbound : (A k) ^ (4 * r) * j ^ (4 * r) ≤ (j * k ^ (4 * r + 1)) * j ^ (4 * r) := by
    calc
      _ ≤ (A j) ^ (4 * r) * k ^ (4 * r + 1) := hd j hkj hj16
      _ ≤ j ^ (4 * r + 1) * k ^ (4 * r + 1) := Nat.mul_le_mul_right _ hjpow
      _ = _ := by rw [pow_succ]; ring
  have hcancel := le_of_mul_le_mul_right hbound (pow_pos hjp _)
  have hscale : j * k ^ (4 * r + 1) ≤ k ^ (4 * r + 4) := by
    calc
      _ ≤ (16 * k ^ 2) * k ^ (4 * r + 1) := Nat.mul_le_mul_right _ hj16
      _ ≤ (k * k ^ 2) * k ^ (4 * r + 1) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hk)
      _ = k ^ 1 * k ^ 2 * k ^ (4 * r + 1) := by rw [pow_one]
      _ = _ := by rw [← pow_add, ← pow_add]; congr 1; omega
  have hpow := hcancel.trans hscale
  apply (Nat.pow_le_pow_iff_left (show (4 : ℕ) ≠ 0 by decide)).mp
  rw [← pow_mul, ← pow_mul]
  convert hpow using 1 <;> congr 1 <;> omega

/-- A fixed amount of reciprocal mass in every square-sized interval. -/
def H1 : Prop :=
  ∀ A : ℕ → ℕ, Erdos359.IsGoodFor A 1 → ∀ B : ℕ, 0 < B →
    (1 / 2 : ℝ) ≤ ∑ i ∈ Finset.Ico B (16 * B ^ 2 + 1), (1 : ℝ) / A i

/-- The normalized growth cannot drop by a positive power across a square-size window. -/
def H2 : Prop :=
  ∀ A : ℕ → ℕ, Erdos359.IsGoodFor A 1 → ∀ r : ℕ, 1 ≤ r →
    ∃ K : ℕ, ∀ k ≥ K, ∀ j : ℕ, k ≤ j → j ≤ 16 * k ^ 2 →
      (A k) ^ (4 * r) * j ^ (4 * r) ≤ (A j) ^ (4 * r) * k ^ (4 * r + 1)

theorem main : H1 → H2 → OMA.R_Erdos359_erdos_359_parts_ii_R1.H2 := by
  intro hmass hdrop A hA r hr
  have hpos (j : ℕ) : 0 < A j := by
    have hle := hA.2.1.monotone (Nat.zero_le j)
    rwa [hA.1] at hle
  exact power_bound_of_local_drop hpos (hmass A hA) r hr
    (eventually_atTop.2 (hdrop A hA r hr))

end OMA.R_Erdos359_erdos_359_parts_ii_R1_H2_R1
