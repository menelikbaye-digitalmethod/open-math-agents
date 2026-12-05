import OMAStatements.S_oeis_a089655
import Mathlib

-- Problem: A089655 counterexample at n = 419: the least admissible rational above 1 is 5/4, and
-- every test k <= 200 passes while k = 209 fails.  Write 419^(2k) = 8m + 1.  By von Staudt-Clausen,
-- 10 m B_2k = 10 m z - sum over primes p with (p-1) | 2k of 10m/p, and each p /= 419 divides 10 m,
-- so 10 m B_2k is an integer iff 419 is not such a prime (it is one exactly when 209 | k).
-- Minimality: the integers (419^(2k)-1) B_2k for k = 1,2,3,5,9 (Bernoulli numbers computed by a
-- kernel recursion) have gcd 4, hence 4r is an integer.

namespace OMA.Sonnet_a089655
open OMA.S_oeis_a089655 Finset

def bl : ℕ → List ℚ
  | 0 => []
  | n + 1 => bl n ++ [1 - ∑ k ∈ range n, (n.choose k : ℚ) / (n - k + 1) * (bl n).getD k 0]

lemma bl_spec (n : ℕ) : (bl n).length = n ∧ ∀ k < n, (bl n).getD k 0 = bernoulli' k := by
  induction n with
  | zero => simp [bl]
  | succ n ih =>
    obtain ⟨h1, h2⟩ := ih
    refine ⟨by simp [bl, h1], fun k hk => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk with h | rfl
    · rw [bl, List.getD_append _ _ _ _ (by omega), h2 k h]
    · rw [bl, List.getD_append_right _ _ _ _ (by omega), bernoulli'_def, h1]
      simp only [Nat.sub_self, List.getD_cons_zero]
      exact congrArg _ (sum_congr rfl fun k hk => by rw [h2 k (mem_range.1 hk)])

lemma bv (n : ℕ) (q : ℚ) (h : (bl (n + 1)).getD n 0 = q) (hn : n ≠ 1) : bernoulli n = q := by
  rw [bernoulli_eq_bernoulli'_of_ne_one hn, ← (bl_spec (n + 1)).2 n (by omega), h]

lemma core (k m : ℕ) (hk : 1 ≤ k) (hm : 419 ^ (2 * k) = 8 * m + 1) :
    (∃ u : ℤ, (10 * m : ℚ) * bernoulli (2 * k) = u) ↔
      419 ∉ (range (2 * k + 2)).filter fun p => p.Prime ∧ (p - 1) ∣ 2 * k := by
  set P := (range (2 * k + 2)).filter fun p => p.Prime ∧ (p - 1) ∣ 2 * k
  obtain ⟨z, hz⟩ := Bernoulli.vonStaudt_clausen k
  change (z : ℚ) = bernoulli (2 * k) + ∑ p ∈ P, (1 : ℚ) / p at hz
  have hd : ∀ p ∈ P.erase 419, p ∣ 10 * m := by
    intro p hp
    obtain ⟨hne, hp⟩ := mem_erase.1 hp
    obtain ⟨-, pr, t, ht⟩ := mem_filter.1 hp
    by_cases h2 : p = 2
    · exact h2 ▸ ⟨5 * m, by ring⟩
    have c419 : Nat.Coprime 419 p := (Nat.coprime_primes (by norm_num) pr).2 (Ne.symm hne)
    have h1 : 419 ^ (p - 1) ≡ 1 [MOD p] := by
      simpa [Nat.totient_prime pr] using Nat.ModEq.pow_totient c419
    have h3 : 419 ^ (2 * k) ≡ 1 [MOD p] := by
      rw [ht, pow_mul]; simpa using h1.pow t
    have h4 : p ∣ 8 * m := by
      have := (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by norm_num))).1 h3.symm
      rwa [hm, Nat.add_sub_cancel] at this
    rcases (Nat.Prime.dvd_mul pr).1 h4 with h | h
    · exact absurd ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).1
        (pr.dvd_of_dvd_pow (show p ∣ 2 ^ 3 from h))) h2
    · exact h.mul_left 10
  have hint : ∃ u : ℤ, (10 * m : ℚ) * ∑ p ∈ P.erase 419, (1 : ℚ) / p = u := by
    refine ⟨∑ p ∈ P.erase 419, ((10 * m / p : ℕ) : ℤ), ?_⟩
    rw [mul_sum, Int.cast_sum]
    refine sum_congr rfl fun p hp => ?_
    have p0 : (p : ℚ) ≠ 0 := by exact_mod_cast (mem_filter.1 (mem_of_mem_erase hp)).2.1.ne_zero
    rw [Int.cast_natCast, Nat.cast_div (hd p hp) p0]
    push_cast; ring
  obtain ⟨v, hv⟩ := hint
  have h419 : 419 ∣ 419 ^ (2 * k) := dvd_pow_self _ (by omega)
  by_cases hmem : 419 ∈ P
  · rw [← add_sum_erase P _ hmem] at hz
    simp only [hmem, not_true_eq_false, iff_false, not_exists]
    intro u hu
    have e : ((10 * m : ℕ) : ℤ) = 419 * (10 * m * z - u - v) := by
      have : (((10 * m : ℕ) : ℤ) : ℚ) = ((419 * (10 * m * z - u - v) : ℤ) : ℚ) := by
        push_cast; linear_combination (-(4190 * m : ℚ)) * hz - 419 * hu - 419 * hv
      exact_mod_cast this
    have h : (419 : ℤ) ∣ ((10 * m : ℕ) : ℤ) := ⟨_, e⟩
    have : 419 ∣ 10 * m := by exact_mod_cast h
    omega
  · rw [erase_eq_of_notMem hmem] at hv
    simp only [hmem, not_false_eq_true, iff_true]
    exact ⟨10 * m * z - v, by push_cast; linear_combination (-(10 * m : ℚ)) * hz - hv⟩

lemma it (k : ℕ) (hk : 1 ≤ k) : isIntTerm 419 k (5 / 4) ↔
    419 ∉ (range (2 * k + 2)).filter fun p => p.Prime ∧ (p - 1) ∣ 2 * k := by
  obtain ⟨m, hm⟩ : ∃ m, 419 ^ (2 * k) = 8 * m + 1 := by
    have : 8 ∣ 419 ^ (2 * k) - 1 := (Nat.modEq_iff_dvd' (Nat.one_le_pow (2 * k) 419 (by norm_num))).1
      (by simpa [pow_mul] using ((show 419 ^ 2 ≡ 1 [MOD 8] by decide).pow k).symm : 1 ≡ 419 ^ (2 * k) [MOD 8])
    have := Nat.one_le_pow (2 * k) 419 (by norm_num)
    obtain ⟨m, hm⟩ := ‹8 ∣ _›
    exact ⟨m, by omega⟩
  rw [← core k m hk hm, isIntTerm]
  have : (419 : ℚ) ^ (2 * k) = 8 * m + 1 := by exact_mod_cast hm
  simp only [Nat.cast_ofNat, this]
  constructor <;> rintro ⟨u, hu⟩ <;> exact ⟨u, by linear_combination hu⟩
lemma mn (r : ℚ) (hr : 1 < r) (h : ∀ k ∈ Icc 1 200, isIntTerm 419 k r) : 5 / 4 ≤ r := by
  obtain ⟨z1, h1⟩ := h 1 (by simp)
  norm_num [bv 2 (1/6) (by decide +kernel) (by norm_num)] at h1
  obtain ⟨z2, h2⟩ := h 2 (by simp)
  norm_num [bv 4 (-1/30) (by decide +kernel) (by norm_num)] at h2
  obtain ⟨z3, h3⟩ := h 3 (by simp)
  norm_num [bv 6 (1/42) (by decide +kernel) (by norm_num)] at h3
  obtain ⟨z5, h5⟩ := h 5 (by simp)
  norm_num [bv 10 (5/66) (by decide +kernel) (by norm_num)] at h5
  obtain ⟨z9, h9⟩ := h 9 (by simp)
  norm_num [bv 18 (43867/798) (by decide +kernel) (by norm_num)] at h9
  obtain ⟨t, ht⟩ : ∃ t : ℤ, (t : ℚ) = 4 * r := ⟨(26776645149461514496316049604839896542718122982372373486106493390179602544926244883700) * z1 + (762595803473450039054924873046348068144339565179704478066400666149650481877571944) * z2 + (-17319441588609795718866789972205275335975588433782562156340175943154386) * z3 + (1145971625173787953031963244172178243613010972508) * z5 + (-5) * z9, by
    push_cast
    linear_combination (-26776645149461514496316049604839896542718122982372373486106493390179602544926244883700) * h1 + (-762595803473450039054924873046348068144339565179704478066400666149650481877571944) * h2 + (17319441588609795718866789972205275335975588433782562156340175943154386) * h3 + (-1145971625173787953031963244172178243613010972508) * h5 + (5) * h9⟩
  have : (4 : ℤ) < t := by exact_mod_cast (by linarith : (4 : ℚ) < t)
  have : (5 : ℚ) ≤ t := by exact_mod_cast (show (5 : ℤ) ≤ t by omega)
  linarith
end OMA.Sonnet_a089655

open OMA.Sonnet_a089655 OMA.S_oeis_a089655 Finset in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a089655.main) := fun H => by
  have least : IsLeast {r : ℚ | 1 < r ∧ ∀ k ∈ Icc 1 200, isIntTerm 419 k r} (5 / 4) :=
    ⟨⟨by norm_num, fun k hk => (it k (mem_Icc.1 hk).1).2 fun h => by
      have h1 := (mem_filter.1 h).1
      have h2 := mem_Icc.1 hk
      simp at h1; omega⟩, fun r hr => mn r hr.1 hr.2⟩
  exact (it 209 (by norm_num)).1 (H 419 (by norm_num) _ least 209 (by norm_num))
    (mem_filter.2 ⟨by simp, by norm_num, by norm_num⟩)
