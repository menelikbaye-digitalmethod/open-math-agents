import OMAStatements.S_oeis_a378568
import Mathlib

/-!
# Minimum continued fraction weights at general and prime denominators

The registered sequence permits fractions with a common factor. If d divides n and d > 1,
multiplying a minimizing fraction with denominator d by the common factor n / d
preserves every Euclidean quotient. Thus a(n) is at most a(d). Taking d to be
the least prime factor of n shows that logarithmic witnesses at odd primes
suffice. The prime 2 is absorbed in the constant.
-/

namespace OMA.R_oeis_a378568_R2
open OMA.S_oeis_a378568
open Filter Asymptotics

/-- A common factor of numerator and denominator leaves each Euclidean quotient unchanged. -/
theorem scale_weight (k : ℕ) (hk : 0 < k) (n m : ℕ) :
    cfWeight (k * n) (k * m) = cfWeight n m := by
  induction m using Nat.strong_induction_on generalizing n with
  | h m ih =>
    by_cases hm : m = 0
    · subst m
      simp [cfWeight]
    have hkm : k * m ≠ 0 := Nat.mul_ne_zero hk.ne' hm
    rw [cfWeight.eq_1 (k * n) (k * m), dif_neg hkm, cfWeight.eq_1 n m, dif_neg hm, Nat.mul_div_mul_left _ _ hk,
      Nat.mul_mod_mul_left, ih (n % m) (Nat.mod_lt _ (Nat.pos_of_ne_zero hm)) m]

theorem attains {n : ℕ} (hn : 1 < n) :
    ∃ m, 1 ≤ m ∧ m < n ∧ a n = cfWeight n m := by
  have h : {w | ∃ m, 1 ≤ m ∧ m < n ∧ w = cfWeight n m}.Nonempty :=
    ⟨cfWeight n 1, 1, le_rfl, hn, rfl⟩
  rw [a, if_neg hn.ne']
  exact Nat.sInf_mem h

theorem weight_upper {n m : ℕ} (hm : 1 ≤ m) (hmn : m < n) : a n ≤ cfWeight n m := by
  rw [a, if_neg (show n ≠ 1 by omega)]
  exact Nat.sInf_le ⟨m, hm, hmn, rfl⟩

theorem antitone_divisibility {d n : ℕ} (hd : 1 < d) (hn : 0 < n) (h : d ∣ n) :
    a n ≤ a d := by
  obtain ⟨k, rfl⟩ := h
  have hk : 0 < k := Nat.pos_of_ne_zero (by intro hzero; simp [hzero] at hn)
  obtain ⟨m, hm, hmd, he⟩ := attains hd
  rw [Nat.mul_comm d k, he, ← scale_weight k hk]
  exact weight_upper (Nat.mul_pos hk hm) (Nat.mul_lt_mul_of_pos_left hmd hk)

/-- Euclidean witnesses of logarithmic weight at primes congruent to one modulo four. -/
def H1 : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ p : ℕ, p.Prime → p % 4 = 1 →
    ∃ m, 0 < m ∧ m < p ∧ (cfWeight p m : ℝ) ≤ C * Real.log (p : ℝ)

/-- Euclidean witnesses of logarithmic weight at primes congruent to three modulo four. -/
def H2 : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ p : ℕ, p.Prime → p % 4 = 3 →
    ∃ m, 0 < m ∧ m < p ∧ (cfWeight p m : ℝ) ≤ C * Real.log (p : ℝ)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a378568.main := by
  rintro ⟨C, hC, h1⟩ ⟨D, hD, h3⟩
  let K := max (max C D) ((a 2 : ℝ) / Real.log 2)
  have hK : 0 ≤ K := le_trans hC ((le_max_left C D).trans (le_max_left ..))
  refine IsBigO.of_bound K ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  let p := n.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hpd : p ∣ n := Nat.minFac_dvd n
  have hpn : p ≤ n := Nat.le_of_dvd (by omega) hpd
  have hlog : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp.one_le)
  have hbound : (a p : ℝ) ≤ K * Real.log (p : ℝ) := by
    by_cases hp2 : p = 2
    · rw [hp2]
      norm_num only [Nat.cast_ofNat]
      exact (div_le_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))).mp (le_max_right ..)
    obtain ho := hp.odd_of_ne_two hp2
    have hc : p % 4 = 1 ∨ p % 4 = 3 := by obtain ⟨v, hv⟩ := ho; omega
    rcases hc with hc | hc
    · obtain ⟨m, hm, hmp, hw⟩ := h1 p hp hc
      exact (show (a p : ℝ) ≤ cfWeight p m by exact_mod_cast weight_upper hm hmp).trans
        (hw.trans (mul_le_mul_of_nonneg_right ((le_max_left C D).trans (le_max_left ..)) hlog))
    · obtain ⟨m, hm, hmp, hw⟩ := h3 p hp hc
      exact (show (a p : ℝ) ≤ cfWeight p m by exact_mod_cast weight_upper hm hmp).trans
        (hw.trans (mul_le_mul_of_nonneg_right ((le_max_right C D).trans (le_max_left ..)) hlog))
  have hlogn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
  simp only [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg (a n) : (0 : ℝ) ≤ _), abs_of_nonneg hlogn]
  have hlelog : Real.log (p : ℝ) ≤ Real.log (n : ℝ) :=
    Real.log_le_log (by exact_mod_cast hp.pos) (by exact_mod_cast hpn)
  exact (show (a n : ℝ) ≤ a p by exact_mod_cast antitone_divisibility hp.one_lt (by omega) hpd).trans
    (hbound.trans (mul_le_mul_of_nonneg_left hlelog hK))

end OMA.R_oeis_a378568_R2
