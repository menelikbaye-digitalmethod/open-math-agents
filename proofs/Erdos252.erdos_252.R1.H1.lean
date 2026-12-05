import OMAReductions.R_Erdos252_erdos_252_R1
import Mathlib

open Erdos252
open scoped Nat

theorem OMA.solution : OMA.R_Erdos252_erdos_252_R1.H1 := by
  intro hcrit k hk
  have hbound : ∀ n : ℕ, (ArithmeticFunction.sigma k n : ℝ) ≤ ((2:ℝ) ^ (k+1)) ^ n := by
    intro n
    have h1 : ArithmeticFunction.sigma k n ≤ n ^ (k+1) := by
      rw [ArithmeticFunction.sigma_apply]
      calc ∑ d ∈ n.divisors, d ^ k ≤ ∑ d ∈ n.divisors, n ^ k :=
            Finset.sum_le_sum (fun d hd => Nat.pow_le_pow_left (Nat.divisor_le hd) k)
        _ = n.divisors.card * n ^ k := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ n * n ^ k := Nat.mul_le_mul_right _ (Nat.card_divisors_le_self n)
        _ = n ^ (k+1) := by ring
    have h2 : n ^ (k+1) ≤ (2 ^ (k+1)) ^ n := by
      have hn : n ≤ 2 ^ n := (Nat.lt_two_pow_self).le
      calc n ^ (k+1) ≤ (2 ^ n) ^ (k+1) := Nat.pow_le_pow_left hn _
        _ = (2 ^ (k+1)) ^ n := by rw [← pow_mul, ← pow_mul, mul_comm]
    exact_mod_cast h1.trans h2
  have hsum : Summable (fun n : ℕ => (ArithmeticFunction.sigma k n : ℝ) / (n ! : ℝ)) := by
    refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
      (Real.summable_pow_div_factorial ((2:ℝ) ^ (k+1)))
    exact div_le_div_of_nonneg_right (hbound n) (by positivity)
  rintro ⟨r, hr⟩
  obtain ⟨N, hN, hne⟩ := hcrit k hk r.den r.den_pos
  have hsplit := Summable.sum_add_tsum_nat_add' (k := N+1)
    (f := fun n : ℕ => (ArithmeticFunction.sigma k n : ℝ) / (n ! : ℝ))
    (hsum.comp_injective (add_left_injective (N+1)))
  unfold erdos_252_sum at hr
  obtain ⟨c, hc⟩ := Nat.dvd_factorial r.den_pos hN
  have hd : (r.den : ℝ) ≠ 0 := by positivity
  have hA : (N ! : ℝ) * r = ((r.num * c : ℤ) : ℝ) := by
    rw [hc, Rat.cast_def]; push_cast; field_simp
  set B : ℕ := ∑ i ∈ Finset.range (N+1), (N ! / i !) * ArithmeticFunction.sigma k i with hBdef
  have hB : (N ! : ℝ) * ∑ i ∈ Finset.range (N+1),
      (ArithmeticFunction.sigma k i : ℝ) / (i ! : ℝ) = (B : ℝ) := by
    rw [hBdef, Finset.mul_sum, Nat.cast_sum]
    refine Finset.sum_congr rfl (fun i hi => ?_)
    have hi' : i ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [Nat.cast_mul, Nat.cast_div (Nat.factorial_dvd_factorial hi') (by positivity)]
    field_simp
  refine hne (r.num * c - B) ?_
  calc _ = (N ! : ℝ) * ∑' i : ℕ, (ArithmeticFunction.sigma k (i + (N+1)) : ℝ)
          / ((i + (N+1)) ! : ℝ) := by
        rw [← tsum_mul_left]
        congr 1
        funext m
        rw [show N + 1 + m = m + (N+1) by ring, ArithmeticFunction.sigma_apply]
        push_cast
        ring
    _ = (N ! : ℝ) * r - (N ! : ℝ) * ∑ i ∈ Finset.range (N+1),
          (ArithmeticFunction.sigma k i : ℝ) / (i ! : ℝ) := by
        rw [hr, ← hsplit]; ring
    _ = _ := by rw [hA, hB]; push_cast; ring
