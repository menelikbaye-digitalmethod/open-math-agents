import OMAReductions.R_oeis_a174341_R1
import Mathlib.NumberTheory.Primorial
import Mathlib.Algebra.GCDMonoid.FinsetLemmas

/-! If the rational expression were integral, its cleared-denominator equation
would force `n + 1` to divide a squarefree Bernoulli denominator. -/

open Finset

private theorem bernoulliDenDvdPrimorial (j : ℕ) :
    (bernoulli' j).den ∣ primorial (j + 1) := by
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' j
  · rw [← bernoulli_eq_bernoulli'_of_ne_one (by omega)]
    let primes := (range (2 * k + 2)).filter (fun q => q.Prime ∧ (q - 1) ∣ 2 * k)
    let correction := ∑ q ∈ primes, (1 : ℚ) / q
    obtain ⟨z, hz⟩ := Bernoulli.vonStaudt_clausen k
    change (z : ℚ) = bernoulli (2 * k) + correction at hz
    rw [eq_sub_of_add_eq hz.symm]
    refine (Rat.sub_den_dvd_lcm _ _).trans ?_
    simp only [Rat.den_intCast, Nat.lcm_one_left]
    refine (Rat.den_sum_dvd_lcm_den primes _).trans (Finset.lcm_dvd fun q hq => ?_)
    obtain ⟨hqRange, hqPrime, _⟩ := Finset.mem_filter.mp hq
    rw [one_div, Rat.inv_natCast_den_of_pos hqPrime.pos]
    exact hqPrime.dvd_primorial_iff.mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hqRange))
  · rcases k with _ | k
    · rw [show 2 * 0 + 1 = 1 by rfl, bernoulli'_one]
      change (1 / ((2 : ℕ) : ℚ)).den ∣ primorial 2
      rw [one_div, Rat.inv_natCast_den_of_pos (by decide : 0 < (2 : ℕ)), primorial_two]
    · rw [bernoulli'_eq_zero_of_odd ⟨k + 1, rfl⟩ (by omega)]
      simp

theorem OMA.solution : OMA.R_oeis_a174341_R1.H3 := by
  intro n _ _ notSquarefree integral
  let m : ℕ := n + 1
  let B := bernoulli' n
  let value := OMA.S_oeis_a174341.q n
  change value.den = 1 at integral
  have mNonzero : (m : ℚ) ≠ 0 := by positivity
  have cleared : value * (m : ℚ) ^ 2 = (B.num : ℚ) * m + B.den := by
    have hmCast : (m : ℚ) = (n : ℚ) + 1 := by simp [m]
    unfold value OMA.S_oeis_a174341.q
    rw [← hmCast]
    field_simp
    simp [B, mul_comm]
  have clearedInt : value.num * (m : ℤ) ^ 2 = B.num * m + B.den := by
    rw [← Rat.coe_int_num_of_den_eq_one integral] at cleared
    exact_mod_cast cleared
  have denominatorDivisible : (m : ℤ) ∣ (B.den : ℤ) := by
    refine ⟨value.num * m - B.num, ?_⟩
    linear_combination -clearedInt
  have denominatorSquarefree : Squarefree B.den :=
    (squarefree_primorial _).squarefree_of_dvd (bernoulliDenDvdPrimorial n)
  exact notSquarefree (denominatorSquarefree.squarefree_of_dvd
    (Int.natCast_dvd_natCast.mp denominatorDivisible))
