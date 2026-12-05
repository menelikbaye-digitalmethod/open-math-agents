import OMAReductions.R_OeisA243512_conjecture_R2

/-! The abundancy difference after adjoining a coprime prime power. -/

open Finset OeisA243512
open scoped ArithmeticFunction.sigma

private lemma abundancyDiff_mul_gcd {n : ℕ} (hn : n ≠ 0) :
    abundancyDiff n * n.gcd (σ 1 n) + n = σ 1 n := by
  have hle : n ≤ σ 1 n := by
    rw [ArithmeticFunction.sigma_one_apply]
    exact single_le_sum (f := fun d => d) (fun _ _ => Nat.zero_le _) (Nat.mem_divisors_self n hn)
  have hdiv : n / n.gcd (σ 1 n) ≤ σ 1 n / n.gcd (σ 1 n) :=
    Nat.div_le_div_right hle
  have hcast : (∑ d ∈ n.divisors, (d : ℤ)) = (σ 1 n : ℤ) := by
    rw [ArithmeticFunction.sigma_one_apply, Nat.cast_sum]
  have hdiff : abundancyDiff n = σ 1 n / n.gcd (σ 1 n) - n / n.gcd (σ 1 n) := by
    simp only [abundancyDiff, if_neg hn, hcast, Rat.num_mkRat, Rat.den_mkRat,
      Int.natAbs_natCast, ← Int.natCast_ediv, ← Int.ofNat_sub hdiv, Int.toNat_natCast]
  rw [hdiff, Nat.sub_mul, Nat.div_mul_cancel (Nat.gcd_dvd_right _ _),
    Nat.div_mul_cancel (Nat.gcd_dvd_left _ _), Nat.sub_add_cancel hle]

-- Step H1 of reduction OeisA243512.conjecture.R2 (reductions/OeisA243512.conjecture.R2.lean)
-- Credit: @julianibarz

theorem OMA.solution : OMA.R_OeisA243512_conjecture_R2.H1 := by
  intro m p e hm hp hpm
  dsimp only
  have hcop : m.Coprime (p ^ e) := (hp.coprime_iff_not_dvd.mpr hpm).symm.pow_right e
  have hsum : (p ^ e).Coprime (∑ j ∈ range (e + 1), p ^ j) := by
    apply Nat.Coprime.pow_left
    rw [sum_range_succ', pow_zero]
    simpa only [pow_succ, ← sum_mul, Nat.coprime_mul_right_add_right] using Nat.coprime_one_right p
  have hsigma : σ 1 (m * p ^ e) = σ 1 m * (∑ j ∈ range (e + 1), p ^ j) := by
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop,
      ArithmeticFunction.sigma_one_apply_prime_pow hp]
  have hgcd : (m * p ^ e).gcd (σ 1 (m * p ^ e)) =
      m.gcd (σ 1 m * (∑ j ∈ range (e + 1), p ^ j)) * (p ^ e).gcd (σ 1 m) := by
    rw [Nat.gcd_comm (m * p ^ e), hcop.gcd_mul, hsigma, Nat.gcd_comm _ m,
      hsum.symm.gcd_mul_right_cancel, Nat.gcd_comm (σ 1 m)]
  rw [← hgcd, ← hsigma]
  exact abundancyDiff_mul_gcd (Nat.mul_ne_zero hm.ne' (pow_ne_zero e hp.ne_zero))
