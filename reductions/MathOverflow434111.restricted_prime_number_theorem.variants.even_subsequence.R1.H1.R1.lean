import OMAReductions.R_MathOverflow434111_restricted_prime_number_theorem_variants_even_subsequence_R1
import Mathlib

/-!
Use logarithmically normalized von Mangoldt weights on sums of the first 2k
primes. Only proper prime powers can contribute an error, and each contributes
at most one. The prime squares are the substantial exceptional case: by the
ordinary prime number theorem S(2m) = O(m^2 log m), and the number of proper
prime powers of exponent at least three up to X is O(X^(1/3) log X).
Strict increase of the prime sums transfers this bound to their indices.
-/

namespace OMA.R_MathOverflow434111_restricted_prime_number_theorem_variants_even_subsequence_R1_H1_R1
open Filter Asymptotics MathOverflow434111
open scoped BigOperators ArithmeticFunction Classical

/-- Analytic estimate on the residue class with normalized Mangoldt weights. -/
def H1 : Prop :=
  (fun m : ℕ => ∑ k ∈ Finset.Icc 1 m,
    if S (2*k) % 3 = 1 then Λ (S (2*k)) / Real.log (S (2*k)) else 0)
    ~[atTop] (fun m : ℕ => (m : ℝ) / (2 * Real.log m))

/-- Sparse intersection of the sequence with the proper prime powers. -/
def H2 : Prop :=
  (fun m : ℕ => (((Finset.Icc 1 m).filter (fun k =>
    IsPrimePow (S (2*k)) ∧ ¬ Nat.Prime (S (2*k)) ∧ S (2*k) % 3 = 1)).card : ℝ))
    =o[atTop] (fun m : ℕ => (m : ℝ) / (2 * Real.log m))

private theorem weight_error (n : ℕ) :
    ‖(if n % 3 = 1 then Λ n / Real.log n else 0) -
      (if n.Prime ∧ n % 3 = 1 then (1 : ℝ) else 0)‖ ≤
      (if IsPrimePow n ∧ ¬ n.Prime ∧ n % 3 = 1 then (1 : ℝ) else 0) := by
  classical
  by_cases hr : n % 3 = 1
  · by_cases hp : n.Prime
    · have hpos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hp.one_lt)
      simp [hr, hp, ArithmeticFunction.vonMangoldt_apply_prime hp, hpos.ne']
    · by_cases hpow : IsPrimePow n
      · have hn : 1 < n := hpow.one_lt
        have hpos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn)
        have hnonneg := div_nonneg (ArithmeticFunction.vonMangoldt_nonneg (n := n)) hpos.le
        simpa [hr, hp, hpow, Real.norm_eq_abs, abs_of_nonneg hnonneg, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg, abs_of_nonneg hpos.le] using
          (div_le_one hpos).mpr (ArithmeticFunction.vonMangoldt_le_log (n := n))
      · simp [hr, hp, hpow, ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hpow]
  · simp [hr]

theorem main : H1 → H2 → OMA.R_MathOverflow434111_restricted_prime_number_theorem_variants_even_subsequence_R1.H1 := by
  classical
  intro hw hs
  let W (m : ℕ) : ℝ := ∑ k ∈ Finset.Icc 1 m,
    if S (2*k) % 3 = 1 then Λ (S (2*k)) / Real.log (S (2*k)) else 0
  let P (m : ℕ) : ℝ := ((Finset.Icc 1 m).filter (fun k =>
    Nat.Prime (S (2*k)) ∧ S (2*k) % 3 = 1)).card
  let E (m : ℕ) : ℝ := ((Finset.Icc 1 m).filter (fun k =>
    IsPrimePow (S (2*k)) ∧ ¬ Nat.Prime (S (2*k)) ∧ S (2*k) % 3 = 1)).card
  have hbound : (W - P) =O[atTop] E := by
    apply IsBigO.of_bound'
    apply Filter.Eventually.of_forall
    intro m
    rw [Pi.sub_apply, show ‖E m‖ = E m by simp [E]]
    dsimp only [W, P, E]
    rw [← Finset.sum_boole, ← Finset.sum_sub_distrib]
    exact (norm_sum_le _ _).trans (by
      simpa only [Finset.sum_boole] using
        (Finset.sum_le_sum (s := Finset.Icc 1 m) (fun k _ => weight_error (S (2*k)))))
  have err := hbound.trans_isLittleO hs
  have main := (show W ~[atTop] (fun m : ℕ => (m : ℝ) / (2 * Real.log m)) from hw).sub_isLittleO err
  unfold OMA.R_MathOverflow434111_restricted_prime_number_theorem_variants_even_subsequence_R1.H1
  simpa only [sub_sub_cancel, P] using main

end OMA.R_MathOverflow434111_restricted_prime_number_theorem_variants_even_subsequence_R1_H1_R1

