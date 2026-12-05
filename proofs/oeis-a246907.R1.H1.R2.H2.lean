import OMAReductions.R_oeis_a246907_R1_H1_R2
import Mathlib
namespace SigmaThree
open scoped BigOperators

private def geom (p : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => geom p k + p ^ k

private theorem geom_eq (p k : ℕ) : geom p k = ∑ j ∈ Finset.range k, p ^ j := by
  induction k with
  | zero => simp [geom]
  | succ k ih => rw [geom, Finset.sum_range_succ, ih]

private def sigmaFast (n : ℕ) : ℕ :=
  if n = 0 then 0 else
    let factors := n.primeFactorsList
    (factors.dedup.map fun p => geom p (factors.count p + 1)).prod

private theorem sigmaFast_eq (n : ℕ) : sigmaFast n = ArithmeticFunction.sigma 1 n := by
  by_cases hn : n = 0
  · simp [hn, sigmaFast]
  · rw [sigmaFast, if_neg hn,
      ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hn,
      Finset.prod_list_map_count]
    simp only [Nat.primeFactors, Nat.primeFactorsList_count_eq, geom_eq, mul_one]
    have hs : n.primeFactorsList.dedup.toFinset = n.primeFactorsList.toFinset := by
      ext p
      simp
    rw [← hs]
    apply Finset.prod_congr rfl
    intro p hp
    rw [List.count_eq_one_of_mem (List.nodup_dedup _) (List.mem_toFinset.mp hp), pow_one]

private def rootOK (s : ℕ) : Bool :=
  let total := sigmaFast (s ^ 2)
  let n := total / 3
  decide (s % 2 = 1 → 3 ∣ total → 2 ≤ n → n + sigmaFast n ≠ s ^ 2)

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem rootOK_range : (List.range 1001).all rootOK = true := by
  decide +kernel

/-- A positive root subject to the divisor-sum conditions is greater than 1000. -/
lemma small_roots (s : ℕ) (hs : s ≤ 1000) (ho : Odd s)
    (h3 : 3 ∣ ArithmeticFunction.sigma 1 (s ^ 2))
    (hn : 2 ≤ ArithmeticFunction.sigma 1 (s ^ 2) / 3) :
    let n := ArithmeticFunction.sigma 1 (s ^ 2) / 3
    n + ArithmeticFunction.sigma 1 n ≠ s ^ 2 := by
  have ht := List.all_eq_true.mp rootOK_range s (List.mem_range.mpr (by omega))
  have hv := of_decide_eq_true ht
  simpa only [sigmaFast_eq] using
    hv (Nat.odd_iff.mp ho) (by simpa only [sigmaFast_eq] using h3)
      (by simpa only [sigmaFast_eq] using hn)

end SigmaThree

theorem OMA.solution : OMA.R_oeis_a246907_R1_H1_R2.H2 :=
  SigmaThree.small_roots
