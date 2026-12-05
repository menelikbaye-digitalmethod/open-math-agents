import OMAReductions.R_Erdos287_erdos_287_variants_prime_conjecture_R1_H2_R1

/-!
The two divisor ranges add to the weighted count of prime pairs. The short
sum can be handled by distribution of a single prime in progressions with
polylogarithmic moduli. The remaining hypothesis is a dyadic prime-pair
lower bound.
-/

open Filter
open scoped BigOperators Classical

namespace OMA.R_Erdos287_erdos_287_variants_prime_conjecture_R1_H2_R1_H3_R1

/-- An upper bound for the short-divisor sum. -/
def H1 : Prop :=
  ∀ᶠ N : ℕ in atTop, (∑ q ∈ ((Finset.Icc 1 N).filter Nat.Prime).filter
      (fun q => N ≤ 2 * q - 1 ∧ Squarefree (2 * q - 1)),
    Real.log q * ∑ d ∈ (2 * q - 1).divisors.filter
      (fun d : ℕ => (d : ℝ) ≤ Real.log N ^ 2),
      (-(ArithmeticFunction.moebius d : ℝ)) * Real.log d) ≤ 2 * (N : ℝ) / 3

/-- A lower bound for the log-weighted count of dyadic prime pairs. -/
def H2 : Prop :=
  ∀ᶠ N : ℕ in atTop, (N : ℝ) / 3 ≤
    ∑ p ∈ (Finset.Icc N (2 * N)).filter Nat.Prime,
      ∑ q ∈ (Finset.Icc 1 N).filter Nat.Prime,
        if p + 1 = 2 * q then Real.log p * Real.log q else 0

/-- Add the two pieces of Möbius inversion before detecting primes. -/
lemma divisor_ranges (N : ℕ) :
    (∑ q ∈ ((Finset.Icc 1 N).filter Nat.Prime).filter
        (fun q => N ≤ 2 * q - 1 ∧ Squarefree (2 * q - 1)),
      Real.log q * ∑ d ∈ (2 * q - 1).divisors.filter
        (fun d : ℕ => (d : ℝ) ≤ Real.log N ^ 2),
        (-(ArithmeticFunction.moebius d : ℝ)) * Real.log d) +
    (∑ q ∈ ((Finset.Icc 1 N).filter Nat.Prime).filter
        (fun q => N ≤ 2 * q - 1 ∧ Squarefree (2 * q - 1)),
      Real.log q * ∑ d ∈ (2 * q - 1).divisors.filter
        (fun d : ℕ => (d : ℝ) > Real.log N ^ 2),
        (-(ArithmeticFunction.moebius d : ℝ)) * Real.log d) =
    ∑ p ∈ (Finset.Icc N (2 * N)).filter Nat.Prime,
      ∑ q ∈ (Finset.Icc 1 N).filter Nat.Prime,
        if p + 1 = 2 * q then Real.log p * Real.log q else 0 := by
  rw [OMA.R_Erdos287_erdos_287_variants_prime_conjecture_R1_H2_R1.diagonal,
    ← Finset.sum_add_distrib]
  simp_rw [← mul_add, OMA.R_Erdos287_erdos_287_variants_prime_conjecture_R1_H2_R1.divisor_split]

theorem main : H1 → H2 → OMA.R_Erdos287_erdos_287_variants_prime_conjecture_R1_H2_R1.H3 := by
  intro hshort hpairs
  unfold H1 at hshort
  unfold H2 at hpairs
  unfold OMA.R_Erdos287_erdos_287_variants_prime_conjecture_R1_H2_R1.H3
  filter_upwards [hshort, hpairs] with N hs hp
  have hsum := divisor_ranges N
  linarith only [hs, hp, hsum]

end OMA.R_Erdos287_erdos_287_variants_prime_conjecture_R1_H2_R1_H3_R1
