import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R1_H2_R1
import Mathlib

-- Reduction Erdos1052.erdos_1052.R2.H1.R1.H2.R1.H2.R1.H3.R1 of step Erdos1052.erdos_1052.R2.H1.R1.H2.R1.H2.R1.H3
-- Credit: @ChristFollower873461

/-!
# Horizontal-Vertical Decomposition of Single-Donor Repeated-Core Factors

We split `OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R1.H3` (uniformly bounding the repeated-core
divisor `w(p) = prod_{q in R} q ^ (p + 1).factorization q` of a single mixed simple-prime
donor `p in A`) into three independent statements:

1. `H1` (unconditional support localization, sixfold slack, and core valuation cap, proved
   in full below as `mixed_donor_support_slack`):
   - `w(p)` equals the product restricted to the active repeated-prime support
     `{q in R : q | p + 1}`;
   - `6 * w(p) <= p + 1` (since `2 * r * w(p) | p + 1` for an odd simple child `r >= 3`);
   - `(p + 1).factorization q <= n.factorization q` for every `q in R`.
2. `H2` (horizontal support bound, multiplicity-free): existence of `Q : Nat` bounding the
   largest repeated prime `q in R` dividing `p + 1` for any `p in A`, independent of exponents.
3. `H3` (vertical pointwise valuation bound at each fixed odd prime `q`): for each fixed odd
   prime `q`, existence of `E : Nat` bounding `(p + 1).factorization q <= E` across `p in A`.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R1_H2_R1_H3_R1

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R2
open OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R1_H2_R1 (two_mul_child_mul_core_dvd_shift)

/-- Unconditional support localization, sixfold shift slack, and core valuation cap for mixed donors. -/
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    let T := S.filter (fun p => ∃ r ∈ S, r ∣ p + 1)
    let A := T.filter (fun p => ∃ q ∈ R, q ∣ p + 1)
    let w := fun p : ℕ => ∏ q ∈ R, q ^ (p + 1).factorization q
    ∀ p ∈ A,
      w p = (∏ q ∈ R.filter (fun q => q ∣ p + 1), q ^ (p + 1).factorization q) ∧
      6 * w p ≤ p + 1 ∧
      ∀ q ∈ R, (p + 1).factorization q ≤ n.factorization q

/-- Multiplicity-free horizontal bound on repeated primes dividing a mixed simple-prime shift. -/
def H2 : Prop :=
  ∃ Q : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    let T := S.filter (fun p => ∃ r ∈ S, r ∣ p + 1)
    let A := T.filter (fun p => ∃ q ∈ R, q ∣ p + 1)
    4 ≤ S.card → R.Nonempty → 4 ≤ n.factorization 2 →
      ∀ p ∈ A, ∀ q ∈ R, q ∣ p + 1 → q ≤ Q

/-- Pointwise vertical valuation bound on `(p + 1).factorization q` at each fixed odd prime `q`. -/
def H3 : Prop :=
  ∀ q : ℕ, q.Prime → q ≠ 2 → ∃ E : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    let T := S.filter (fun p => ∃ r ∈ S, r ∣ p + 1)
    let A := T.filter (fun p => ∃ q' ∈ R, q' ∣ p + 1)
    4 ≤ S.card → R.Nonempty → 4 ≤ n.factorization 2 →
      q ∈ R → ∀ p ∈ A, (p + 1).factorization q ≤ E

/-- Unconditional proof of `H1`. -/
theorem mixed_donor_support_slack : H1 := by
  classical
  intro n hn
  let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
  let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
  let T := S.filter (fun p => ∃ r ∈ S, r ∣ p + 1)
  let A := T.filter (fun p => ∃ q ∈ R, q ∣ p + 1)
  let w := fun p : ℕ => ∏ q ∈ R, q ^ (p + 1).factorization q
  change ∀ p ∈ A,
    w p = (∏ q ∈ R.filter (fun q => q ∣ p + 1), q ^ (p + 1).factorization q) ∧
    6 * w p ≤ p + 1 ∧
    ∀ q ∈ R, (p + 1).factorization q ≤ n.factorization q
  intro p hpA
  have hpT : p ∈ T := (Finset.mem_filter.mp hpA).1
  obtain ⟨hpS, r, hrS, hdr⟩ := Finset.mem_filter.mp hpT
  refine ⟨?_, ?_, ?_⟩
  · symm
    apply Finset.prod_subset (Finset.filter_subset _ _)
    intro q hqR hnot
    have hndvd : ¬ q ∣ p + 1 := fun hd => hnot (Finset.mem_filter.mpr ⟨hqR, hd⟩)
    rw [Nat.factorization_eq_zero_of_not_dvd hndvd, pow_zero]
  · have hdvd : 2 * r * w p ∣ p + 1 := two_mul_child_mul_core_dvd_shift hpS hrS hdr
    have hle : 2 * r * w p ≤ p + 1 := Nat.le_of_dvd (Nat.succ_pos p) hdvd
    obtain ⟨hrpf, hrne2, _⟩ := Finset.mem_filter.mp hrS
    have hr_prime : r.Prime := Nat.prime_of_mem_primeFactors hrpf
    have hr3 : 3 ≤ r := by
      have h2 := hr_prime.two_le
      omega
    have h6 : 6 * w p ≤ 2 * r * w p := by
      calc 6 * w p = (2 * 3) * w p := by ring
        _ ≤ (2 * r) * w p := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hr3)
    exact h6.trans hle
  · intro q hqR
    obtain ⟨hnpos, hbalance⟩ := sum_udiv_of_isUnitaryPerfect hn
    rw [sum_udiv_eq_prod hnpos.ne'] at hbalance
    obtain ⟨hppf, _, hpval1⟩ := Finset.mem_filter.mp hpS
    have hp1_dvd : p + 1 ∣ 2 * n := by
      rw [← hbalance]
      have heq : p + 1 = 1 + p ^ n.factorization p := by rw [hpval1, pow_one, add_comm]
      rw [heq]
      exact Finset.dvd_prod_of_mem _ hppf
    have hval := (Nat.factorization_le_iff_dvd (Nat.succ_ne_zero p)
      (mul_ne_zero (by decide) hnpos.ne')).mpr hp1_dvd q
    have hqne2 : q ≠ 2 := (Finset.mem_filter.mp hqR).2.1
    rw [Nat.factorization_mul (by decide) hnpos.ne', Finsupp.add_apply,
      Nat.prime_two.factorization, Finsupp.single_apply, if_neg hqne2.symm, zero_add] at hval
    exact hval

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R1_H2_R1.H3 := by
  classical
  intro h1 h2 h3
  obtain ⟨Q, hQ⟩ := h2
  let P_odd := (Finset.range (Q + 1)).filter (fun q => q.Prime ∧ q ≠ 2)
  have hexE : ∀ q ∈ P_odd, ∃ E : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
      let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
      let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
      let T := S.filter (fun p => ∃ r ∈ S, r ∣ p + 1)
      let A := T.filter (fun p => ∃ q' ∈ R, q' ∣ p + 1)
      4 ≤ S.card → R.Nonempty → 4 ≤ n.factorization 2 →
        q ∈ R → ∀ p ∈ A, (p + 1).factorization q ≤ E := by
    intro q hqP
    obtain ⟨_, hqp, hq2⟩ := Finset.mem_filter.mp hqP
    exact h3 q hqp hq2
  choose! Ef hEf using hexE
  let Emax := P_odd.sup Ef
  refine ⟨((max 1 Q) ^ Emax) ^ (Q + 1), fun n hn hS4 hRne ha4 p hpA => ?_⟩
  let S := n.primeFactors.filter (fun x => x ≠ 2 ∧ n.factorization x = 1)
  let R := n.primeFactors.filter (fun x => x ≠ 2 ∧ n.factorization x ≠ 1)
  let R_p := R.filter (fun q => q ∣ p + 1)
  obtain ⟨hw_eq, _, _⟩ := h1 n hn p hpA
  have hw_eq' : (∏ q ∈ R, q ^ (p + 1).factorization q) =
      ∏ q ∈ R_p, q ^ (p + 1).factorization q := hw_eq
  change (∏ q ∈ R, q ^ (p + 1).factorization q) ≤ ((max 1 Q) ^ Emax) ^ (Q + 1)
  rw [hw_eq']
  have hsub : R_p ⊆ P_odd := by
    intro q hq
    obtain ⟨hqR, hqdvd⟩ := Finset.mem_filter.mp hq
    obtain ⟨hqpf, hq2, _⟩ := Finset.mem_filter.mp hqR
    have hqle : q ≤ Q := hQ n hn hS4 hRne ha4 p hpA q hqR hqdvd
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hqle),
      Nat.prime_of_mem_primeFactors hqpf, hq2⟩
  have hcard : R_p.card ≤ Q + 1 :=
    (Finset.card_le_card (hsub.trans (Finset.filter_subset _ _))).trans
      (by simp)
  calc (∏ q ∈ R_p, q ^ (p + 1).factorization q)
      ≤ ∏ _q ∈ R_p, (max 1 Q) ^ Emax := by
        apply Finset.prod_le_prod (fun _ _ => Nat.zero_le _)
        intro q hq
        have hqP : q ∈ P_odd := hsub hq
        obtain ⟨hqR, hqdvd⟩ := Finset.mem_filter.mp hq
        have hqle : q ≤ max 1 Q := (hQ n hn hS4 hRne ha4 p hpA q hqR hqdvd).trans (le_max_right 1 Q)
        have hele : (p + 1).factorization q ≤ Emax :=
          (hEf q hqP n hn hS4 hRne ha4 hqR p hpA).trans (Finset.le_sup hqP)
        exact (Nat.pow_le_pow_left hqle _).trans (Nat.pow_le_pow_right (le_max_left 1 Q) hele)
    _ = ((max 1 Q) ^ Emax) ^ R_p.card := Finset.prod_const _
    _ ≤ ((max 1 Q) ^ Emax) ^ (Q + 1) :=
        Nat.pow_le_pow_right (Nat.one_le_pow _ _ (le_max_left 1 Q)) hcard

end OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R1_H2_R1_H3_R1
