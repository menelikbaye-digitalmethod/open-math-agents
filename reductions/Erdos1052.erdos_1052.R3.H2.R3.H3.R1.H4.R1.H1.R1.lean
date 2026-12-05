import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R3_H3_R1_H4_R1
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.ZMod.Basic

/-!
# Multiplicative order modulo Fermat prime divisors and simple vs. repeated Fermat factors

In `Erdos1052.erdos_1052.R3.H2.R3.H3.R1.H4.R1.H1`, we want a uniform bound `K` on `k` whenever
`2^(2^k) + 1 ∣ n` for a unitary perfect number `n` (`0 < n` and
`∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n`).

We prove in `theorem main`:
1. Every prime divisor `q ∣ 2^(2^k) + 1` is odd (`q ≠ 2`), has `(2 : ZMod q)^(2^k) = -1`,
   multiplicative order `orderOf (2 : ZMod q) = 2^(k + 1)`, and therefore satisfies
   `2^(k + 1) ∣ q - 1` and `2^(k + 1) + 1 ≤ q` by Lagrange's theorem in `(ZMod q)ˣ`.
2. Since `2^(2^k) + 1 ∣ n`, every `q ∈ (2^(2^k) + 1).primeFactors` belongs to `n.primeFactors`
   and contributes the unitary divisor factor `1 + q ^ n.factorization q ∣ 2 * n`.
3. We split according to whether every prime factor of `2^(2^k) + 1` is simple in `n` (`H1`:
   `n.factorization q = 1` and `1 + q ∣ 2 * n` for all `q ∈ (2^(2^k) + 1).primeFactors`) or
   `2^(2^k) + 1` shares a repeated prime factor `q ≥ 2^(k + 1) + 1` with `n` (`H2`:
   `2 ≤ n.factorization q` and `q^2 ∣ n`).
-/

-- Credit: @dotneet

namespace OMA.R_Erdos1052_erdos_1052_R3_H2_R3_H3_R1_H4_R1_H1_R1

open Finset

/-- Bound on Fermat index `k` when every prime factor of `2^(2^k) + 1` is simple in `n`. -/
def H1 : Prop :=
  ∃ K : ℕ, ∀ n k : ℕ, 0 < n →
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n →
    2 ^ (2 ^ k) + 1 ∣ n →
    (∀ q ∈ (2 ^ (2 ^ k) + 1).primeFactors,
      q ∈ n.primeFactors ∧ q ≠ 2 ∧ 2 ^ (k + 1) ∣ q - 1 ∧ 2 ^ (k + 1) + 1 ≤ q ∧
      n.factorization q = 1 ∧ 1 + q ∣ 2 * n) →
    k ≤ K

/-- Bound on Fermat index `k` when `2^(2^k) + 1` shares a repeated prime factor `q ≥ 2^(k + 1) + 1` with `n`. -/
def H2 : Prop :=
  ∃ K : ℕ, ∀ n k : ℕ, 0 < n →
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n →
    2 ^ (2 ^ k) + 1 ∣ n →
    (∃ q ∈ n.primeFactors, q.Prime ∧ q ≠ 2 ∧ q ∣ 2 ^ (2 ^ k) + 1 ∧
      2 ^ (k + 1) ∣ q - 1 ∧ 2 ^ (k + 1) + 1 ≤ q ∧
      2 ≤ n.factorization q ∧ q ^ 2 ∣ n ∧ 1 + q ^ n.factorization q ∣ 2 * n) →
    k ≤ K

theorem fermat_prime_divisor_congruence {k q : ℕ} (hq : q.Prime) (hd : q ∣ 2 ^ (2 ^ k) + 1) :
    q ≠ 2 ∧ 2 ^ (k + 1) ∣ q - 1 ∧ 2 ^ (k + 1) + 1 ≤ q := by
  have h2pow_pos : 0 < 2 ^ k := by positivity
  have h2dvd : 2 ∣ 2 ^ (2 ^ k) := dvd_pow_self 2 h2pow_pos.ne'
  have hq2 : q ≠ 2 := by
    rintro rfl
    have h1 : 2 ∣ 1 := (Nat.dvd_add_right h2dvd).mp hd
    omega
  have hq_gt2 : 2 < q := lt_of_le_of_ne hq.two_le hq2.symm
  let _ : Fact q.Prime := ⟨hq⟩
  let _ : Fact (2 < q) := ⟨hq_gt2⟩
  have htwo_ne0 : (2 : ZMod q) ≠ 0 := by
    intro h0
    have hz : ((2 : ℕ) : ZMod q) = 0 := by exact_mod_cast h0
    have hd2 : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp hz
    have := Nat.le_of_dvd (by decide) hd2
    omega
  have hpow_neg1 : (2 : ZMod q) ^ (2 ^ k) = -1 := by
    have hz := (ZMod.natCast_eq_zero_iff (2 ^ (2 ^ k) + 1) q).mpr hd
    push_cast at hz
    exact eq_neg_of_add_eq_zero_left hz
  have hnot1 : (2 : ZMod q) ^ (2 ^ k) ≠ 1 := by
    rw [hpow_neg1]
    exact ZMod.neg_one_ne_one
  have hfull1 : (2 : ZMod q) ^ (2 ^ (k + 1)) = 1 := by
    rw [pow_succ 2 k, pow_mul, hpow_neg1]
    exact neg_one_sq
  have hord : orderOf (2 : ZMod q) = 2 ^ (k + 1) :=
    orderOf_eq_prime_pow hnot1 hfull1
  have hu_dvd : orderOf (2 : ZMod q) ∣ q - 1 :=
    orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one htwo_ne0)
  rw [hord] at hu_dvd
  have hq_sub_pos : 0 < q - 1 := by omega
  have hle : 2 ^ (k + 1) ≤ q - 1 := Nat.le_of_dvd hq_sub_pos hu_dvd
  exact ⟨hq2, hu_dvd, by omega⟩

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R3_H2_R3_H3_R1_H4_R1.H1 := by
  rintro ⟨K1, hK1⟩ ⟨K2, hK2⟩
  refine ⟨max K1 K2, fun n k hn hprod hdvd => ?_⟩
  have hprops : ∀ q ∈ (2 ^ (2 ^ k) + 1).primeFactors,
      q ∈ n.primeFactors ∧ q.Prime ∧ q ≠ 2 ∧ q ∣ 2 ^ (2 ^ k) + 1 ∧
      2 ^ (k + 1) ∣ q - 1 ∧ 2 ^ (k + 1) + 1 ≤ q ∧
      1 ≤ n.factorization q ∧ 1 + q ^ n.factorization q ∣ 2 * n := by
    intro q hqF
    have hq_pr : q.Prime := Nat.prime_of_mem_primeFactors hqF
    have hq_dvdF : q ∣ 2 ^ (2 ^ k) + 1 := Nat.dvd_of_mem_primeFactors hqF
    have hq_dvd_n : q ∣ n := hq_dvdF.trans hdvd
    have hq_mem_n : q ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hq_pr, hq_dvd_n, hn.ne'⟩
    obtain ⟨hq2, hmod, hge⟩ := fermat_prime_divisor_congruence hq_pr hq_dvdF
    have hfac_pos : 1 ≤ n.factorization q :=
      hq_pr.factorization_pos_of_dvd hn.ne' hq_dvd_n
    have hdvd_2n : 1 + q ^ n.factorization q ∣ 2 * n := by
      rw [← hprod]
      exact Finset.dvd_prod_of_mem (fun p => 1 + p ^ n.factorization p) hq_mem_n
    exact ⟨hq_mem_n, hq_pr, hq2, hq_dvdF, hmod, hge, hfac_pos, hdvd_2n⟩
  by_cases hrep : ∃ q ∈ (2 ^ (2 ^ k) + 1).primeFactors, 2 ≤ n.factorization q
  · obtain ⟨q, hqF, hq2fac⟩ := hrep
    obtain ⟨hq_mem, hq_pr, hq2, hq_dvdF, hmod, hge, _, hdvd_2n⟩ := hprops q hqF
    have hq_sq : q ^ 2 ∣ n := (hq_pr.pow_dvd_iff_le_factorization hn.ne').mpr hq2fac
    exact (hK2 n k hn hprod hdvd
      ⟨q, hq_mem, hq_pr, hq2, hq_dvdF, hmod, hge, hq2fac, hq_sq, hdvd_2n⟩).trans (le_max_right K1 K2)
  · refine (hK1 n k hn hprod hdvd (fun q hqF => ?_)).trans (le_max_left K1 K2)
    obtain ⟨hq_mem, _, hq2, _, hmod, hge, hfac1, hdvd_2n⟩ := hprops q hqF
    have hfac_lt : n.factorization q < 2 := lt_of_not_ge (fun h => hrep ⟨q, hqF, h⟩)
    have hfac_eq1 : n.factorization q = 1 := by omega
    rw [hfac_eq1, pow_one] at hdvd_2n
    exact ⟨hq_mem, hq2, hmod, hge, hfac_eq1, hdvd_2n⟩

end OMA.R_Erdos1052_erdos_1052_R3_H2_R3_H3_R1_H4_R1_H1_R1
