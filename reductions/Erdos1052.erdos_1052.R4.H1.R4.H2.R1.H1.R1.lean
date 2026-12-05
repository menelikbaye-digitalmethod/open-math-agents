import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R4_H2_R1

-- Reduction Erdos1052.erdos_1052.R4.H1.R4.H2.R1.H1.R1 of step Erdos1052.erdos_1052.R4.H1.R4.H2.R1.H1
-- Credit: @LiJiaHua1024

/-!
# Exact `{3, 5, 7}`-Adic Valuation Decomposition of the Unitary Divisor Balance Equation

For any unitary perfect number `n` and any odd prime `q`, taking the `q`-adic valuation of both
sides of the unitary divisor balance identity
`∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n` yields the exact decomposition



Indeed:
1. The factor `2` on the right-hand side has `2.factorization q = 0` since `q` is an odd prime.
2. If `q ∣ n`, then `n.factorization q ≥ 1`, so `q ∣ q ^ n.factorization q` and hence
   `(1 + q ^ n.factorization q).factorization q = 0`.
3. If `2 ∉ n.primeFactors`, then `n.factorization 2 = 0` and
   `(1 + 2 ^ 0).factorization q = 2.factorization q = 0`, so the binary term appears
   unconditionally.
4. Every remaining odd prime `p ∈ (n.primeFactors.erase 2).erase q` has either
   `n.factorization p = 1` or `2 ≤ n.factorization p`. In the simple case `n.factorization p = 1`,
   `q ∣ 1 + p` holds if and only if `p % q = q - 1`; all other simple odd primes contribute `0`.

Applying this decomposition to `q = 3, 5, 7` reduces `Erdos1052.erdos_1052.R4.H1.R4.H2.R1.H1`
(uniformly bounding `n.factorization 3 + n.factorization 5 + n.factorization 7`) cleanly to three
orthogonal `{3, 5, 7}`-adic source bounds:
- `H1`: uniform bound on the `{3, 5, 7}`-adic valuations of the binary factor `1 + 2 ^ v₂(n)`;
- `H2`: uniform bound on the `{3, 5, 7}`-adic valuations from simple odd primes `p ∥ n`
  (`p % 3 = 2`, `p % 5 = 4`, `p % 7 = 6`);
- `H3`: uniform bound on the `{3, 5, 7}`-adic valuations from odd higher-power components
  `p ^ e ∥ n` (`p ≠ 2, q` and `2 ≤ e`).
-/

namespace OMA.R_Erdos1052_erdos_1052_R4_H1_R4_H2_R1_H1_R1

open Finset
open scoped BigOperators

/-- Uniform bound on the combined `{3, 5, 7}`-adic valuation of the binary unitary factor
`1 + 2 ^ v₂(n)`. -/
def H1 : Prop :=
  ∃ B₁ : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (1 + 2 ^ n.factorization 2).factorization 3 +
    (1 + 2 ^ n.factorization 2).factorization 5 +
    (1 + 2 ^ n.factorization 2).factorization 7 ≤ B₁

/-- Uniform bound on the combined `{3, 5, 7}`-adic valuation contributed by simple odd primes
`p ∥ n` with `p % 3 = 2`, `p % 5 = 4`, and `p % 7 = 6` respectively. -/
def H2 : Prop :=
  ∃ B₂ : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∑ p ∈ ((n.primeFactors.erase 2).erase 3).filter
      (fun p => n.factorization p = 1 ∧ p % 3 = 2), (1 + p).factorization 3) +
    (∑ p ∈ ((n.primeFactors.erase 2).erase 5).filter
      (fun p => n.factorization p = 1 ∧ p % 5 = 4), (1 + p).factorization 5) +
    (∑ p ∈ ((n.primeFactors.erase 2).erase 7).filter
      (fun p => n.factorization p = 1 ∧ p % 7 = 6), (1 + p).factorization 7) ≤ B₂

/-- Uniform bound on the combined `{3, 5, 7}`-adic valuation contributed by odd prime-power
components `p ^ e ∥ n` with `p ≠ 2, q` and `2 ≤ e` for `q ∈ {3, 5, 7}`. -/
def H3 : Prop :=
  ∃ B₃ : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∑ p ∈ ((n.primeFactors.erase 2).erase 3).filter
      (fun p => 2 ≤ n.factorization p), (1 + p ^ n.factorization p).factorization 3) +
    (∑ p ∈ ((n.primeFactors.erase 2).erase 5).filter
      (fun p => 2 ≤ n.factorization p), (1 + p ^ n.factorization p).factorization 5) +
    (∑ p ∈ ((n.primeFactors.erase 2).erase 7).filter
      (fun p => 2 ≤ n.factorization p), (1 + p ^ n.factorization p).factorization 7) ≤ B₃

lemma vq_one_add_q_pow_eq_zero {q e : ℕ} (hq : q.Prime) (he : e ≠ 0) :
    (1 + q ^ e).factorization q = 0 := by
  have hqdvd : q ∣ q ^ e := dvd_pow_self q he
  have hndvd : ¬ q ∣ 1 + q ^ e := fun h => hq.not_dvd_one ((Nat.dvd_add_left hqdvd).mp h)
  exact Nat.factorization_eq_zero_of_not_dvd hndvd

lemma vq_one_add_two_pow_zero {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) :
    (1 + 2 ^ 0).factorization q = 0 := by
  have hndvd : ¬ q ∣ 2 := fun hd => hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hd)
  exact Nat.factorization_eq_zero_of_not_dvd (by simpa using hndvd)

lemma vq_one_add_eq_zero_of_mod_ne {p q : ℕ} (hq : q.Prime) (hp : p % q ≠ q - 1) :
    (1 + p).factorization q = 0 := by
  refine Nat.factorization_eq_zero_of_not_dvd fun hdvd => ?_
  have hmod : (1 + p) % q = 0 := Nat.mod_eq_zero_of_dvd hdvd
  have hlt : p % q < q := Nat.mod_lt p hq.pos
  have hq2le : 2 ≤ q := hq.two_le
  have h1 : 1 + p % q < q := by omega
  have h2 : (1 + p) % q = 1 + p % q := by
    rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < q), Nat.mod_eq_of_lt h1]
  omega

lemma sum_erase_q (n q : ℕ) (hq : q.Prime) :
    ∑ p ∈ n.primeFactors, (1 + p ^ n.factorization p).factorization q =
      ∑ p ∈ n.primeFactors.erase q, (1 + p ^ n.factorization p).factorization q := by
  by_cases hqm : q ∈ n.primeFactors
  · rw [← Finset.add_sum_erase _ _ hqm]
    have he : n.factorization q ≠ 0 :=
      Finsupp.mem_support_iff.mp (by rw [Nat.support_factorization]; exact hqm)
    rw [vq_one_add_q_pow_eq_zero hq he, zero_add]
  · rw [Finset.erase_eq_of_notMem hqm]

lemma sum_split_two (n q : ℕ) (hq : q.Prime) (hq2 : q ≠ 2) :
    ∑ p ∈ n.primeFactors.erase q, (1 + p ^ n.factorization p).factorization q =
      (1 + 2 ^ n.factorization 2).factorization q +
      ∑ p ∈ (n.primeFactors.erase 2).erase q, (1 + p ^ n.factorization p).factorization q := by
  by_cases h2 : 2 ∈ n.primeFactors
  · have h2' : 2 ∈ n.primeFactors.erase q := Finset.mem_erase.mpr ⟨hq2.symm, h2⟩
    rw [← Finset.add_sum_erase _ _ h2', Finset.erase_right_comm]
  · have h2' : 2 ∉ n.primeFactors.erase q := fun h => h2 (Finset.mem_of_mem_erase h)
    have hf2 : n.factorization 2 = 0 :=
      Finsupp.notMem_support_iff.mp (by rw [Nat.support_factorization]; exact h2)
    rw [hf2, vq_one_add_two_pow_zero hq hq2, zero_add, Finset.erase_right_comm,
      Finset.erase_eq_of_notMem h2']

lemma sum_odd_split (n q : ℕ) (hq : q.Prime) :
    ∑ p ∈ (n.primeFactors.erase 2).erase q, (1 + p ^ n.factorization p).factorization q =
      ∑ p ∈ ((n.primeFactors.erase 2).erase q).filter
        (fun p => n.factorization p = 1 ∧ p % q = q - 1), (1 + p).factorization q +
      ∑ p ∈ ((n.primeFactors.erase 2).erase q).filter
        (fun p => 2 ≤ n.factorization p), (1 + p ^ n.factorization p).factorization q := by
  set S := (n.primeFactors.erase 2).erase q
  rw [← Finset.sum_filter_add_sum_filter_not S (fun p => n.factorization p = 1)]
  congr 1
  · rw [← Finset.sum_filter_add_sum_filter_not
      (S.filter (fun p => n.factorization p = 1)) (fun p => p % q = q - 1)]
    have hzero :
        ∑ p ∈ (S.filter (fun p => n.factorization p = 1)).filter (fun p => ¬ p % q = q - 1),
          (1 + p ^ n.factorization p).factorization q = 0 := by
      refine Finset.sum_eq_zero fun p hp => ?_
      obtain ⟨hp1, hmod⟩ := Finset.mem_filter.mp hp
      obtain ⟨_, he1⟩ := Finset.mem_filter.mp hp1
      rw [he1, pow_one]
      exact vq_one_add_eq_zero_of_mod_ne hq hmod
    rw [hzero, add_zero]
    have hfilt : (S.filter (fun p => n.factorization p = 1)).filter (fun p => p % q = q - 1) =
        S.filter (fun p => n.factorization p = 1 ∧ p % q = q - 1) := by
      ext p
      simp [and_assoc]
    rw [hfilt]
    refine Finset.sum_congr rfl fun p hp => ?_
    obtain ⟨_, he1, _⟩ := Finset.mem_filter.mp hp
    rw [he1, pow_one]
  · refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext p
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hpS, hne1⟩
      have hpm : p ∈ n.primeFactors :=
        Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hpS)
      have hne0 : n.factorization p ≠ 0 :=
        Finsupp.mem_support_iff.mp (by rw [Nat.support_factorization]; exact hpm)
      exact ⟨hpS, by omega⟩
    · rintro ⟨hpS, hge2⟩
      exact ⟨hpS, by omega⟩

lemma q_adic_valuation_decomp {n q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hq : q.Prime) (hq2 : q ≠ 2) :
    n.factorization q =
      (1 + 2 ^ n.factorization 2).factorization q +
      ∑ p ∈ ((n.primeFactors.erase 2).erase q).filter
        (fun p => n.factorization p = 1 ∧ p % q = q - 1), (1 + p).factorization q +
      ∑ p ∈ ((n.primeFactors.erase 2).erase q).filter
        (fun p => 2 ≤ n.factorization p), (1 + p ^ n.factorization p).factorization q := by
  have hprod := OMA.R_Erdos1052_erdos_1052_R4.balance_eq hn
  have hfac := congrArg (fun m => m.factorization q) hprod
  have hqndvd2 : ¬ q ∣ 2 := fun hd => hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hd)
  rw [Nat.factorization_prod (fun _ _ => by positivity), Finsupp.finsetSum_apply,
    Nat.factorization_mul (by decide : (2 : ℕ) ≠ 0) hn.2.ne', Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd hqndvd2, zero_add] at hfac
  rw [← hfac, sum_erase_q n q hq, sum_split_two n q hq hq2, sum_odd_split n q hq, add_assoc]

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R4_H1_R4_H2_R1.H1 := by
  rintro ⟨B1, hB1⟩ ⟨B2, hB2⟩ ⟨B3, hB3⟩
  refine ⟨B1 + B2 + B3, fun n hn => ?_⟩
  have h3 := q_adic_valuation_decomp hn (by decide : Nat.Prime 3) (by decide : (3 : ℕ) ≠ 2)
  have h5 := q_adic_valuation_decomp hn (by decide : Nat.Prime 5) (by decide : (5 : ℕ) ≠ 2)
  have h7 := q_adic_valuation_decomp hn (by decide : Nat.Prime 7) (by decide : (7 : ℕ) ≠ 2)
  simp only [Nat.reduceSub] at h3 h5 h7
  have hb1 := hB1 n hn
  have hb2 := hB2 n hn
  have hb3 := hB3 n hn
  omega

end OMA.R_Erdos1052_erdos_1052_R4_H1_R4_H2_R1_H1_R1
