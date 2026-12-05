import OMAReductions.R_Erdos1052_erdos_1052_R1
import Mathlib

/-!
# Odd-Prime Cardinality Decomposition for Non-Squarefree Unitary Perfect Numbers

We reduce step `H2` of `Erdos1052.erdos_1052.R1` (uniform boundedness of `padicValNat 2 n` over
unitary perfect numbers with non-squarefree odd part) along the Subbarao–Warren (1966) and
Goto (2007) framework:

1. Without extra hypotheses, we prove:
   - Subbarao–Warren Theorem 1 (`one_le_padicValNat_two`): every unitary perfect number is even
     (`1 ≤ padicValNat 2 n`).
   - Non-squarefree odd-core extraction (`exists_odd_repeated_prime`): if `n / 2 ^ padicValNat 2 n`
     is not squarefree, some odd prime `p ≠ 2` satisfies `2 ≤ n.factorization p`.
   - Two-separated unitary balance (`odd_balance_eq`): separating the `2`-primary component from
     `OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul` yields
     `(1 + 2 ^ a) * ∏ p ∈ P, (1 + p ^ e_p) = 2 ^ (a + 1) * ∏ p ∈ P, p ^ e_p`
     for `P = n.primeFactors.erase 2` and `a = padicValNat 2 n`.
2. This decomposes the problem into two independent statements:
   - `H1` (known, Subbarao–Warren 1966 / Goto 2007): unitary perfect numbers are bounded in terms
     of the number `(n.primeFactors.erase 2).card` of their distinct odd prime factors.
   - `H2` (open core): `(n.primeFactors.erase 2).card` is uniformly bounded across unitary perfect
     numbers possessing a repeated odd prime factor under the normalized balance equation.
-/

-- Credit: @DPS0340

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R3

/-- Known (Subbarao–Warren 1966 / Goto 2007): a unitary perfect number is bounded by a function of
the number of its distinct odd prime factors. -/
def H1 : Prop :=
  ∃ F : ℕ → ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    1 ≤ padicValNat 2 n → n ≤ F (n.primeFactors.erase 2).card

/-- Open core: the number of distinct odd prime factors is uniformly bounded over unitary perfect
numbers with at least one repeated odd prime factor. -/
def H2 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    1 ≤ padicValNat 2 n →
    (∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ 2 ≤ n.factorization p) →
    (1 + 2 ^ padicValNat 2 n) * ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p) =
      2 ^ (padicValNat 2 n + 1) * ∏ p ∈ n.primeFactors.erase 2, p ^ n.factorization p →
    (n.primeFactors.erase 2).card ≤ K

/-- Subbarao–Warren (1966), Theorem 1: every unitary perfect number is even. -/
theorem one_le_padicValNat_two {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    1 ≤ padicValNat 2 n := by
  by_contra hlt
  have ha0 : padicValNat 2 n = 0 := by omega
  have hpos : 0 < n := h.2
  have hn0 : n ≠ 0 := hpos.ne'
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hnot2 : ¬ 2 ∣ n := by
    rcases (padicValNat.eq_zero_iff (p := 2) (n := n)).mp ha0 with h21 | h0 | hnd
    · norm_num at h21
    · exact absurd h0 hn0
    · exact hnd
  have h2notmem : 2 ∉ n.primeFactors := fun hm => hnot2 (Nat.dvd_of_mem_primeFactors hm)
  have hfilt : n.primeFactors.filter (fun p => p ≠ 2) = n.primeFactors := by
    ext p
    simp only [Finset.mem_filter, and_iff_left_iff_imp]
    rintro hp rfl
    exact h2notmem hp
  have hcard : n.primeFactors.card ≤ 1 := by
    have hc := OMA.R_Erdos1052_erdos_1052_R1.card_odd_primeFactors_le h
    rw [hfilt, ha0] at hc
    exact hc
  have hbal := OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul h
  interval_cases hkc : n.primeFactors.card
  · have hemp : n.primeFactors = ∅ := Finset.card_eq_zero.mp hkc
    rw [hemp, Finset.prod_empty] at hbal
    omega
  · obtain ⟨p, hp⟩ := Finset.card_eq_one.mp hkc
    have hself := OMA.R_Erdos1052_erdos_1052_R1.prod_primeFactors_pow_self hn0
    rw [hp, Finset.prod_singleton] at hbal hself
    have hn1 : n = 1 := by omega
    subst hn1
    simp at hkc

/-- If the odd part `n / 2 ^ padicValNat 2 n` is not squarefree, some odd prime divides `n` to at
least the second power. -/
theorem exists_odd_repeated_prime {n : ℕ} (hn0 : n ≠ 0)
    (hnsq : ¬ Squarefree (n / 2 ^ padicValNat 2 n)) :
    ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ 2 ≤ n.factorization p := by
  set m := n / 2 ^ padicValNat 2 n
  have hdvd2 : 2 ^ padicValNat 2 n ∣ n := pow_padicValNat_dvd
  have hmul : n = 2 ^ padicValNat 2 n * m := (Nat.mul_div_cancel' hdvd2).symm
  rw [Nat.squarefree_iff_prime_squarefree, not_forall] at hnsq
  obtain ⟨p, hp_neg⟩ := hnsq
  rw [Classical.not_imp, Classical.not_not] at hp_neg
  obtain ⟨hp, hppm⟩ := hp_neg
  have hp2n : p ^ 2 ∣ n := by
    have hp2m : p ^ 2 ∣ m := by simpa [sq] using hppm
    exact hp2m.trans ⟨2 ^ padicValNat 2 n, by linarith⟩
  have hle : 2 ≤ n.factorization p := (hp.pow_dvd_iff_le_factorization hn0).mp hp2n
  have hpne2 : p ≠ 2 := by
    rintro rfl
    have h2m : 2 ∣ m := dvd_of_mul_left_dvd hppm
    obtain ⟨k, hk⟩ := h2m
    have hpow : 2 ^ (padicValNat 2 n + 1) ∣ n := ⟨k, by
      calc
        n = 2 ^ padicValNat 2 n * m := hmul
        _ = 2 ^ padicValNat 2 n * (2 * k) := by rw [hk]
        _ = 2 ^ (padicValNat 2 n + 1) * k := by rw [pow_succ]; ring⟩
    have hle2 : padicValNat 2 n + 1 ≤ n.factorization 2 :=
      (Nat.prime_two.pow_dvd_iff_le_factorization hn0).mp hpow
    rw [Nat.factorization_def n Nat.prime_two] at hle2
    omega
  exact ⟨p, hp, hpne2, hle⟩

/-- Separating the prime `2` from the unitary divisor product gives the normalized odd-prime
balance equation. -/
theorem odd_balance_eq {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (ha1 : 1 ≤ padicValNat 2 n) :
    (1 + 2 ^ padicValNat 2 n) * ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p) =
      2 ^ (padicValNat 2 n + 1) * ∏ p ∈ n.primeFactors.erase 2, p ^ n.factorization p := by
  have hn0 : n ≠ 0 := h.2.ne'
  have h2dvd : 2 ∣ n :=
    (pow_dvd_pow 2 ha1).trans (pow_padicValNat_dvd (p := 2) (n := n))
  have h2mem : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2dvd, hn0⟩
  have hf2 : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  have hbal := OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul h
  rw [← Finset.mul_prod_erase n.primeFactors (fun p => 1 + p ^ n.factorization p) h2mem, hf2] at hbal
  have hself := OMA.R_Erdos1052_erdos_1052_R1.prod_primeFactors_pow_self hn0
  rw [← Finset.mul_prod_erase n.primeFactors (fun p => p ^ n.factorization p) h2mem, hf2] at hself
  calc
    (1 + 2 ^ padicValNat 2 n) * ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p)
        = 2 * n := hbal
    _ = 2 * (2 ^ padicValNat 2 n * ∏ p ∈ n.primeFactors.erase 2, p ^ n.factorization p) := by
          rw [hself]
    _ = 2 ^ (padicValNat 2 n + 1) * ∏ p ∈ n.primeFactors.erase 2, p ^ n.factorization p := by
          rw [pow_succ]; ring

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1.H2 := by
  rintro ⟨F, hF⟩ ⟨K, hK⟩
  refine ⟨∑ k ∈ Finset.range (K + 1), F k, ?_⟩
  intro n h hnsq
  have ha1 : 1 ≤ padicValNat 2 n := one_le_padicValNat_two h
  have hrep := exists_odd_repeated_prime h.2.ne' hnsq
  have hbal := odd_balance_eq h ha1
  have hcard := hK n h ha1 hrep hbal
  have hnle := hF n h ha1
  have hsum : F (n.primeFactors.erase 2).card ≤ ∑ k ∈ Finset.range (K + 1), F k :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))
  have h2pow : 2 ^ padicValNat 2 n ≤ n := Nat.le_of_dvd h.2 pow_padicValNat_dvd
  have hlt : padicValNat 2 n < 2 ^ padicValNat 2 n := Nat.lt_two_pow_self
  omega

end OMA.R_Erdos1052_erdos_1052_R1_H2_R3
