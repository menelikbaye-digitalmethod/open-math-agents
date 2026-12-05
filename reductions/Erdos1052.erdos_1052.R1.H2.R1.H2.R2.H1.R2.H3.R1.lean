import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R2_H1_R2
import Mathlib.NumberTheory.LegendreSymbol.Basic

/-!
# Sources of simple Mersenne prime factors

Every simple Mersenne prime dividing a unitary perfect number occurs in a
factor of its unitary divisor sum. Mersenne primes are 3 modulo 4, so none
can divide a factor with even exponent, including the binary factor here.
A supplying component is either an odd simple non-Mersenne prime or a
repeated odd prime raised to an odd exponent.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R2_H1_R2_H3_R1

open OMA.R_Erdos1052_erdos_1052_R1 (prod_eq_two_mul)

private lemma mersenne_mod_four {p k : ℕ} (hp : p.Prime) (hk : p + 1 = 2 ^ k) :
    p % 4 = 3 := by
  have hp2 := hp.two_le
  have hk2 : 2 ≤ k := by
    by_contra! h
    interval_cases k <;> norm_num at hk <;> omega
  have hdiv : 4 ∣ p + 1 := by
    rw [hk]
    exact Nat.pow_dvd_pow 2 hk2
  omega

private lemma odd_exponent_of_dvd_add_one {p q e : ℕ} (hp : p.Prime)
    (hmod : p % 4 = 3) (hd : p ∣ 1 + q ^ e) : Odd e := by
  by_contra h
  obtain ⟨j, rfl⟩ := Nat.not_odd_iff_even.mp h
  let : Fact p.Prime := ⟨hp⟩
  have hz : ((1 + q ^ (j + j) : ℕ) : ZMod p) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).2 hd
  push_cast at hz
  rw [← two_mul, pow_mul'] at hz
  have hs : ((q : ZMod p) ^ j) ^ 2 = -1 := by
    linear_combination hz
  exact (ZMod.mod_four_ne_three_of_sq_eq_neg_one hs) hmod

private lemma supplied_by_odd_component {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : 4 ∣ padicValNat 2 n) (hp : p ∈ n.primeFactors)
    (hM : p + 1 = 2 ^ (p + 1).factorization 2) :
    ∃ q ∈ n.primeFactors.erase 2,
      Odd (n.factorization q) ∧ p ∣ 1 + q ^ n.factorization q := by
  have hprime := Nat.prime_of_mem_primeFactors hp
  have hmod := mersenne_mod_four hprime hM
  have hd : p ∣ ∏ q ∈ n.primeFactors, (1 + q ^ n.factorization q) := by
    rw [prod_eq_two_mul hn]
    exact (Nat.dvd_of_mem_primeFactors hp).trans (dvd_mul_left n 2)
  obtain ⟨q, hq, hqd⟩ := hprime.prime.exists_mem_finset_dvd hd
  have hodd := odd_exponent_of_dvd_add_one hprime hmod hqd
  have hq2 : q ≠ 2 := by
    rintro rfl
    rw [Nat.factorization_def n Nat.prime_two] at hodd
    rcases hodd with ⟨j, hj⟩
    omega
  exact ⟨q, Finset.mem_erase.mpr ⟨hq2, hq⟩, hodd, hqd⟩

private lemma source_dichotomy {n : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n) (ha : 4 ∣ padicValNat 2 n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    {p : ℕ} (hp : p ∈ n.primeFactors) (hM : p + 1 = 2 ^ (p + 1).factorization 2) :
    (∃ q ∈ (n.primeFactors.erase 2) \ S,
      q + 1 ≠ 2 ^ (q + 1).factorization 2 ∧ p ∣ q + 1) ∨
    (∃ q ∈ S, Odd (n.factorization q) ∧ p ∣ 1 + q ^ n.factorization q) := by
  obtain ⟨q, hq, hodd, hd⟩ := supplied_by_odd_component hn ha hp hM
  by_cases hqS : q ∈ S
  · exact Or.inr ⟨q, hqS, hodd, hd⟩
  have hqP := Finset.mem_of_mem_erase hq
  have hq2 := Finset.ne_of_mem_erase hq
  have hprime := Nat.prime_of_mem_primeFactors hqP
  have hpow := hprime.pow_dvd_iff_le_factorization hn.2.ne' (k := 2)
  have hnot : ¬ 2 ≤ n.factorization q :=
    fun h => hqS ((hS q).2 ⟨hprime, hq2, hpow.mpr h⟩)
  have he : n.factorization q = 1 := by
    have := (hprime.dvd_iff_one_le_factorization hn.2.ne').mp
      (Nat.dvd_of_mem_primeFactors hqP)
    omega
  have hd' : p ∣ q + 1 := by simpa [he, add_comm] using hd
  refine Or.inl ⟨q, Finset.mem_sdiff.mpr ⟨hq, hqS⟩, ?_, hd'⟩
  intro hqM
  rw [hqM] at hd'
  have heq := (Nat.prime_dvd_prime_iff_eq (Nat.prime_of_mem_primeFactors hp)
    Nat.prime_two).mp ((Nat.prime_of_mem_primeFactors hp).dvd_of_dvd_pow hd')
  have hmod := mersenne_mod_four (Nat.prime_of_mem_primeFactors hp) hM
  omega

-- Count the Mersenne primes supplied by a simple odd component.
def H1 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    4 ≤ padicValNat 2 n → n.factorization 3 = 1 →
    padicValNat 2 n + 1 =
      ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 →
    3 ∈ ((n.primeFactors.erase 2) \ S).filter (fun p => p + 1 = 2 ^ (p + 1).factorization 2) →
    let P := (n.primeFactors.erase 2) \ S
    (P.filter (fun p => p + 1 = 2 ^ (p + 1).factorization 2 ∧
      ∃ q ∈ P, q + 1 ≠ 2 ^ (q + 1).factorization 2 ∧ p ∣ q + 1)).card ≤ K

-- Count the Mersenne primes supplied by a repeated component of odd exponent.
def H2 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    4 ≤ padicValNat 2 n → n.factorization 3 = 1 →
    padicValNat 2 n + 1 =
      ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 →
    3 ∈ ((n.primeFactors.erase 2) \ S).filter (fun p => p + 1 = 2 ^ (p + 1).factorization 2) →
    let P := (n.primeFactors.erase 2) \ S
    (P.filter (fun p => p + 1 = 2 ^ (p + 1).factorization 2 ∧
      ∃ q ∈ S, Odd (n.factorization q) ∧ p ∣ 1 + q ^ n.factorization q)).card ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R2_H1_R2.H3 := by
  classical
  rintro ⟨K₁, h₁⟩ ⟨K₂, h₂⟩
  refine ⟨K₁ + K₂, ?_⟩
  intro n hn hsquare S hS hlarge hprod ha h3 hres hmin he3 hbal hthree
  have hb₁ := h₁ n hn hsquare S hS hlarge hprod ha h3 hres hmin he3 hbal hthree
  have hb₂ := h₂ n hn hsquare S hS hlarge hprod ha h3 hres hmin he3 hbal hthree
  let P := (n.primeFactors.erase 2) \ S
  let M := P.filter (fun p => p + 1 = 2 ^ (p + 1).factorization 2)
  let A := P.filter (fun p => p + 1 = 2 ^ (p + 1).factorization 2 ∧
    ∃ q ∈ P, q + 1 ≠ 2 ^ (q + 1).factorization 2 ∧ p ∣ q + 1)
  let B := P.filter (fun p => p + 1 = 2 ^ (p + 1).factorization 2 ∧
    ∃ q ∈ S, Odd (n.factorization q) ∧ p ∣ 1 + q ^ n.factorization q)
  have hcover : M ⊆ A ∪ B := by
    intro p hp
    obtain ⟨hpP, hpM⟩ := Finset.mem_filter.mp hp
    have hpn := Finset.mem_of_mem_erase (Finset.mem_sdiff.mp hpP).1
    rcases source_dichotomy hn ha hS hpn hpM with h | h
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hpP, hpM, h⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hpP, hpM, h⟩)
  exact (Finset.card_le_card hcover).trans
    ((Finset.card_union_le A B).trans (Nat.add_le_add hb₁ hb₂))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R2_H1_R2_H3_R1
