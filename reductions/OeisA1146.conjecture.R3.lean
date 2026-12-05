import FormalConjectures.OEIS.«1146»

-- Reduction OeisA1146.conjecture.R3 of $a(n) = 2^(2^n)$
-- Credit: @julianibarz
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- Write k = 2^e * u with u odd. The order of 2 modulo k^4-1 divides k. H2 says that the odd
-- part u never contributes to that order: k^4-1 already divides 2^(2^h)-1 for some 2^h dividing k.
-- H1 is then a question about divisors of 2^(2^h)-1, the product of the Fermat numbers
-- F_0, ..., F_(h-1): a multiple k of 2^h with k^4-1 dividing that product must be a power of two.
-- The power-of-two case (4 * s must divide 2^s, so s = 2^n with n at least 2) is proved below.
-- Reference: M. F. Hasler, OEIS A001146 (2015), https://oeis.org/A001146.

namespace OMA.R_OeisA1146_conjecture_R3

theorem pow_two_divisibility_iff {t : ℕ} :
    (2 ^ t) ^ 4 - 1 ∣ 2 ^ (2 ^ t) - 1 ↔ t * 4 ∣ 2 ^ t := by
  rw [← pow_mul]
  constructor
  · intro h
    have hrem := Nat.mod_eq_zero_of_dvd h
    rw [Nat.pow_sub_one_mod_pow_sub_one] at hrem
    have hzero : 2 ^ t % (t * 4) = 0 := by
      by_contra hne
      have hlt : 1 < 2 ^ (2 ^ t % (t * 4)) := by
        exact one_lt_pow₀ (by decide : 1 < (2 : ℕ)) hne
      omega
    exact Nat.dvd_of_mod_eq_zero hzero
  · rintro ⟨j, hj⟩
    rw [hj, pow_mul 2 (t * 4) j]
    exact Nat.sub_one_dvd_pow_sub_one (2 ^ (t * 4)) j

theorem classification_of_power_two {t : ℕ}
    (h : (2 ^ t) ^ 4 - 1 ∣ 2 ^ (2 ^ t) - 1) : ∃ n : ℕ, 2 ≤ n ∧ t = 2 ^ n := by
  have h' := pow_two_divisibility_iff.mp h
  have ht : t ∣ 2 ^ t := dvd_trans (dvd_mul_right t 4) h'
  obtain ⟨n, _, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp ht
  refine ⟨n, ?_, rfl⟩
  by_contra hn
  interval_cases n <;> norm_num at h'

/-- Fermat-product step: if 2^h divides k and k^4-1 divides 2^(2^h)-1 = F_0 F_1 ... F_(h-1),
then k is a power of two. This is the target restricted to numbers whose order of 2 modulo
k^4-1 is a power of two (since 2^h divides k, 2^(2^h)-1 divides 2^k-1). -/
def H1 : Prop :=
  ∀ k h : ℕ, 1 < k → 2 ^ h ∣ k → k ^ 4 - 1 ∣ 2 ^ (2 ^ h) - 1 → ∃ s : ℕ, k = 2 ^ s

/-- Odd-part step: for a solution k, the order of 2 modulo k^4-1 is a power of two, that is,
k^4-1 already divides 2^(2^h)-1 for some power 2^h dividing k. True for k = 2^(2^n) (take 2^h = k). -/
def H2 : Prop :=
  ∀ k : ℕ, 1 < k → k ^ 4 - 1 ∣ 2 ^ k - 1 → ∃ h : ℕ, 2 ^ h ∣ k ∧ k ^ 4 - 1 ∣ 2 ^ (2 ^ h) - 1

theorem main : H1 → H2 → type_of% @OeisA1146.conjecture := by
  intro h1 h2 k hdiv hk
  obtain ⟨h, hh, hN⟩ := h2 k hk hdiv
  obtain ⟨s, rfl⟩ := h1 k h hk hh hN
  obtain ⟨n, hn, hs⟩ := classification_of_power_two hdiv
  exact ⟨n, hn, by simp [OeisA1146.a, hs]⟩

end OMA.R_OeisA1146_conjecture_R3
