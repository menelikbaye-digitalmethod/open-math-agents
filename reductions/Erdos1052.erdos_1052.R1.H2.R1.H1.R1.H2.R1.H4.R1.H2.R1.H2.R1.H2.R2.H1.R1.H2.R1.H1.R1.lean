import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R2_H1_R1_H2_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H2.R1.H2.R1.H2.R2.H1.R1.H2.R1.H1.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H2.R1.H2.R1.H2.R2.H1.R1.H2.R1.H1
-- Credit: @muhuuh

/-!
Removes the primes s for which 4s + 1 is prime, and splits the rest by s modulo 3.

Let s >= 151 be a prime with s = 3 (mod 8) and let S be a set of primes as in the target.
5 divides 4^s + 1 (s is odd), so 5 is in S, and 3 divides 5 + 1, so by uniqueness of suppliers
no other element q of S has 3 | q + 1.

If p = 4s + 1 is prime, then p = 5 (mod 8), so 2 is not a square modulo p and Euler's criterion
gives 2^(2s) = 2^((p-1)/2) = -1 (mod p): p divides 4^s + 1 and p lies in S. Since s is a prime
above 3, s = 1 or 2 (mod 3). If s = 2 (mod 3) then 3 | 4s + 1, so p is not prime. Hence s = 1
(mod 3) and 3 | 4s + 2 = p + 1, while also 3 | 5 + 1 with 5 in S and p /= 5: contradiction.
(This also covers p = 4 (mod 5), where 5 | p + 1.)

So only two classes remain:
H1: s = 2 (mod 3) (then 4s + 1 is divisible by 3);
H2: s = 1 (mod 3) and 4s + 1 is not prime.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R2_H1_R1_H2_R1_H1_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (five_dvd_two_pow_add_one)

/-- The arithmetic core for the primes s = 2 (mod 3). -/
def H1 : Prop :=
  ∃ S0 : ℕ, ∀ s : ℕ, s.Prime → 151 ≤ s → s % 8 = 3 → s % 3 = 2 →
    ∀ S : Finset ℕ, (∀ q ∈ S, q.Prime ∧ q ≠ 2 ∧ q ≠ 11) → 7 ∈ S → 13 ∉ S →
      (∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 11 → q ∣ 4 ^ s + 1 → q ∈ S) →
      (∀ q ∈ S, ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 11 → c ∣ q + 1 → c ∈ S) →
      (∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 11 → ∀ q ∈ S, ∀ q' ∈ S,
        c ∣ q + 1 → c ∣ q' + 1 → q = q') →
      (∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 11 → c ∣ 4 ^ s + 1 → ∀ q ∈ S, ¬ c ∣ q + 1) →
      (∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 11 → ∀ q ∈ S, ¬ c * c ∣ q + 1) →
      s ≤ S0

/-- The arithmetic core for the primes s = 1 (mod 3) with 4s + 1 composite. -/
def H2 : Prop :=
  ∃ S0 : ℕ, ∀ s : ℕ, s.Prime → 151 ≤ s → s % 8 = 3 → s % 3 = 1 → ¬ (4 * s + 1).Prime →
    ∀ S : Finset ℕ, (∀ q ∈ S, q.Prime ∧ q ≠ 2 ∧ q ≠ 11) → 7 ∈ S → 13 ∉ S →
      (∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 11 → q ∣ 4 ^ s + 1 → q ∈ S) →
      (∀ q ∈ S, ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 11 → c ∣ q + 1 → c ∈ S) →
      (∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 11 → ∀ q ∈ S, ∀ q' ∈ S,
        c ∣ q + 1 → c ∣ q' + 1 → q = q') →
      (∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 11 → c ∣ 4 ^ s + 1 → ∀ q ∈ S, ¬ c ∣ q + 1) →
      (∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 11 → ∀ q ∈ S, ¬ c * c ∣ q + 1) →
      s ≤ S0

/-- If s = 3 (mod 8) and p = 4s + 1 is prime, then p divides 4^s + 1 (2 is a non-square mod p). -/
theorem four_s_add_one_dvd {s : ℕ} (hs8 : s % 8 = 3) (hp : (4 * s + 1).Prime) :
    4 * s + 1 ∣ 4 ^ s + 1 := by
  have := Fact.mk hp
  have h2 : (2 : ZMod (4 * s + 1)) ≠ 0 := by
    intro h
    have h' : ((2 : ℕ) : ZMod (4 * s + 1)) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at h'
    have := Nat.le_of_dvd (by norm_num) h'
    omega
  have hns : ¬ IsSquare (2 : ZMod (4 * s + 1)) := by
    rw [ZMod.exists_sq_eq_two_iff (by omega)]
    omega
  have hd : (4 * s + 1) / 2 = 2 * s := by omega
  have hpow : (2 : ZMod (4 * s + 1)) ^ (2 * s) = -1 := by
    rcases ZMod.pow_div_two_eq_neg_one_or_one (4 * s + 1) h2 with h | h
    · exact absurd ((ZMod.euler_criterion (4 * s + 1) h2).mpr h) hns
    · rwa [hd] at h
  have h0 : ((4 ^ s + 1 : ℕ) : ZMod (4 * s + 1)) = 0 := by
    push_cast
    rw [show (4 : ZMod (4 * s + 1)) = 2 ^ 2 by norm_num, ← pow_mul, hpow]
    ring
  exact (ZMod.natCast_eq_zero_iff _ _).mp h0

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R2_H1_R1_H2_R1.H1 := by
  rintro ⟨A, hA⟩ ⟨B, hB⟩
  refine ⟨max A B, ?_⟩
  intro s hs h151 h8 S hS h7 h13 hseed hclos huniq hexcl hsq
  have h3 : s % 3 = 1 ∨ s % 3 = 2 := by
    have h30 : s % 3 ≠ 0 := by
      intro h
      have h3s : 3 ∣ s := Nat.dvd_of_mod_eq_zero h
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hs).mp h3s
      omega
    omega
  rcases h3 with h3 | h3
  · by_cases hp : (4 * s + 1).Prime
    · exfalso
      have hpS := hseed (4 * s + 1) hp (by omega) (by omega) (four_s_add_one_dvd h8 hp)
      have e : (2 : ℕ) ^ (2 * s) = 4 ^ s := by
        rw [pow_mul]
        norm_num
      have h5d : 5 ∣ 4 ^ s + 1 := by
        have h5 := five_dvd_two_pow_add_one (m := 2 * s) (by omega)
        rwa [e] at h5
      have h5S := hseed 5 (by norm_num) (by norm_num) (by norm_num) h5d
      have heq := huniq 3 Nat.prime_three (by norm_num) (by norm_num) 5 h5S (4 * s + 1) hpS
        (by norm_num) (by omega)
      omega
    · exact (hB s hs h151 h8 h3 hp S hS h7 h13 hseed hclos huniq hexcl hsq).trans
        (le_max_right _ _)
  · exact (hA s hs h151 h8 h3 S hS h7 h13 hseed hclos huniq hexcl hsq).trans (le_max_left _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R2_H1_R1_H2_R1_H1_R1
