import OMAReductions.R_mse_3219050_R1

/-!
Split the simultaneous-prime problem using factorization of sums of odd
powers and a variable divisor test. If a prime divides both n²-1 and
(2^n)²-1, it divides one of the proposed primes. For n > 9 it is
strictly smaller than either. This test allows a different prime for
each n. The residual step asks for a prime square-root certificate
only when both this test and the aligned-power obstruction are absent.
-/

namespace OMA.R_mse_3219050_R1_H3_R2

/-- If an odd exponent divides the exponent of two, a sum with a
nontrivial power of the same degree has an algebraic factor. -/
def H1 : Prop :=
  ∀ n a d : ℕ, 1 < a → 1 < d → Odd d → d ∣ n →
    ¬ (2 ^ n + a ^ d).Prime

/-- Find a small prime witnessing the square congruence on the
remaining indices. The two auxiliary conditions discard aligned
powers and indices detected by the variable divisor test. -/
def H2 : Prop :=
  ∀ n : ℕ, 9 < n → Odd n → 3 ∣ n →
    (∀ a d : ℕ, 1 < a → 1 < d → Odd d → d ∣ n → n ≠ a ^ d) →
    Nat.Coprime (n ^ 2 - 1) ((2 ^ n) ^ 2 - 1) →
    ∃ q : ℕ, q.Prime ∧ q ^ 2 ≤ 2 ^ n + n ∧ n ^ 2 ≡ (2 ^ n) ^ 2 [MOD q]

lemma growth (n : ℕ) (hn : 10 ≤ n) : n ^ 2 + n < 2 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    rw [pow_succ (2 : ℕ) k]
    nlinarith only [ih, hk, Nat.mul_le_mul_right k hk]

lemma excludes_divisor {n q : ℕ} (hn : n ≤ 2 ^ n) (hq : q.Prime)
    (hs : n ^ 2 ≡ (2 ^ n) ^ 2 [MOD q]) (hlt : q < 2 ^ n - n)
    (hm : (2 ^ n - n).Prime) (hp : (2 ^ n + n).Prime) : False := by
  have hd := (Nat.modEq_iff_dvd' (Nat.pow_le_pow_left hn 2)).mp hs
  rw [sq_tsub_sq] at hd
  rcases hq.dvd_mul.mp hd with h | h
  · have e := (Nat.prime_dvd_prime_iff_eq hq hp).mp h
    omega
  · have e := (Nat.prime_dvd_prime_iff_eq hq hm).mp h
    omega

theorem main : H1 → H2 → OMA.R_mse_3219050_R1.H3 := by
  intro power residual n odd three hm hp
  by_cases small : n ≤ 9
  · obtain ⟨k, hk⟩ := odd
    omega
  have large := growth n (by omega)
  have hsq : 100 ≤ n ^ 2 := by
    simpa using (Nat.pow_le_pow_left (show 10 ≤ n by omega) 2)
  have hpos : 1 ≤ n ^ 2 := by omega
  have hX : n ≤ 2 ^ n := Nat.lt_two_pow_self.le
  have hXpos : 1 ≤ (2 ^ n) ^ 2 := Nat.succ_le_of_lt (by positivity : 0 < (2 ^ n : ℕ) ^ 2)
  have cleared : Nat.Coprime (n ^ 2 - 1) ((2 ^ n) ^ 2 - 1) := by
    apply Nat.coprime_of_dvd
    intro q hq hd ht
    have h1 := (Nat.modEq_iff_dvd' hpos).mpr hd
    have h2 := (Nat.modEq_iff_dvd' hXpos).mpr ht
    have hbd := Nat.le_of_dvd (by omega : 0 < n ^ 2 - 1) hd
    exact excludes_divisor hX hq (h1.symm.trans h2) (by omega) hm hp
  have primitive : ∀ a d : ℕ, 1 < a → 1 < d → Odd d → d ∣ n → n ≠ a ^ d := by
    intro a d ha hd hodd hdn hna
    apply power n a d ha hd hodd hdn
    simpa only [← hna] using hp
  obtain ⟨q, hq, hbd, hs⟩ := residual n (by omega) odd three primitive cleared
  have hnn : 2 * n < n ^ 2 := by
    have h := Nat.mul_le_mul_right n (show 3 ≤ n by omega)
    nlinarith only [h, small]
  have hlt : q < 2 ^ n - n := by
    by_contra! h
    have hqq := Nat.mul_le_mul_right q (show 2 ≤ q from hq.two_le)
    rw [sq] at hbd
    omega
  exact (excludes_divisor hX hq hs hlt hm hp).elim

end OMA.R_mse_3219050_R1_H3_R2
