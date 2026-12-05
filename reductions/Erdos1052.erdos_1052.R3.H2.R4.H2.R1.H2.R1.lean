import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R4_H2_R1

/-!
# Eliminate even exponents and collapse odd-power 2-adic valuations for primes `p ≡ 7 (mod 8)`

For any odd prime `p` and exponent `e = n.factorization p`:
- When `e` is even (`e = k + k`), `p ^ k` is odd, so `p ^ e = (p ^ k) ^ 2 ≡ 1 (mod 4)` and
  `1 + p ^ e ≡ 2 (mod 4)`. Thus `4 ∤ 1 + p ^ e`, giving `(1 + p ^ e).factorization 2 ≤ 1`
  unconditionally.
- When `e` is odd (`e = 2 * k + 1`), `1 + p ^ e = (1 + p) * q` for an odd natural number `q`,
  so `(1 + p ^ e).factorization 2 = (1 + p).factorization 2` (independent of `e`).

Consequently, bounding `(1 + p ^ n.factorization p).factorization 2` for primes `p ≡ 7 (mod 8)`
dividing a unitary perfect number `n` reduces to bounding `(1 + p).factorization 2` in two
remaining odd-exponent regimes:
- `H1`: simple primes (`n.factorization p = 1`) with `p % 8 = 7`.
- `H2`: odd higher-power primes (`Odd (n.factorization p)` and `3 ≤ n.factorization p`) with
  `p % 8 = 7`.
-/

namespace OMA.R_Erdos1052_erdos_1052_R3_H2_R4_H2_R1_H2_R1

/-- For an odd base `p` and even exponent `e`, `1 + p ^ e ≡ 2 (mod 4)`, so its 2-adic valuation
is at most `1`. -/
private lemma two_val_one_add_pow_even_le_one {p e : ℕ} (hp : p % 2 = 1) (he : Even e) :
    (1 + p ^ e).factorization 2 ≤ 1 := by
  rcases he with ⟨k, rfl⟩
  have hodd : p ^ k % 2 = 1 := by
    rw [Nat.pow_mod, hp, one_pow]
    rfl
  have hsq : p ^ (k + k) % 4 = 1 := by
    rw [pow_add, Nat.mul_mod]
    have h4 : p ^ k % 4 = 1 ∨ p ^ k % 4 = 3 := by omega
    rcases h4 with h | h <;> simp [h]
  have hmod4 : (1 + p ^ (k + k)) % 4 = 2 := by
    rw [Nat.add_mod, hsq]
  by_contra! hgt
  have h2 : 2 ≤ (1 + p ^ (k + k)).factorization 2 := by omega
  have hdvd : 4 ∣ 1 + p ^ (k + k) :=
    (Nat.pow_dvd_pow 2 h2).trans (Nat.ordProj_dvd (1 + p ^ (k + k)) 2)
  omega

/-- For an odd base `p` and odd exponent `2 * k + 1`, `1 + p ^ (2 * k + 1) = (1 + p) * q` for
some odd natural number `q`. -/
private lemma exists_odd_cofactor_one_add_pow_odd {p : ℕ} (hp : p % 2 = 1) :
    ∀ k : ℕ, ∃ q : ℕ, q % 2 = 1 ∧ 1 + p ^ (2 * k + 1) = (1 + p) * q := by
  intro k
  induction k with
  | zero =>
    refine ⟨1, rfl, ?_⟩
    simp
  | succ k ih =>
    rcases ih with ⟨q, hq_odd, hq_eq⟩
    obtain ⟨m, rfl⟩ : ∃ m, p = 2 * m + 1 := ⟨p / 2, by omega⟩
    have hq_pos : 1 ≤ q := by omega
    have hle : 2 * m ≤ q * (2 * m + 1) ^ 2 := by nlinarith
    refine ⟨q * (2 * m + 1) ^ 2 - 2 * m, ?_, ?_⟩
    · have hmul_odd : (q * (2 * m + 1) ^ 2) % 2 = 1 := by
        rw [Nat.mul_mod, hq_odd, Nat.pow_mod, hp]
      omega
    · have hadd : (1 + (2 * m + 1)) * (q * (2 * m + 1) ^ 2 - 2 * m) +
          (1 + (2 * m + 1)) * (2 * m) =
          (1 + (2 * m + 1)) * (q * (2 * m + 1) ^ 2) := by
        rw [← Nat.mul_add, Nat.sub_add_cancel hle]
      have hstep : (1 + (2 * m + 1)) * (q * (2 * m + 1) ^ 2) =
          (1 + (2 * m + 1) ^ (2 * k + 1)) * (2 * m + 1) ^ 2 := by
        rw [← mul_assoc, ← hq_eq]
      have hexp : 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by omega
      rw [hexp, pow_add]
      have hsq : (1 + (2 * m + 1)) * (2 * m) + 1 = (2 * m + 1) ^ 2 := by ring
      have hdist : (1 + (2 * m + 1) ^ (2 * k + 1)) * (2 * m + 1) ^ 2 =
          (2 * m + 1) ^ 2 + (2 * m + 1) ^ (2 * k + 1) * (2 * m + 1) ^ 2 := by ring
      omega

/-- For an odd base `p` and odd exponent `e`, `(1 + p ^ e).factorization 2 = (1 + p).factorization 2`. -/
private lemma two_val_one_add_pow_odd {p e : ℕ} (hp : p % 2 = 1) (he : Odd e) :
    (1 + p ^ e).factorization 2 = (1 + p).factorization 2 := by
  rcases he with ⟨k, rfl⟩
  rcases exists_odd_cofactor_one_add_pow_odd hp k with ⟨q, hq_odd, hq_eq⟩
  rw [hq_eq, Nat.factorization_mul (by omega) (by omega), Finsupp.add_apply]
  have hq0 : q.factorization 2 = 0 :=
    Nat.factorization_eq_zero_of_not_dvd (by omega)
  omega

/-- Bound the 2-adic valuation of `1 + p` for simple prime divisors `p ≡ 7 (mod 8)` of `n`. -/
def H1 : Prop :=
  ∃ D : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ p ∈ n.primeFactors, p % 8 = 7 → n.factorization p = 1 →
      (1 + p).factorization 2 ≤ D

/-- Bound the 2-adic valuation of `1 + p` for odd higher-power prime divisors `p ≡ 7 (mod 8)`
of `n`. -/
def H2 : Prop :=
  ∃ D : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ p ∈ n.primeFactors, p % 8 = 7 → Odd (n.factorization p) → 3 ≤ n.factorization p →
      (1 + p).factorization 2 ≤ D

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R3_H2_R4_H2_R1.H2 := by
  rintro ⟨D1, hD1⟩ ⟨D2, hD2⟩
  refine ⟨max 1 (max D1 D2), ?_⟩
  intro n hn p hp h7
  have hp_odd : p % 2 = 1 := by omega
  rcases Nat.even_or_odd (n.factorization p) with heven | hodd
  · exact (two_val_one_add_pow_even_le_one hp_odd heven).trans (le_max_left _ _)
  · rw [two_val_one_add_pow_odd hp_odd hodd]
    by_cases h1 : n.factorization p = 1
    · exact (hD1 n hn p hp h7 h1).trans ((le_max_left D1 D2).trans (le_max_right 1 _))
    · have hge3 : 3 ≤ n.factorization p := by
        rcases hodd with ⟨k, hk⟩
        omega
      exact (hD2 n hn p hp h7 hodd hge3).trans ((le_max_right D1 D2).trans (le_max_right 1 _))

end OMA.R_Erdos1052_erdos_1052_R3_H2_R4_H2_R1_H2_R1
