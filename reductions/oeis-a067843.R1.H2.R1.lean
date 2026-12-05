import OMAReductions.R_oeis_a067843_R1

-- Reduction oeis-a067843.R1.H2.R1 of step oeis-a067843.R1.H2
-- Credit: @MarvinRem

/-!
# Step H2 of A067843: the prime power case, split mod 3
Credit: @MarvinRem

Step H2 says: for a prime `q` with `q % 4 = 3` and `b ≥ 2`,
`phi(2 q^b - 3) + 2 ≠ phi(q^b) = q^(b-1) (q - 1)`. Write `N = 2 q^b - 3`.

* `q = 3`: with `b = m + 1`, `N = 3 K` where `K = 2 * 3^m - 1` is coprime to `3`, so
  `phi(N) = 2 phi(K)` and the equation becomes `phi(K) = 3^m - 1 = (K - 1) / 2`.
  This is `H1`, a Lehmer-type statement (`K - 1 = 2 phi(K)`; a composite solution would be a
  Lehmer number, and a prime `K` is impossible).
* `q ≥ 7`: `3` does not divide `N` (else `3 ∣ q`). If a prime `p ≡ 1 (mod 3)` divides `N`, then
  `3 ∣ phi(N)`, so `q^(b-1) (q - 1) ≡ 2 (mod 3)`. This fails when `q ≡ 1 (mod 3)` (the
  product is `≡ 0`) and when `b` is odd and `q ≡ 2 (mod 3)` (the product is `≡ 1`). In those
  cases every prime factor of `N` is `≡ 2 (mod 3)`: this is `H2`.
* `H3` is the remaining case `q ≡ 2 (mod 3)` with `b` even.
-/

namespace OMA.R_oeis_a067843_R1_H2_R1

/-- The case `q = 3`: for `m ≥ 1`, `K = 2 * 3^m - 1` never satisfies `phi(K) = 3^m - 1`. -/
def H1 : Prop :=
  ∀ m : ℕ, 1 ≤ m → Nat.totient (2 * 3 ^ m - 1) ≠ 3 ^ m - 1

/-- The case `q ≥ 7` when every prime factor of `2 q^b - 3` is `≡ 2 (mod 3)`. -/
def H2 : Prop :=
  ∀ q b : ℕ, q.Prime → q % 4 = 3 → 7 ≤ q → 2 ≤ b →
    (∀ p ∈ (2 * q ^ b - 3).primeFactors, p % 3 = 2) →
    Nat.totient (2 * q ^ b - 3) + 2 ≠ Nat.totient (q ^ b)

/-- The remaining case `q ≥ 7`, `q ≡ 2 (mod 3)`, `b` even. -/
def H3 : Prop :=
  ∀ q b : ℕ, q.Prime → q % 4 = 3 → q % 3 = 2 → 7 ≤ q → Even b → 2 ≤ b →
    Nat.totient (2 * q ^ b - 3) + 2 ≠ Nat.totient (q ^ b)

/-- `q^(b-1) (q - 1)` is not `≡ 2 (mod 3)` when `q ≡ 1 (mod 3)`, or when `q ≡ 2 (mod 3)` and
`b` is odd. -/
lemma mod_three_ne_two {q b : ℕ} (hq0 : q % 3 ≠ 0) (hcase : q % 3 = 1 ∨ Odd b) :
    (q ^ (b - 1) * (q - 1)) % 3 ≠ 2 := by
  rcases hcase with h1 | hodd
  · have hq1 : (q - 1) % 3 = 0 := by omega
    rw [Nat.mul_mod, hq1]
    simp
  · by_cases h1 : q % 3 = 1
    · have hq1 : (q - 1) % 3 = 0 := by omega
      rw [Nat.mul_mod, hq1]
      simp
    · have h2 : q % 3 = 2 := by omega
      obtain ⟨j, rfl⟩ := hodd
      have hb1 : 2 * j + 1 - 1 = 2 * j := by omega
      rw [hb1, pow_mul]
      have hsq : (q ^ 2) % 3 = 1 := by
        rw [Nat.pow_mod, h2]
      have hpow : (q ^ 2) ^ j % 3 = 1 := by
        rw [Nat.pow_mod, hsq, one_pow]
        norm_num
      have hq1 : (q - 1) % 3 = 1 := by omega
      rw [Nat.mul_mod, hpow, hq1]
      norm_num

theorem main : H1 → H2 → H3 → OMA.R_oeis_a067843_R1.H2 := by
  intro hH1 hH2 hH3 q b hq hq4 hb h
  have hq2 : 2 ≤ q := hq.two_le
  have hphi : Nat.totient (q ^ b) = q ^ (b - 1) * (q - 1) :=
    Nat.totient_prime_pow hq (by omega)
  by_cases hq3 : q = 3
  · subst hq3
    obtain ⟨m, rfl⟩ : ∃ m, b = m + 1 := ⟨b - 1, by omega⟩
    have hm : 1 ≤ m := by omega
    have hx3 : 3 ∣ 3 ^ m := dvd_pow_self 3 (by omega)
    have hx1 : 1 ≤ 3 ^ m := Nat.one_le_pow _ _ (by norm_num)
    have hN : 2 * 3 ^ (m + 1) - 3 = 3 * (2 * 3 ^ m - 1) := by
      rw [pow_succ]
      omega
    have hcop : Nat.Coprime 3 (2 * 3 ^ m - 1) := by
      rw [Nat.Prime.coprime_iff_not_dvd Nat.prime_three]
      omega
    rw [hphi, hN, Nat.totient_mul hcop, Nat.totient_prime Nat.prime_three] at h
    have hm1 : m + 1 - 1 = m := by omega
    rw [hm1] at h
    exact hH1 m hm (by omega)
  have hq7 : 7 ≤ q := by omega
  have hq0 : q % 3 ≠ 0 := by
    intro h0
    have h3q : 3 ∣ q := Nat.dvd_of_mod_eq_zero h0
    exact hq3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp h3q).symm
  have hqb : q ≤ q ^ b := Nat.le_self_pow (by omega) q
  have h3N : ¬ 3 ∣ 2 * q ^ b - 3 := by
    intro hd
    have h2q : 3 ∣ 2 * q ^ b := by
      have he : 2 * q ^ b = (2 * q ^ b - 3) + 3 := by omega
      rw [he]
      exact Nat.dvd_add hd (dvd_refl 3)
    have h3qb : 3 ∣ q ^ b := Nat.Coprime.dvd_of_dvd_mul_left (by norm_num) h2q
    have h3q : 3 ∣ q := Nat.prime_three.dvd_of_dvd_pow h3qb
    exact hq0 (Nat.mod_eq_zero_of_dvd h3q)
  by_cases hcase : q % 3 = 1 ∨ Odd b
  · refine hH2 q b hq hq4 hq7 hb ?_ h
    intro p hp
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hpN : p ∣ 2 * q ^ b - 3 := Nat.dvd_of_mem_primeFactors hp
    have hp0 : p % 3 ≠ 0 := by
      intro h0
      have h3p : 3 ∣ p := Nat.dvd_of_mod_eq_zero h0
      have hp3 : p = 3 := ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hpp).mp h3p).symm
      exact h3N (hp3 ▸ hpN)
    have hp1 : p % 3 ≠ 1 := by
      intro h1
      have hpos : 1 ≤ p := hpp.one_lt.le
      have h31 : 3 ∣ p - 1 := Nat.dvd_of_mod_eq_zero (by omega)
      have ht : Nat.totient p ∣ Nat.totient (2 * q ^ b - 3) := Nat.totient_dvd_of_dvd hpN
      rw [Nat.totient_prime hpp] at ht
      have h3t : 3 ∣ Nat.totient (2 * q ^ b - 3) := h31.trans ht
      have hne := mod_three_ne_two hq0 hcase
      rw [← hphi, ← h] at hne
      omega
    omega
  · push Not at hcase
    have hq32 : q % 3 = 2 := by omega
    have heven : Even b := Nat.not_odd_iff_even.mp hcase.2
    exact hH3 q b hq hq4 hq32 hq7 heven hb h

end OMA.R_oeis_a067843_R1_H2_R1
