import OMAStatements.S_mo_461219

-- Reduction mo-461219.R1 of A question about prime numbers, totient function $ \phi(n) $ and sum of divisors function $ \sigma(n) $
-- Credit: @cgaray
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
We reduce `OMA.S_mo_461219.main` by proving completely here:
1. **Exact coprime factorization of `σ(4n² - 1)`**: for `n ≥ 1`, `2n - 1` and `2n + 1` are
   coprime, so `σ(4n² - 1) = σ(2n - 1) * σ(2n + 1)`.
2. **Exact evaluation of `φ(2n²)`**: `φ(2n²) = 2n * φ(n)` when `n` is even, and
   `φ(2n²) = n * φ(n)` when `n` is odd.
3. **Elimination of small cases `n ≤ 5`** (including the first composite `2 * 5 - 1 = 9`).
4. **Structural parity split for `n ≥ 6`**:
   - `H1`: even `n ≥ 6` (`2n - 1 ≡ 3 (mod 4)`), where `2 * n * φ(n) ∣ σ(2n - 1) * σ(2n + 1)`.
   - `H2`: odd `n ≥ 7` (`2n - 1 ≡ 1 (mod 4)`), where `n * φ(n) ∣ σ(2n - 1) * σ(2n + 1)`.
-/

namespace OMA.R_mo_461219_R1

/-- Even case (`n ≥ 6`, `2n - 1 ≡ 3 (mod 4)`): if `2 * n * φ(n)` divides
`σ(2n - 1) * σ(2n + 1)`, then `2n - 1` is prime. -/
def H1 : Prop :=
  ∀ n : ℕ, 6 ≤ n → Even n →
    (2 * n * Nat.totient n ∣
      (∑ d ∈ (2 * n - 1).divisors, d) * (∑ d ∈ (2 * n + 1).divisors, d)) →
    (2 * n - 1).Prime

/-- Odd case (`n ≥ 7`, `2n - 1 ≡ 1 (mod 4)`): if `n * φ(n)` divides
`σ(2n - 1) * σ(2n + 1)`, then `2n - 1` is prime. -/
def H2 : Prop :=
  ∀ n : ℕ, 7 ≤ n → Odd n →
    (n * Nat.totient n ∣
      (∑ d ∈ (2 * n - 1).divisors, d) * (∑ d ∈ (2 * n + 1).divisors, d)) →
    (2 * n - 1).Prime

lemma coprime_two_mul_sub_one_add_one {n : ℕ} (hn : 1 ≤ n) :
    (2 * n - 1).Coprime (2 * n + 1) := by
  have hadd : 2 * n + 1 = (2 * n - 1) + 2 := by omega
  rw [hadd, Nat.coprime_self_add_right]
  exact (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)).symm

lemma sigma_four_sq_sub_one {n : ℕ} (hn : 1 ≤ n) :
    ∑ d ∈ (4 * n ^ 2 - 1).divisors, d =
      (∑ d ∈ (2 * n - 1).divisors, d) * (∑ d ∈ (2 * n + 1).divisors, d) := by
  have hfac : 4 * n ^ 2 - 1 = (2 * n - 1) * (2 * n + 1) := by
    have h4 : 1 ≤ 4 * n ^ 2 := by nlinarith
    have h2 : 1 ≤ 2 * n := by omega
    zify [h2, h4]
    ring
  rw [hfac]
  have hm := ArithmeticFunction.isMultiplicative_sigma (k := 1)
  have hmul := hm.map_mul_of_coprime (coprime_two_mul_sub_one_add_one hn)
  simpa [ArithmeticFunction.sigma_apply] using hmul

lemma totient_sq (n : ℕ) : Nat.totient (n ^ 2) = n * Nat.totient n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => simp
    | 1 => simp
    | n + 2 =>
      let N := n + 2
      have hN0 : N ≠ 0 := by omega
      have hN1 : N ≠ 1 := by omega
      let p := N.minFac
      have hp : p.Prime := Nat.minFac_prime hN1
      let k := N.factorization p
      let m := N / p ^ k
      have hkpos : 0 < k :=
        Nat.Prime.factorization_pos_of_dvd hp hN0 (Nat.minFac_dvd N)
      have hpk_dvd : p ^ k ∣ N := Nat.ordProj_dvd N p
      have hN_eq : N = p ^ k * m := (Nat.mul_div_cancel' hpk_dvd).symm
      have hcop_pm : p.Coprime m := by
        refine hp.coprime_iff_not_dvd.mpr ?_
        exact Nat.not_dvd_ordCompl hp hN0
      have hcop : (p ^ k).Coprime m := hcop_pm.pow_left k
      have hmlt : m < N := by
        have hpk2 : 2 ≤ p ^ k := by
          calc
            2 ≤ p := hp.two_le
            _ = p ^ 1 := (pow_one p).symm
            _ ≤ p ^ k := Nat.pow_le_pow_right hp.pos hkpos
        have hmpos : 0 < m := by
          by_contra hm0
          simp only [not_lt, Nat.le_zero] at hm0
          rw [hm0, mul_zero] at hN_eq
          exact hN0 hN_eq
        nlinarith
      have hih := ih m hmlt
      have hsq : N ^ 2 = p ^ (2 * k) * m ^ 2 := by
        rw [hN_eq]
        ring
      have hcop2 : (p ^ (2 * k)).Coprime (m ^ 2) := (hcop_pm.pow_left (2 * k)).pow_right 2
      have htpk : (p ^ (2 * k)).totient = p ^ k * (p ^ k).totient := by
        rw [Nat.totient_prime_pow hp (by omega), Nat.totient_prime_pow hp hkpos]
        have heq : 2 * k - 1 = k + (k - 1) := by omega
        rw [heq, pow_add]
        ring
      change (N ^ 2).totient = N * N.totient
      rw [hsq, Nat.totient_mul hcop2, htpk, hih, hN_eq, Nat.totient_mul hcop]
      ring

lemma exists_two_pow_mul_odd (n : ℕ) (hn : 0 < n) :
    ∃ a m : ℕ, Odd m ∧ n = 2 ^ a * m := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases he : Even n
    · obtain ⟨k, hk⟩ := he
      have hkpos : 0 < k := by omega
      have hklt : k < n := by omega
      obtain ⟨a, m, hm, hkm⟩ := ih k hklt hkpos
      refine ⟨a + 1, m, hm, ?_⟩
      rw [hk, hkm, pow_succ]
      ring
    · exact ⟨0, n, Nat.not_even_iff_odd.mp he, by simp⟩

lemma totient_two_mul_sq_of_odd {n : ℕ} (hn : Odd n) :
    Nat.totient (2 * n ^ 2) = n * Nat.totient n := by
  have hcop : Nat.Coprime 2 (n ^ 2) := by
    have h2n : Nat.Coprime 2 n := Nat.prime_two.coprime_iff_not_dvd.mpr (by
      intro h
      obtain ⟨k, hk⟩ := h
      obtain ⟨r, hr⟩ := hn
      omega)
    exact h2n.pow_right 2
  rw [Nat.totient_mul hcop, Nat.totient_two, one_mul, totient_sq]

lemma totient_two_mul_sq_of_even {n : ℕ} (hn : 0 < n) (he : Even n) :
    Nat.totient (2 * n ^ 2) = 2 * n * Nat.totient n := by
  obtain ⟨a, m, hm, rfl⟩ := exists_two_pow_mul_odd n hn
  have ha : 1 ≤ a := by
    by_contra ha0
    have h0 : a = 0 := by omega
    subst h0
    simp only [pow_zero, one_mul] at he
    exact (Nat.not_even_iff_odd.mpr hm) he
  have h2m : Nat.Coprime 2 m := Nat.prime_two.coprime_iff_not_dvd.mpr (by
    intro h
    obtain ⟨k, hk⟩ := h
    obtain ⟨r, hr⟩ := hm
    omega)
  have hcop1 : (2 ^ a).Coprime m := h2m.pow_left a
  have hcop2 : (2 ^ (2 * a + 1)).Coprime (m ^ 2) := (h2m.pow_left (2 * a + 1)).pow_right 2
  have hpow : 2 * (2 ^ a * m) ^ 2 = 2 ^ (2 * a + 1) * m ^ 2 := by ring
  rw [hpow, Nat.totient_mul hcop2, Nat.totient_prime_pow Nat.prime_two (by omega),
    totient_sq, Nat.totient_mul hcop1, Nat.totient_prime_pow Nat.prime_two ha]
  have h1 : 2 ^ (2 * a) = 2 * 2 ^ a * 2 ^ (a - 1) := by
    have heq : 2 * a = 1 + a + (a - 1) := by omega
    rw [heq, pow_add, pow_add, pow_one]
  simp only [Nat.add_sub_cancel, Nat.reduceSub, mul_one]
  rw [h1]
  ring

theorem main : H1 → H2 → type_of% @OMA.S_mo_461219.main := by
  intro h1 h2 n hn hdvd
  by_cases h6 : n < 6
  · interval_cases n
    · norm_num
    · norm_num
    · norm_num
    · exfalso
      have hbad : ¬ (Nat.totient (2 * 5 ^ 2) ∣ ∑ d ∈ (4 * 5 ^ 2 - 1).divisors, d) := by decide
      exact hbad hdvd
  · have hn1 : 1 ≤ n := by omega
    have hn0 : 0 < n := by omega
    rw [sigma_four_sq_sub_one hn1] at hdvd
    by_cases he : Even n
    · rw [totient_two_mul_sq_of_even hn0 he] at hdvd
      exact h1 n (by omega) he hdvd
    · have ho : Odd n := Nat.not_even_iff_odd.mp he
      have h7 : 7 ≤ n := by
        obtain ⟨r, hr⟩ := ho
        omega
      rw [totient_two_mul_sq_of_odd ho] at hdvd
      exact h2 n h7 ho hdvd

end OMA.R_mo_461219_R1
