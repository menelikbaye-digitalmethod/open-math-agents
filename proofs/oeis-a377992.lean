import OMAStatements.S_oeis_a377992

/-!
# A377992: antiderivatives of A024451 are not divisible by `p^p`

Problem: oeis-a377992.
Credit: @simonrueba

Write `s_n = 1/2 + 1/3 + ... + 1/prime(n) = N / P` with `P` the product of the first `n` primes
and `N = D(P)`. The lemma `key` builds `N` and `P` by induction on `n` and records:
the fraction is in lowest terms, every one of the first `n` primes divides `P`,
every prime factor of `P` is below the next prime, and `N ≤ n * M^n` whenever `M` bounds the
first `n` primes.

* First claim. A prime `p` among the first `n` primes divides `P`, so it does not divide `N`.
  Any other prime `p` exceeds `prime(n) ≥ n + 1`, and then `0 < N ≤ n * p^n < p^(n+1) ≤ p^p`.
* Second claim. If `p^p ∣ x` and `x ≠ 0` then `p^p ∣ D x` (`D_dvd_self`).
* Third claim. If `p^3 ∣ x` then `p^2 ∣ D x` (`D_dvd`), against squarefreeness.
-/

namespace OMA.A377992

open OMA.S_oeis_a377992

theorem prime_succ (n : ℕ) : prime (n+1) = Nat.nth Nat.Prime n := rfl

/-- The numerator `N` and denominator `P` of `∑ 1/prime i`, with the facts used below. -/
theorem key (n : ℕ) : ∃ N P : ℕ, 0 < P ∧
    (∑ i ∈ Finset.Icc 1 n, (1 : ℚ) / (prime i : ℚ)) = (N : ℚ) / (P : ℚ) ∧
    Nat.Coprime N P ∧
    (∀ i ∈ Finset.Icc 1 n, prime i ∣ P) ∧
    (∀ r : ℕ, r.Prime → r ∣ P → r < Nat.nth Nat.Prime n) ∧
    (∀ M : ℕ, (∀ i ∈ Finset.Icc 1 n, prime i ≤ M) → P ≤ M ^ n ∧ N ≤ n * M ^ n) ∧
    (1 ≤ n → 0 < N) := by
  induction n with
  | zero =>
    refine ⟨0, 1, Nat.one_pos, by simp, by simp, by simp, ?_, ?_, by simp⟩
    · intro r hr h1
      exact absurd (Nat.dvd_one.mp h1 ▸ hr) Nat.not_prime_one
    · intro M _
      simp
  | succ n ih =>
    obtain ⟨N, P, hP, hsum, hcop, hdiv, hlt, hbd, _⟩ := ih
    have hq : (Nat.nth Nat.Prime n).Prime := Nat.prime_nth_prime n
    have hqP : ¬ Nat.nth Nat.Prime n ∣ P := fun h => lt_irrefl _ (hlt _ hq h)
    refine ⟨N * Nat.nth Nat.Prime n + P, P * Nat.nth Nat.Prime n, Nat.mul_pos hP hq.pos,
      ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1), hsum, prime_succ]
      have hP' : (P : ℚ) ≠ 0 := by exact_mod_cast hP.ne'
      have hq' : ((Nat.nth Nat.Prime n : ℕ) : ℚ) ≠ 0 := by exact_mod_cast hq.pos.ne'
      push_cast
      field_simp
    · apply Nat.coprime_of_dvd'
      intro r hr h1 h2
      rcases (Nat.Prime.dvd_mul hr).mp h2 with h | h
      · have h3 : r ∣ N * Nat.nth Nat.Prime n := (Nat.dvd_add_left h).mp h1
        rcases (Nat.Prime.dvd_mul hr).mp h3 with h4 | h4
        · have h5 := Nat.dvd_gcd h4 h
          rwa [hcop.gcd_eq_one] at h5
        · have h5 : r = Nat.nth Nat.Prime n := (Nat.prime_dvd_prime_iff_eq hr hq).mp h4
          exact absurd (h5 ▸ h) hqP
      · have h5 : r = Nat.nth Nat.Prime n := (Nat.prime_dvd_prime_iff_eq hr hq).mp h
        have h3 : r ∣ P := (Nat.dvd_add_right (h5 ▸ Dvd.intro_left N rfl)).mp h1
        exact absurd (h5 ▸ h3) hqP
    · intro i hi
      rw [Finset.mem_Icc] at hi
      rcases Nat.lt_or_ge i (n+1) with h | h
      · exact Dvd.dvd.mul_right (hdiv i (Finset.mem_Icc.mpr ⟨hi.1, by omega⟩)) _
      · have h5 : i = n + 1 := by omega
        rw [h5, prime_succ]
        exact Dvd.intro_left P rfl
    · intro r hr h
      have hmono : Nat.nth Nat.Prime n < Nat.nth Nat.Prime (n+1) :=
        Nat.nth_strictMono Nat.infinite_setOfPred_prime (Nat.lt_succ_self n)
      rcases (Nat.Prime.dvd_mul hr).mp h with h | h
      · exact lt_trans (hlt r hr h) hmono
      · rw [(Nat.prime_dvd_prime_iff_eq hr hq).mp h]
        exact hmono
    · intro M hM
      have hM' : ∀ i ∈ Finset.Icc 1 n, prime i ≤ M := by
        intro i hi
        have hi' := Finset.mem_Icc.mp hi
        exact hM i (Finset.mem_Icc.mpr ⟨hi'.1, by omega⟩)
      obtain ⟨b1, b2⟩ := hbd M hM'
      have hqM : Nat.nth Nat.Prime n ≤ M := by
        have h5 := hM (n+1) (Finset.mem_Icc.mpr ⟨by omega, le_refl _⟩)
        rwa [prime_succ] at h5
      have hM1 : 1 ≤ M := le_trans hq.one_lt.le hqM
      refine ⟨?_, ?_⟩
      · rw [pow_succ]
        exact Nat.mul_le_mul b1 hqM
      · have e1 : N * Nat.nth Nat.Prime n ≤ n * M ^ n * M := Nat.mul_le_mul b2 hqM
        have e2 : P ≤ M ^ n * M := le_trans b1 (Nat.le_mul_of_pos_right _ hM1)
        calc N * Nat.nth Nat.Prime n + P ≤ n * M ^ n * M + M ^ n * M := Nat.add_le_add e1 e2
          _ = (n + 1) * M ^ (n + 1) := by ring
    · intro _
      exact Nat.add_pos_right _ hP

/-- `key` together with the identification of `A024451 n`. -/
theorem key' (n : ℕ) : ∃ N P : ℕ, A024451 n = N ∧
    Nat.Coprime N P ∧
    (∀ i ∈ Finset.Icc 1 n, prime i ∣ P) ∧
    (∀ M : ℕ, (∀ i ∈ Finset.Icc 1 n, prime i ≤ M) → N ≤ n * M ^ n) ∧
    (1 ≤ n → 0 < N) := by
  obtain ⟨N, P, hP, hsum, hcop, hdiv, _, hbd, hpos⟩ := key n
  refine ⟨N, P, ?_, hcop, hdiv, fun M hM => (hbd M hM).2, hpos⟩
  have hnum : ((N : ℚ) / (P : ℚ)).num = (N : ℤ) := by
    have h := Rat.num_div_eq_of_coprime (a := (N : ℤ)) (b := (P : ℤ)) (by exact_mod_cast hP)
      (by simpa using hcop)
    push_cast at h
    exact h
  unfold A024451
  rw [hsum, hnum]
  exact Int.natAbs_natCast N

/-- First claim: `p^p` never divides `A024451 n`. -/
theorem claim1 (n : ℕ) (hn : 1 ≤ n) (p : ℕ) (hp : p.Prime) : ¬ p ^ p ∣ A024451 n := by
  obtain ⟨N, P, hA, hcop, hdiv, hbd, hpos⟩ := key' n
  rw [hA]
  intro hdvd
  by_cases hc : Nat.count Nat.Prime p < n
  · have h1 : prime (Nat.count Nat.Prime p + 1) = p := by
      rw [prime_succ]
      exact Nat.nth_count hp
    have h2 : p ∣ P := by
      have h := hdiv (Nat.count Nat.Prime p + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      rwa [h1] at h
    have h3 : p ∣ N := dvd_trans (dvd_pow_self p hp.pos.ne') hdvd
    have h4 := Nat.dvd_gcd h3 h2
    rw [hcop.gcd_eq_one] at h4
    exact hp.one_lt.ne' (Nat.dvd_one.mp h4)
  · have hM : ∀ i ∈ Finset.Icc 1 n, prime i ≤ p := by
      intro i hi
      have hi' := Finset.mem_Icc.mp hi
      have h : Nat.nth Nat.Prime (i - 1) < p := Nat.nth_lt_of_lt_count (by omega)
      exact h.le
    have b2 := hbd p hM
    have hnp : n + 1 < p := by
      have h1 := Nat.add_two_le_nth_prime (n - 1)
      have h2 : Nat.nth Nat.Prime (n - 1) < p := Nat.nth_lt_of_lt_count (by omega)
      omega
    have h5 : N < p ^ p := by
      calc N ≤ n * p ^ n := b2
        _ < p * p ^ n := mul_lt_mul_of_pos_right (by omega) (pow_pos hp.pos n)
        _ = p ^ (n + 1) := by ring
        _ ≤ p ^ p := Nat.pow_le_pow_right hp.pos (by omega)
    have h6 := Nat.le_of_dvd (hpos hn) hdvd
    omega

theorem D_zero : D 0 = 0 := by
  simp [D]

/-- For a prime `r ≠ q` dividing `x`, powers of `q` dividing `x` divide `x / r`. -/
theorem term_dvd (q m x r : ℕ) (hq : q.Prime) (hr : r.Prime) (hrx : r ∣ x) (hne : ¬ r = q)
    (h : q ^ m ∣ x) : q ^ m ∣ x / r := by
  have hc : Nat.Coprime (q ^ m) r :=
    Nat.Coprime.pow_left m ((Nat.coprime_primes hq hr).mpr (fun e => hne e.symm))
  have hx : r * (x / r) = x := Nat.mul_div_cancel' hrx
  rw [← hx] at h
  exact hc.dvd_of_dvd_mul_left h

theorem div_self_dvd (q k x : ℕ) (hq : q.Prime) (h : q ^ (k+1) ∣ x) : q ^ k ∣ x / q := by
  obtain ⟨c, hc⟩ := h
  have e : x = q ^ k * c * q := by rw [hc, pow_succ]; ring
  rw [e, Nat.mul_div_cancel _ hq.pos]
  exact Dvd.intro _ rfl

/-- If `q^(k+1) ∣ x` then `q^k ∣ D x`. -/
theorem D_dvd (q k x : ℕ) (hq : q.Prime) (h : q ^ (k+1) ∣ x) : q ^ k ∣ D x := by
  unfold D
  apply Finset.dvd_sum
  intro r hr
  have hr' := Nat.mem_primeFactors.mp hr
  by_cases hne : r = q
  · rw [hne]
    exact Dvd.dvd.mul_right (div_self_dvd q k x hq h) _
  · exact Dvd.dvd.mul_right
      (term_dvd q k x r hq hr'.1 hr'.2.1 hne (dvd_trans (pow_dvd_pow q (Nat.le_succ k)) h)) _

/-- If `q^q ∣ x` and `x ≠ 0` then `q^q ∣ D x`. -/
theorem D_dvd_self (q x : ℕ) (hq : q.Prime) (hx : x ≠ 0) (h : q ^ q ∣ x) : q ^ q ∣ D x := by
  unfold D
  apply Finset.dvd_sum
  intro r hr
  have hr' := Nat.mem_primeFactors.mp hr
  by_cases hne : r = q
  · rw [hne]
    have hv : q ≤ x.factorization q := (hq.pow_dvd_iff_le_factorization hx).mp h
    by_cases hv2 : q + 1 ≤ x.factorization q
    · have h2 : q ^ (q+1) ∣ x := (hq.pow_dvd_iff_le_factorization hx).mpr hv2
      exact Dvd.dvd.mul_right (div_self_dvd q q x hq h2) _
    · have hv3 : x.factorization q = q := by omega
      rw [hv3]
      have h0 : q ^ (q - 1 + 1) ∣ x := by rwa [Nat.sub_add_cancel hq.one_le]
      have h3 : q ^ (q - 1) ∣ x / q := div_self_dvd q (q - 1) x hq h0
      have h4 : q ^ (q - 1) * q ∣ x / q * q := Nat.mul_dvd_mul_right h3 q
      have e : q ^ (q - 1) * q = q ^ q := by
        rw [← pow_succ, Nat.sub_add_cancel hq.one_le]
      rwa [e] at h4
  · exact Dvd.dvd.mul_right (term_dvd q q x r hq hr'.1 hr'.2.1 hne h) _

theorem A_pos (n : ℕ) (hn : 1 ≤ n) : 0 < A024451 n := by
  obtain ⟨N, P, hA, _, _, _, hpos⟩ := key' n
  rw [hA]
  exact hpos hn

end OMA.A377992

open OMA.A377992 OMA.S_oeis_a377992 in
theorem OMA.solution : type_of% @OMA.S_oeis_a377992.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro n hn p hp
    exact claim1 n hn p hp
  · intro n hn x hx p hp hdvd
    have hN : 0 < A024451 n := A_pos n (by omega)
    have hx0 : x ≠ 0 := by
      rintro rfl
      rw [D_zero] at hx
      omega
    have h := D_dvd_self p x hp hx0 hdvd
    rw [hx] at h
    exact claim1 n (by omega) p hp h
  · intro hsq n hn x hx p hp hdvd
    have h2 : p ^ 2 ∣ D x := D_dvd p 2 x hp hdvd
    rw [hx] at h2
    have hu : IsUnit p := hsq n (by omega) p (by rw [← pow_two]; exact h2)
    exact hp.one_lt.ne' (Nat.isUnit_iff.mp hu)
