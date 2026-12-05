import OMAReductions.R_mo_461219_R1_H1_R1

/-!
Write `N = q^a * m` with `q^a` the exact power of a prime `q` for which `p ∣ σ(q^a)`
(multiplicativity of `σ`). From `(q - 1) σ(q^a) = q^(a+1) - 1` and `N ≡ ±1 (mod p)` one gets
`p ∣ m ∓ q`, while `σ(q^a) < 2 q^a` and `p ≥ 8k + 4` give `m ≤ 4k`. Hence `q ≥ p - 4k`, which
rules out `a ≥ 2` by size; for `a = 1` it forces `p ∣ m ± 1`, so `m = 1`, `N = q` is prime and
`N + 1 = 2kp`.
-/

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

theorem OMA.solution : OMA.R_mo_461219_R1_H1_R1.H1 := by
  intro p N k hp hpk hN hdvd hN0
  rw [← sigma_one_apply N, isMultiplicative_sigma.multiplicative_factorization (σ 1) hN0,
    Finsupp.prod] at hdvd
  obtain ⟨q, hq, hqd⟩ := (hp.prime.dvd_finsetProd_iff _).mp hdvd
  rw [Nat.support_factorization] at hq
  have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
  have ha1 : 1 ≤ N.factorization q := by
    have := (Nat.mem_primeFactors_iff_mem_primeFactorsList.mp hq)
    exact (Nat.Prime.factorization_pos_of_dvd hqp hN0 (Nat.dvd_of_mem_primeFactors hq))
  have hAm : q ^ N.factorization q * (N / q ^ N.factorization q) = N :=
    Nat.ordProj_mul_ordCompl_eq_self N q
  have hqm : ¬ q ∣ N / q ^ N.factorization q := Nat.not_dvd_ordCompl hqp hN0
  rw [sigma_one_apply_prime_pow hqp] at hqd
  generalize N.factorization q = a at ha1 hAm hqm hqd
  generalize hmdef : N / q ^ a = m at hAm hqm
  generalize hAdef : q ^ a = A at hAm hqd
  generalize hsdef : ∑ i ∈ Finset.range (a + 1), q ^ i = s at hqd
  obtain ⟨j, hj⟩ := hqd
  -- integer facts
  have hq2 : (2 : ℤ) ≤ q := by exact_mod_cast hqp.two_le
  have hp4 : (8 * k + 4 : ℤ) ≤ p := by exact_mod_cast hpk
  have hk0 : (0 : ℤ) ≤ k := by positivity
  have hgeom : (s : ℤ) * ((q : ℤ) - 1) = q * A - 1 := by
    have h := geom_sum_mul (q : ℤ) (a + 1)
    rw [← hsdef, ← hAdef]
    push_cast
    rw [h, pow_succ]; ring
  have hjz : (s : ℤ) = p * j := by exact_mod_cast hj
  have hs1 : (1 : ℤ) ≤ s := by
    have : 1 ≤ s := by
      rw [← hsdef, Finset.sum_range_succ']
      simp
    exact_mod_cast this
  have hA1 : (1 : ℤ) ≤ A := by
    have : 1 ≤ A := hAdef ▸ Nat.one_le_pow _ _ hqp.pos
    exact_mod_cast this
  have hm1 : (1 : ℤ) ≤ m := by
    have : m ≠ 0 := by rintro rfl; simp at hAm; exact hN0 hAm.symm
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr this
  obtain ⟨ε, hε, hE1, hcase⟩ : ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ (A : ℤ) * m = 2 * k * p + ε ∧
      (ε = -1 → N + 1 = 2 * k * p) := by
    rcases hN with h | h
    · refine ⟨-1, Or.inr rfl, ?_, fun _ => h⟩
      have : ((A * m : ℕ) : ℤ) + 1 = 2 * k * p := by rw [hAm]; exact_mod_cast h
      push_cast at this; linarith
    · refine ⟨1, Or.inl rfl, ?_, fun h => by norm_num at h⟩
      have : ((A * m : ℕ) : ℤ) = 2 * k * p + 1 := by rw [hAm]; exact_mod_cast h
      push_cast at this; linarith
  have hdiv : (m : ℤ) - ε * q = p * (2 * k * q - m * (q - 1) * j) := by
    linear_combination (q : ℤ) * hE1 + (m : ℤ) * hgeom - (m : ℤ) * ((q : ℤ) - 1) * hjz
  have hne : (m : ℤ) - ε * q ≠ 0 := by
    rcases hε with rfl | rfl
    · intro h
      apply hqm
      have : (m : ℤ) = q := by linarith
      have : m = q := by exact_mod_cast this
      rw [this]
    · intro h; linarith
  have hpq : (p : ℤ) ≤ m + q := by
    have hd : (p : ℤ) ∣ (m : ℤ) - ε * q := Dvd.intro _ hdiv.symm
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := Int.le_of_dvd (by linarith) (dvd_neg.mpr hd)
      rcases hε with rfl | rfl <;> linarith
    · have := Int.le_of_dvd hgt hd
      rcases hε with rfl | rfl <;> linarith
  have hsA : (s : ℤ) ≤ 2 * A - 1 := by
    by_contra hc
    push Not at hc
    nlinarith [mul_nonneg (sub_nonneg.mpr hA1) (sub_nonneg.mpr hq2)]
  have hj1 : (1 : ℤ) ≤ j := by
    by_contra hc
    push Not at hc
    have : (j : ℤ) ≤ 0 := by omega
    nlinarith
  have hps : (p : ℤ) ≤ s := by nlinarith
  have hεle : ε ≤ 1 := by rcases hε with rfl | rfl <;> norm_num
  have hεge : -1 ≤ ε := by rcases hε with rfl | rfl <;> norm_num
  have hm4k : (m : ℤ) ≤ 4 * k := by
    by_contra hc
    push Not at hc
    nlinarith [mul_le_mul_of_nonneg_right (show (p : ℤ) + 1 ≤ 2 * A by linarith)
      (show (0 : ℤ) ≤ m by linarith)]
  have hqbig : (p : ℤ) - 4 * k ≤ q := by linarith
  rcases Nat.lt_or_ge a 2 with ha | ha
  · -- a = 1
    have ha' : a = 1 := by omega
    subst ha'
    have hs : (s : ℤ) = q + 1 := by
      rw [← hsdef]; simp [Finset.sum_range_succ]; ring
    have hAq : A = q := by rw [← hAdef, pow_one]
    have hd2 : (p : ℤ) ∣ (m : ℤ) + ε :=
      ⟨2 * k * q - m * (q - 1) * j + ε * j, by
        linear_combination hdiv + ε * hjz - ε * hs⟩
    have h0 := Int.eq_zero_of_dvd_of_nonneg_of_lt (by linarith) (by linarith) hd2
    have hε' : ε = -1 := by rcases hε with rfl | rfl <;> [linarith; rfl]
    have hm : m = 1 := by
      have : (m : ℤ) = 1 := by linarith
      exact_mod_cast this
    rw [hm, hAq, mul_one] at hAm
    subst hAm
    exact ⟨hqp, hcase hε'⟩
  · -- a ≥ 2 is too large
    exfalso
    have hqA : (q : ℤ) ^ 2 ≤ A := by
      have : q ^ 2 ≤ A := hAdef ▸ Nat.pow_le_pow_right hqp.pos ha
      exact_mod_cast this
    have hAN : (A : ℤ) ≤ A * m := by nlinarith
    have h1 : ((p : ℤ) - 4 * k) * ((p : ℤ) - 4 * k) ≤ (q : ℤ) ^ 2 := by
      rw [sq]; exact mul_le_mul hqbig hqbig (by linarith) (by linarith)
    have ht : (0 : ℤ) ≤ p - 8 * k - 4 := by linarith
    have h2 : (2 * k * p + 1 : ℤ) < ((p : ℤ) - 4 * k) * ((p : ℤ) - 4 * k) := by
      have e : ((p : ℤ) - 4 * k) * ((p : ℤ) - 4 * k) - (2 * k * p + 1) =
          (p - 8 * k - 4) * (p - 8 * k - 4) + 6 * k * (p - 8 * k - 4) + 8 * (p - 8 * k - 4) +
            24 * k + 15 := by ring
      have := mul_nonneg ht ht
      have := mul_nonneg hk0 ht
      linarith
    linarith
