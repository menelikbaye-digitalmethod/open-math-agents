import OMAStatements.S_mo_407103

open ArithmeticFunction OMA.S_mo_407103

private lemma primeValue {p : ℕ} (hp : p.Prime) : carmichael p = p - 1 := by
  by_cases h : p = 2
  · subst p
    simpa using carmichael_two_pow_of_le_two (n := 1) (by decide)
  · simpa [Nat.totient_prime hp] using carmichael_pow_of_prime_ne_two 1 hp h

private lemma fiber_dvd {n m : ℕ} (hm : 0 < m) (h : carmichael n = m) :
    n ∣ 2 * m * (m + 1).factorial := by
  have hn : n ≠ 0 := by
    intro hn
    simp [hn] at h
    omega
  have hb : 0 < 2 * m * (m + 1).factorial := by positivity
  rw [← Nat.factorization_le_iff_dvd hn hb.ne']
  intro p
  by_cases hp : p.Prime
  · let k := n.factorization p
    by_cases hk : k = 0
    · change k ≤ _
      rw [hk]
      exact Nat.zero_le _
    have hk₁ : 1 ≤ k := by omega
    suffices hpow : p ^ k ∣ 2 * m * (m + 1).factorial by
      exact (hp.pow_dvd_iff_le_factorization hb.ne').1 hpow
    have hval : carmichael (p ^ k) ∣ m := h ▸ carmichael_dvd (Nat.ordProj_dvd n p)
    by_cases hp₂ : p = 2
    · subst p
      have hfac : 2 ∣ (m + 1).factorial :=
        Nat.dvd_factorial (by decide) (by omega)
      by_cases h₂ : k ≤ 2
      · exact (Nat.pow_dvd_pow 2 h₂).trans (by
          simpa [mul_assoc, mul_left_comm, mul_comm] using
            (mul_dvd_mul (dvd_refl (2 : ℕ)) (hfac.trans (dvd_mul_left _ m))))
      · rw [carmichael_two_pow_of_ne_two (by omega)] at hval
        have ha := mul_dvd_mul (mul_dvd_mul (dvd_refl (2 : ℕ)) hval) hfac
        have he : 2 ^ k = 2 * 2 ^ (k - 2) * 2 := by
          conv_lhs => rw [show k = (k - 2) + 1 + 1 by omega, pow_succ, pow_succ]
          ac_rfl
        exact he ▸ ha
    · rw [carmichael_pow_of_prime_ne_two k hp hp₂, Nat.totient_prime_pow hp (by omega)] at hval
      have hleft : p ^ (k - 1) ∣ m := (dvd_mul_right _ _).trans hval
      have hright : p - 1 ∣ m := (dvd_mul_left _ _).trans hval
      have hple : p ≤ m + 1 := by have := Nat.le_of_dvd hm hright; omega
      have hfac := Nat.dvd_factorial hp.pos hple
      have he : p ^ k = p ^ (k - 1) * p := by
        conv_lhs => rw [show k = k - 1 + 1 by omega, pow_succ]
      rw [he]
      exact mul_dvd_mul (hleft.trans (dvd_mul_left _ _)) hfac
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

theorem OMA.solution : type_of% @OMA.S_mo_407103.main := by
  intro m hm
  dsimp only
  let B := 2 * m * (m + 1).factorial
  let I := B.divisors.filter (fun n => carmichael n = m)
  let P := (Finset.range (m + 2)).filter
    (fun p => p.Prime ∧ (p - 1) ∣ m ∧ I.Nonempty)
  have hb : 0 < B := by dsimp [B]; positivity
  have hI : (↑I : Set ℕ) = inverseFiber m := by
    ext n
    simp only [I, Finset.mem_coe, Finset.mem_filter, Nat.mem_divisors, ne_eq,
      inverseFiber, Set.mem_ofPred_eq]
    exact ⟨fun h => h.2, fun h => ⟨⟨fiber_dvd hm h, hb.ne'⟩, h⟩⟩
  have hP : (↑P : Set ℕ) = occurringPrimes m := by
    ext p
    simp only [P, Finset.mem_coe, Finset.mem_filter, Finset.mem_range, occurringPrimes,
      Set.mem_ofPred_eq]
    constructor
    · rintro ⟨_, hp, hpm, n, hn⟩
      have h : carmichael n = m := show n ∈ inverseFiber m by rwa [← hI]
      refine ⟨hp, Nat.lcm n p, ?_, Nat.dvd_lcm_right _ _⟩
      change carmichael (Nat.lcm n p) = m
      rw [carmichael_lcm, h, primeValue hp, Nat.lcm_eq_left hpm]
    · rintro ⟨hp, n, hn, hpn⟩
      have hpm := carmichael_dvd hpn
      change carmichael n = m at hn
      rw [primeValue hp, hn] at hpm
      exact ⟨by have := Nat.le_of_dvd hm hpm; omega, hp, hpm,
        n, by rw [← Finset.mem_coe, hI]; exact hn⟩
  refine ⟨hI, hP, Finset.card_filter_le _ _, ?_, ?_⟩
  · have hsub : P ⊆ Finset.Icc 2 (m + 1) := by
      intro p hp
      obtain ⟨hr, hp', _, _⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_Icc.mpr ⟨hp'.two_le, by simpa using Nat.le_of_lt_succ (Finset.mem_range.mp hr)⟩
    exact (Finset.card_le_card hsub).trans (by simp)
  · apply Finset.prod_primes_dvd
    · intro p hp
      exact Nat.prime_iff.mp (Finset.mem_filter.mp hp).2.1
    · intro p hp
      have h := Finset.mem_filter.mp hp
      exact Nat.dvd_factorial h.2.1.pos (Nat.le_of_lt_succ (Finset.mem_range.mp h.1))
