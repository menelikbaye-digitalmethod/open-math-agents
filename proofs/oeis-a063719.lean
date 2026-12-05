import OMAStatements.S_oeis_a063719

namespace OMA.A063719Proof

open OMA.S_oeis_a063719

theorem usigma_eq (x : ℕ) :
    usigma x = ∑ d ∈ x.divisors, if Nat.Coprime d (x / d) then d else 0 :=
  Finset.sum_filter _ _

theorem usigma_mul {m n : ℕ} (h : m.Coprime n) : usigma (m * n) = usigma m * usigma n := by
  rw [usigma_eq, usigma_eq, usigma_eq, Nat.divisors_mul, Finset.mul_def,
    Finset.sum_image (fun p hp q hq hpq => h.mul_injOn_divisors hp hq hpq), Finset.sum_product,
    Finset.sum_mul_sum]
  refine Finset.sum_congr rfl (fun a ha => Finset.sum_congr rfl (fun b hb => ?_))
  have ha' := Nat.dvd_of_mem_divisors ha
  have hb' := Nat.dvd_of_mem_divisors hb
  simp only
  rw [← Nat.div_mul_div_comm ha' hb']
  have c1 : Nat.Coprime a (n / b) :=
    (h.coprime_dvd_left ha').coprime_dvd_right (Nat.div_dvd_of_dvd hb')
  have c2 : Nat.Coprime b (m / a) :=
    (h.symm.coprime_dvd_left hb').coprime_dvd_right (Nat.div_dvd_of_dvd ha')
  have key : Nat.Coprime (a * b) (m / a * (n / b)) ↔
      Nat.Coprime a (m / a) ∧ Nat.Coprime b (n / b) := by
    simp only [Nat.coprime_mul_iff_left, Nat.coprime_mul_iff_right]
    tauto
  rw [if_congr key rfl rfl, ite_zero_mul_ite_zero]

theorem usigma_one : usigma 1 = 1 := by decide

theorem usigma_ge (y : ℕ) (hy : 2 ≤ y) : y + 1 ≤ usigma y := by
  unfold usigma
  have hsub : ({1, y} : Finset ℕ) ⊆ y.divisors.filter (fun d => Nat.Coprime d (y / d)) := by
    intro d hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl
    · simp [Nat.mem_divisors]; omega
    · simp [Nat.mem_divisors, Nat.div_self (by omega : 0 < d)]; omega
  calc y + 1 = ∑ d ∈ ({1, y} : Finset ℕ), d := by rw [Finset.sum_pair (by omega)]; ring
    _ ≤ _ := Finset.sum_le_sum_of_subset hsub

theorem usigma_prime_pow (q f : ℕ) (hq : q.Prime) (hf : 1 ≤ f) : usigma (q ^ f) = q ^ f + 1 := by
  have hlt : 1 < q ^ f := Nat.one_lt_pow (by omega) hq.one_lt
  have hset : (q ^ f).divisors.filter (fun d => Nat.Coprime d (q ^ f / d)) = {1, q ^ f} := by
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors_prime_pow hq, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨⟨i, hi, rfl⟩, hc⟩
      rw [Nat.pow_div hi hq.pos] at hc
      rcases Nat.eq_zero_or_pos i with h0 | hpos
      · left; simp [h0]
      · right
        by_contra hne
        have hi' : i < f := lt_of_le_of_ne hi (fun h => hne (by rw [h]))
        have h1 : Nat.Coprime q q :=
          (hc.coprime_dvd_left (dvd_pow_self q hpos.ne')).coprime_dvd_right
            (dvd_pow_self q (by omega))
        exact hq.one_lt.ne' ((Nat.coprime_self q).1 h1)
    · rintro (rfl | rfl)
      · exact ⟨⟨0, by omega, by simp⟩, by simp⟩
      · exact ⟨⟨f, le_rfl, rfl⟩, by simp [Nat.div_self (by omega : 0 < q ^ f)]⟩
  rw [usigma, hset, Finset.sum_pair (by omega)]
  ring

theorem usigma_prime_imp (x : ℕ) (h : (usigma x).Prime) : ∃ k : ℕ, x = 2 ^ (2 ^ k) := by
  have hx0 : x ≠ 0 := by
    rintro rfl
    exact Nat.not_prime_zero (by simpa [usigma] using h)
  have hx1 : x ≠ 1 := by
    rintro rfl
    rw [usigma_one] at h
    exact Nat.not_prime_one h
  have hq : x.minFac.Prime := Nat.minFac_prime hx1
  have hf : 1 ≤ x.factorization x.minFac := hq.factorization_pos_of_dvd hx0 (Nat.minFac_dvd x)
  have hxr : x.minFac ^ x.factorization x.minFac * (x / x.minFac ^ x.factorization x.minFac) = x :=
    Nat.ordProj_mul_ordCompl_eq_self x x.minFac
  have hcop : Nat.Coprime (x.minFac ^ x.factorization x.minFac)
      (x / x.minFac ^ x.factorization x.minFac) :=
    Nat.Coprime.pow_left _ (Nat.coprime_ordCompl hq hx0)
  generalize x.minFac = q at hq hf hxr hcop
  generalize x.factorization q = f at hf hxr hcop
  generalize x / q ^ f = r at hxr hcop
  subst hxr
  rw [usigma_mul hcop, usigma_prime_pow q f hq hf] at h
  have hlt : 1 < q ^ f := Nat.one_lt_pow (by omega) hq.one_lt
  have hr1 : r = 1 := by
    by_contra hne
    have hr0 : r ≠ 0 := by
      rintro rfl
      simp at hx0
    have h2 : 2 ≤ r := by omega
    have := usigma_ge r h2
    exact Nat.not_prime_mul (by omega) (by omega) h
  subst hr1
  rw [usigma_one, mul_one] at h
  have hq2 : q = 2 := by
    by_contra hne
    have hodd : Odd q := hq.odd_of_ne_two hne
    have hev : Even (q ^ f + 1) := (hodd.pow).add_one
    have := (Nat.Prime.even_iff h).1 hev
    omega
  subst hq2
  obtain ⟨m, hm⟩ := Nat.pow_of_pow_add_prime (by norm_num) (by omega) h
  exact ⟨m, by rw [mul_one, hm]⟩

theorem tot2 (a q : ℕ) (ha : 1 ≤ a) (hq : q.Prime) (hq2 : q ≠ 2) :
    Nat.totient (2 ^ a * q) = 2 ^ (a - 1) * (q - 1) := by
  rw [Nat.totient_mul (Nat.Coprime.pow_left _ ((Nat.coprime_primes Nat.prime_two hq).2 hq2.symm)),
    Nat.totient_prime_pow Nat.prime_two ha, Nat.totient_prime hq]
  simp

theorem form (n K : ℕ) (hK : 1 ≤ K) (h : n - Nat.totient n = 2 ^ K) :
    n = 2 ^ (K + 1) ∨ ∃ a j : ℕ, 1 ≤ a ∧ 2 ≤ j ∧ a + j = K + 1 ∧ (2 ^ j - 1).Prime ∧
      n = 2 ^ a * (2 ^ j - 1) := by
  have hpow : 2 ≤ 2 ^ K := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ K := Nat.pow_le_pow_right (by norm_num) hK
  have hn0 : n ≠ 0 := by
    rintro rfl
    simp at h
    omega
  have hn1 : n ≠ 1 := by
    rintro rfl
    simp at h
    omega
  have hnm : 2 ^ n.factorization 2 * (n / 2 ^ n.factorization 2) = n :=
    Nat.ordProj_mul_ordCompl_eq_self n 2
  have hcop : Nat.Coprime 2 (n / 2 ^ n.factorization 2) := Nat.coprime_ordCompl Nat.prime_two hn0
  generalize n.factorization 2 = a at hnm hcop
  generalize n / 2 ^ a = m at hnm hcop
  have hm0 : m ≠ 0 := by
    rintro rfl
    simp at hnm
    exact hn0 hnm.symm
  have hmodd : m % 2 = 1 := by
    have := (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).1 hcop
    omega
  rcases Nat.eq_zero_or_pos a with ha0 | ha
  · exfalso
    rw [ha0, pow_zero, one_mul] at hnm
    subst hnm
    have hn3 : 2 < m := by omega
    obtain ⟨t, ht⟩ := Nat.totient_even hn3
    have hle := Nat.totient_le m
    have hu : 2 ^ K = 2 * 2 ^ (K - 1) := by rw [← pow_succ']; congr 1; omega
    omega
  · have htot : Nat.totient n = 2 ^ (a - 1) * Nat.totient m := by
      rw [← hnm, Nat.totient_mul (Nat.Coprime.pow_left a hcop),
        Nat.totient_prime_pow Nat.prime_two ha]
      simp
    have hφm : Nat.totient m ≤ m := Nat.totient_le m
    have h2a : 2 ^ a = 2 * 2 ^ (a - 1) := by rw [← pow_succ']; congr 1; omega
    have e1 : n = 2 * (2 ^ (a - 1) * m) := by rw [← hnm, h2a]; ring
    have e2 : 2 ^ (a - 1) * (2 * m - Nat.totient m) + 2 ^ (a - 1) * Nat.totient m =
        2 * (2 ^ (a - 1) * m) := by
      rw [← mul_add, Nat.sub_add_cancel (by omega)]; ring
    have hD : 2 ^ (a - 1) * (2 * m - Nat.totient m) = 2 ^ K := by
      rw [htot] at h
      omega
    have hle : a - 1 ≤ K := (Nat.pow_dvd_pow_iff_le_right (by norm_num)).1 ⟨_, hD.symm⟩
    have hD2 : 2 * m - Nat.totient m = 2 ^ (K + 1 - a) := by
      have : 2 ^ K = 2 ^ (a - 1) * 2 ^ (K + 1 - a) := by rw [← pow_add]; congr 1; omega
      rw [this] at hD
      exact Nat.eq_of_mul_eq_mul_left (by positivity) hD
    rcases (show m = 1 ∨ 1 < m by omega) with hm1 | hm1
    · left
      subst hm1
      simp at hD2
      have hz : K + 1 - a = 0 := by
        by_contra hne
        have := Nat.one_lt_two_pow hne
        omega
      rw [← hnm, mul_one, show a = K + 1 by omega]
    · right
      have hq : m.minFac.Prime := Nat.minFac_prime (by omega)
      have hqm : m.minFac ∣ m := Nat.minFac_dvd m
      have he : 1 ≤ m.factorization m.minFac := hq.factorization_pos_of_dvd hm0 hqm
      have hmr : m.minFac ^ m.factorization m.minFac * (m / m.minFac ^ m.factorization m.minFac) = m :=
        Nat.ordProj_mul_ordCompl_eq_self m m.minFac
      have hcop2 : Nat.Coprime (m.minFac ^ m.factorization m.minFac)
          (m / m.minFac ^ m.factorization m.minFac) :=
        Nat.Coprime.pow_left _ (Nat.coprime_ordCompl hq hm0)
      have hrm : m / m.minFac ^ m.factorization m.minFac ∣ m := Nat.ordCompl_dvd m m.minFac
      generalize m.minFac = q at hq hqm he hmr hcop2 hrm
      generalize m.factorization q = e at he hmr hcop2 hrm
      generalize m / q ^ e = r at hmr hcop2 hrm
      have hq2 : q ≠ 2 := by
        intro h2
        rw [h2] at hqm
        omega
      have hq3 : 3 ≤ q := by have := hq.two_le; omega
      have hφ : Nat.totient m = q ^ (e - 1) * (q - 1) * Nat.totient r := by
        rw [← hmr, Nat.totient_mul hcop2, Nat.totient_prime_pow hq he]
      have hr0 : r ≠ 0 := by
        rintro rfl
        simp at hmr
        exact hm0 hmr.symm
      have hφlt : Nat.totient m < m := Nat.totient_lt m hm1
      have hj2 : 2 ≤ K + 1 - a := by
        by_contra hne
        have : 2 ^ (K + 1 - a) ≤ 2 ^ 1 := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      rcases (show r = 1 ∨ 1 < r by omega) with hr1 | hr1
      · subst hr1
        rw [mul_one] at hmr
        rw [Nat.totient_one, mul_one] at hφ
        have hqe : q ^ e = q * q ^ (e - 1) := by rw [← pow_succ']; congr 1; omega
        have hval : 2 * m - Nat.totient m = q ^ (e - 1) * (q + 1) := by
          have hh : q ^ (e - 1) * (q - 1) + q ^ (e - 1) * (q + 1) = 2 * (q * q ^ (e - 1)) := by
            rw [← mul_add, show q - 1 + (q + 1) = 2 * q by omega]; ring
          rw [hφ, ← hmr, hqe]
          omega
        rw [hval] at hD2
        have hdvd : q ^ (e - 1) ∣ 2 ^ (K + 1 - a) := ⟨_, hD2.symm⟩
        have hc : Nat.Coprime (q ^ (e - 1)) (2 ^ (K + 1 - a)) :=
          Nat.Coprime.pow _ _ ((Nat.coprime_primes hq Nat.prime_two).2 hq2)
        have h1 : q ^ (e - 1) = 1 := Nat.Coprime.eq_one_of_dvd hc hdvd
        have he1 : e = 1 := by
          by_contra hne
          have := Nat.one_lt_pow (show e - 1 ≠ 0 by omega) (show 1 < q by omega)
          omega
        rw [h1, one_mul] at hD2
        refine ⟨a, K + 1 - a, ha, hj2, by omega, ?_, ?_⟩
        · rw [← hD2]; simpa using hq
        · rw [← hnm, ← hmr, he1, pow_one, ← hD2]; simp
      · exfalso
        have hr2 : ¬ 2 ∣ r := fun h2 => by have := dvd_trans h2 hrm; omega
        have hr3 : 2 < r := by omega
        obtain ⟨t1, ht1⟩ := Nat.totient_even hr3
        obtain ⟨s', hs'⟩ : ∃ s', q - 1 = 2 * s' := by
          have := hq.odd_of_ne_two hq2
          obtain ⟨u, hu⟩ := this
          exact ⟨u, by omega⟩
        have h4 : 4 ∣ Nat.totient m := by
          rw [hφ, ht1, hs']
          exact ⟨q ^ (e - 1) * s' * t1, by ring⟩
        have h4D : 4 ∣ 2 ^ (K + 1 - a) := by
          have : 2 ^ (K + 1 - a) = 4 * 2 ^ (K + 1 - a - 2) := by
            rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add]; congr 1; omega
          exact ⟨_, this⟩
        rw [← hD2] at h4D
        omega

theorem mem_of (a q K : ℕ) (ha : 1 ≤ a := by norm_num) (hq : q.Prime := by norm_num)
    (hq2 : q ≠ 2 := by norm_num) (hK : 1 ≤ K := by norm_num)
    (h : 2 ^ (a - 1) * (q + 1) = 2 ^ K := by norm_num) (hp : (2 ^ K + 1).Prime := by norm_num) :
    IsTerm (2 ^ a * q) := by
  refine ⟨Nat.succ_le_of_lt (Nat.mul_pos (by positivity) hq.pos), ?_⟩
  have h2a : 2 ^ a = 2 * 2 ^ (a - 1) := by rw [← pow_succ']; congr 1; omega
  have hq1 := hq.two_le
  have e : 2 ^ a * q - Nat.totient (2 ^ a * q) = 2 ^ K := by
    rw [tot2 a q ha hq hq2, ← h, h2a]
    have hh : 2 ^ (a - 1) * (q - 1) + 2 ^ (a - 1) * (q + 1) = 2 * 2 ^ (a - 1) * q := by
      rw [← mul_add, show q - 1 + (q + 1) = 2 * q by omega]; ring
    omega
  rw [e, usigma_prime_pow 2 K Nat.prime_two hK]
  exact hp

theorem mem_of2 (K : ℕ) (hK : 1 ≤ K := by norm_num) (hp : (2 ^ K + 1).Prime := by norm_num) :
    IsTerm (2 ^ (K + 1)) := by
  refine ⟨Nat.one_le_iff_ne_zero.2 (by positivity), ?_⟩
  have e : 2 ^ (K + 1) - Nat.totient (2 ^ (K + 1)) = 2 ^ K := by
    rw [Nat.totient_prime_pow Nat.prime_two (by omega), pow_succ]
    simp
    omega
  rw [e, usigma_prime_pow 2 K Nat.prime_two hK]
  exact hp

end OMA.A063719Proof

open OMA.S_oeis_a063719 OMA.A063719Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a063719.main := by
  intro hF
  ext n
  simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro hT
    obtain ⟨_, hp⟩ := hT
    obtain ⟨k, hk⟩ := usigma_prime_imp _ hp
    rw [hk, usigma_prime_pow 2 _ Nat.prime_two Nat.one_le_two_pow] at hp
    have hk4 : k ≤ 4 := hF k hp
    rcases form n (2 ^ k) Nat.one_le_two_pow hk with h | ⟨a, j, ha, hj, haj, hpj, rfl⟩
    · interval_cases k <;> norm_num at h <;> simp [h]
    · obtain rfl : a = 2 ^ k + 1 - j := by omega
      have hjk : j ≤ 2 ^ k := by omega
      interval_cases k
      all_goals
        norm_num at hjk
        interval_cases j <;> (try norm_num at hpj) <;> norm_num
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl)
    · exact mem_of2 1
    · exact mem_of 1 3 2
    · exact mem_of2 2
    · exact mem_of 3 3 4
    · exact mem_of 2 7 4
    · exact mem_of2 4
    · exact mem_of 7 3 8
    · exact mem_of 6 7 8
    · exact mem_of 4 31 8
    · exact mem_of 2 127 8
    · exact mem_of2 8
    · exact mem_of 15 3 16
    · exact mem_of 14 7 16
    · exact mem_of 12 31 16
    · exact mem_of 10 127 16
    · exact mem_of 4 8191 16
    · exact mem_of2 16

-- The statement statements/oeis-a063719.lean is now merged upstream; this proof was re-checked against it (tools/check.sh: accepted).
