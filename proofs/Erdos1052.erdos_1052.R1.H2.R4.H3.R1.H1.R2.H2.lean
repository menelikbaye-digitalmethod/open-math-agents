import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R4_H3_R1_H1_R2

/-!
# Odd primes dividing a local unitary divisor sum divide the unitary perfect number

If `n` is unitary perfect and `q ∣ n` is prime, then `2 * n` factors as `(q ^ v_q(n) + 1)` times
the unitary divisor sum of the coprime part `n / q ^ v_q(n)`. Hence any odd prime `p ∣ q ^ v_q(n) + 1`
must divide `n`.
-/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R4_H3_R1_H1_R2.H2 := by
  classical
  intro n q p hn hqmem hp hp2 hpdvd
  rcases hn with ⟨hsum, hn_pos⟩
  have hn_ne : n ≠ 0 := hn_pos.ne'
  have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hqmem
  have hq_dvd : q ∣ n := Nat.dvd_of_mem_primeFactors hqmem
  let a : ℕ := q ^ (n.factorization q)
  let m : ℕ := n / a
  have ha_dvd : a ∣ n := Nat.ordProj_dvd n q
  have ham : a * m = n := Nat.mul_div_cancel' ha_dvd
  have hq_fact_pos : 0 < n.factorization q :=
    Nat.Prime.factorization_pos_of_dvd hq_prime hn_ne hq_dvd
  have ha_gt1 : 1 < a := one_lt_pow₀ hq_prime.one_lt hq_fact_pos.ne'
  have ha_pos : 0 < a := lt_trans Nat.zero_lt_one ha_gt1
  have hm_pos : 0 < m :=
    Nat.pos_of_ne_zero fun hm0 => by
      rw [hm0, mul_zero] at ham
      exact hn_ne ham.symm
  have hq_cop_m : q.Coprime m := Nat.coprime_ordCompl hq_prime hn_ne
  have ha_cop_m : a.Coprime m := hq_cop_m.pow_left (n.factorization q)
  let U : Finset ℕ := insert n (Erdos1052.properUnitaryDivisors n)
  let Um : Finset ℕ := (Finset.Icc 1 m).filter (fun d => d ∣ m ∧ d.Coprime (m / d))
  have hn_not_prop : n ∉ Erdos1052.properUnitaryDivisors n := by
    simp [Erdos1052.properUnitaryDivisors]
  have hU_sum : ∑ d ∈ U, d = 2 * n := by
    rw [Finset.sum_insert hn_not_prop, hsum, two_mul]
  have hmemU : ∀ d : ℕ, d ∈ U ↔ 0 < d ∧ d ∣ n ∧ d.Coprime (n / d) := by
    intro d
    simp only [U, Finset.mem_insert, Erdos1052.properUnitaryDivisors, Finset.mem_filter,
      Finset.mem_Ico]
    constructor
    · rintro (rfl | ⟨⟨hd1, _⟩, hdn, hcop⟩)
      · refine ⟨hn_pos, dvd_rfl, ?_⟩
        rw [Nat.div_self hn_pos]
        exact Nat.coprime_one_right _
      · exact ⟨hd1, hdn, hcop⟩
    · rintro ⟨hd0, hdn, hcop⟩
      have hdle : d ≤ n := Nat.le_of_dvd hn_pos hdn
      rcases eq_or_lt_of_le hdle with rfl | hdlt
      · exact Or.inl rfl
      · exact Or.inr ⟨⟨hd0, hdlt⟩, hdn, hcop⟩
  have hmemUm : ∀ d : ℕ, d ∈ Um ↔ 0 < d ∧ d ∣ m ∧ d.Coprime (m / d) := by
    intro d
    simp only [Um, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨hd1, _⟩, hdm, hcop⟩
      exact ⟨hd1, hdm, hcop⟩
    · rintro ⟨hd0, hdm, hcop⟩
      exact ⟨⟨hd0, Nat.le_of_dvd hm_pos hdm⟩, hdm, hcop⟩
  have hdisj : Disjoint Um (Um.image (a * ·)) := by
    rw [Finset.disjoint_left]
    intro d hdUm hdIm
    obtain ⟨_, hdm, _⟩ := (hmemUm d).mp hdUm
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hdIm
    have ha_dvd_m : a ∣ m := dvd_trans (dvd_mul_right a v) hdm
    have ha_dvd_gcd : a ∣ Nat.gcd a m := Nat.dvd_gcd dvd_rfl ha_dvd_m
    rw [ha_cop_m] at ha_dvd_gcd
    have := Nat.le_of_dvd Nat.zero_lt_one ha_dvd_gcd
    omega
  have hU_eq : U = Um ∪ Um.image (a * ·) := by
    ext d
    rw [Finset.mem_union, Finset.mem_image, hmemU]
    constructor
    · rintro ⟨hd0, hdn, hcop⟩
      by_cases hqd : q ∣ d
      · have hqn : ¬ q ∣ n / d := by
          intro hqnd
          have hq_gcd : q ∣ Nat.gcd d (n / d) := Nat.dvd_gcd hqd hqnd
          rw [hcop] at hq_gcd
          exact hq_prime.not_dvd_one hq_gcd
        have hq_cop_nd : q.Coprime (n / d) := hq_prime.coprime_iff_not_dvd.mpr hqn
        have ha_cop_nd : a.Coprime (n / d) := hq_cop_nd.pow_left (n.factorization q)
        have ha_dvd_prod : a ∣ d * (n / d) := by
          rw [Nat.mul_div_cancel' hdn]
          exact ha_dvd
        have had : a ∣ d := ha_cop_nd.dvd_of_dvd_mul_right ha_dvd_prod
        obtain ⟨v, rfl⟩ := had
        right
        refine ⟨v, (hmemUm v).mpr ?_, rfl⟩
        have hv0 : 0 < v := by
          by_contra hv0
          have hv_eq : v = 0 := by omega
          rw [hv_eq, mul_zero] at hd0
          omega
        have hvm : v ∣ m := by
          have : a * v ∣ a * m := ham.symm ▸ hdn
          exact (Nat.mul_dvd_mul_iff_left ha_pos).mp this
        have hnd_eq : (a * m) / (a * v) = m / v := Nat.mul_div_mul_left m v ha_pos
        rw [← ham, hnd_eq] at hcop
        have hvcop : v.Coprime (m / v) := hcop.coprime_dvd_left (dvd_mul_left v a)
        exact ⟨hv0, hvm, hvcop⟩
      · left
        have hqd_cop : q.Coprime d := hq_prime.coprime_iff_not_dvd.mpr hqd
        have had_cop : a.Coprime d := hqd_cop.pow_left (n.factorization q)
        have hdm : d ∣ m := had_cop.symm.dvd_of_dvd_mul_left (ham.symm ▸ hdn)
        have hnd_eq : n / d = a * (m / d) := by
          rw [← ham, Nat.mul_div_assoc a hdm]
        rw [hnd_eq] at hcop
        have hdcop : d.Coprime (m / d) := hcop.coprime_dvd_right (dvd_mul_left (m / d) a)
        exact (hmemUm d).mpr ⟨hd0, hdm, hdcop⟩
    · rintro (hdUm | ⟨v, hvUm, rfl⟩)
      · obtain ⟨hd0, hdm, hdcop⟩ := (hmemUm d).mp hdUm
        have hdn : d ∣ n := ham ▸ dvd_mul_of_dvd_right hdm a
        have hnd_eq : n / d = a * (m / d) := by
          rw [← ham, Nat.mul_div_assoc a hdm]
        have hdcop_a : d.Coprime a := ha_cop_m.symm.coprime_dvd_left hdm
        refine ⟨hd0, hdn, ?_⟩
        rw [hnd_eq]
        exact hdcop_a.mul_right hdcop
      · obtain ⟨hv0, hvm, hvcop⟩ := (hmemUm v).mp hvUm
        have hav_pos : 0 < a * v := Nat.mul_pos ha_pos hv0
        have hav_n : a * v ∣ n := ham ▸ Nat.mul_dvd_mul_left a hvm
        have hnd_eq : n / (a * v) = m / v := by
          rw [← ham, Nat.mul_div_mul_left m v ha_pos]
        have ha_cop_mv : a.Coprime (m / v) := ha_cop_m.coprime_dvd_right (Nat.div_dvd_of_dvd hvm)
        refine ⟨hav_pos, hav_n, ?_⟩
        rw [hnd_eq]
        exact ha_cop_mv.mul_left hvcop
  have hsum_eq : 2 * n = (a + 1) * ∑ d ∈ Um, d := by
    rw [← hU_sum, hU_eq, Finset.sum_union hdisj,
      Finset.sum_image (fun x _ y _ hxy => mul_left_cancel₀ ha_pos.ne' hxy),
      ← Finset.mul_sum]
    ring
  have ha1_dvd : a + 1 ∣ 2 * n := ⟨∑ d ∈ Um, d, hsum_eq⟩
  have hp_dvd_2n : p ∣ 2 * n := dvd_trans hpdvd ha1_dvd
  have hp_cop_2 : p.Coprime 2 := (hp.coprime_iff_not_dvd.mpr fun h => by
    have hle := Nat.le_of_dvd (by decide) h
    have hp2_ge := hp.two_le
    omega)
  have hp_dvd_n : p ∣ n := hp_cop_2.dvd_of_dvd_mul_left hp_dvd_2n
  exact Nat.mem_primeFactors.mpr ⟨hp, hp_dvd_n, hn_ne⟩
