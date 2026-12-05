import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R5_H1_R1_H1_R1

/-! Bound Mersenne prime factors contributed by a fixed odd core and the factor
`1 + 2 ^ a`. Only the prime 3 can come from the latter factor. -/

-- Credit: @gallak87

open scoped BigOperators

private theorem mersenne_divisor_of_seed {p a : ℕ} (hp : p.Prime) (ha : a ≠ 0)
    (hdiv : p ∣ 1 + 2 ^ a) (hpure : (1 + p).primeFactors.erase 2 = ∅) : p = 3 := by
  have hpk := Nat.eq_prime_pow_of_unique_prime_dvd (p := 2) (n := 1 + p) (by omega)
    (by
      intro q hq hdq
      by_contra hn
      have hm : q ∈ (1 + p).primeFactors.erase 2 := Finset.mem_erase.mpr
        ⟨hn, Nat.mem_primeFactors.mpr ⟨hq, hdq, by omega⟩⟩
      simp [hpure] at hm)
  let k := (1 + p).primeFactorsList.length
  change 1 + p = 2 ^ k at hpk
  rcases Nat.even_or_odd k with hk | hk
  · obtain ⟨t, ht⟩ := hk
    rw [ht, pow_add] at hpk
    let x := 2 ^ t
    change 1 + p = x * x at hpk
    have hp2 := hp.two_le
    have hx : 1 < x := by
      by_contra! hh
      have hs := Nat.mul_le_mul hh hh
      omega
    have heq : (x - 1) * (x + 1) = p := by
      rw [Nat.sub_mul]
      have he : x * (x + 1) = x * x + x := by ring
      rw [he, one_mul]
      omega
    rcases (Nat.dvd_prime hp).mp (show x - 1 ∣ p from ⟨x + 1, heq.symm⟩) with he | he
    · have hx2 : x = 2 := by omega
      rw [hx2] at hpk
      omega
    · have hb : p * 2 ≤ (x - 1) * (x + 1) := by
        rw [he]
        exact Nat.mul_le_mul_left _ (by omega)
      omega
  · have hkpow : (2 : ZMod p) ^ k = 1 := by
      simpa [Nat.cast_add, Nat.cast_pow] using
        (congrArg (fun n : ℕ => (n : ZMod p)) hpk).symm
    have haz : ((1 + 2 ^ a : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff ..).mpr hdiv
    have haz' : (2 : ZMod p) ^ a + 1 = 0 := by
      simpa [Nat.cast_add, Nat.cast_pow, add_comm] using haz
    have hapow : (2 : ZMod p) ^ a = -1 := by linear_combination haz'
    have hpow : ((2 : ZMod p) ^ a) ^ k = ((2 : ZMod p) ^ k) ^ a := by
      rw [← pow_mul, ← pow_mul, Nat.mul_comm a k]
    rw [hapow, hkpow, hk.neg_one_pow, one_pow] at hpow
    have hzero : (2 : ZMod p) = 0 := by linear_combination -hpow
    have htwo : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
      ((ZMod.natCast_eq_zero_iff 2 p).mp hzero)
    rw [htwo] at hdiv
    obtain ⟨x, hx⟩ := dvd_pow_self (2 : ℕ) ha
    obtain ⟨y, hy⟩ := hdiv
    omega

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R5_H1_R1_H1_R1.H1 := by
  classical
  intro c hc
  let C := ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)
  refine ⟨(insert 3 C.primeFactors).card, ?_⟩
  intro a ha
  let b := 2 ^ a * c
  let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
  change (u.primeFactors.filter (fun p : ℕ => (1 + p).primeFactors.erase 2 = ∅)).card ≤ _
  have hc0 : c ≠ 0 := by rintro rfl; norm_num at hc
  have ha0 : a ≠ 0 := by rintro rfl; norm_num at ha
  have hc2 : ¬ 2 ∣ c := by
    obtain ⟨x, hx⟩ := hc
    rintro ⟨y, hy⟩
    omega
  have hcF : 2 ∉ c.primeFactors := fun h => hc2 (Nat.dvd_of_mem_primeFactors h)
  have hpow0 : (2 : ℕ) ^ a ≠ 0 := by positivity
  have hb : b.primeFactors = insert 2 c.primeFactors := by
    dsimp [b]
    rw [Nat.primeFactors_mul hpow0 hc0, Nat.primeFactors_prime_pow ha0 Nat.prime_two]
    exact Finset.singleton_union _ _
  have hb2 : b.factorization 2 = a := by
    dsimp [b]
    rw [Nat.factorization_mul hpow0 hc0, Finsupp.add_apply,
      Nat.factorization_pow_self Nat.prime_two, Nat.factorization_eq_zero_of_not_dvd hc2, add_zero]
  have hbq (q : ℕ) (hq : q.Prime) (hne : q ≠ 2) : b.factorization q = c.factorization q := by
    have hn : ¬ q ∣ 2 ^ a := fun h => hne ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp
      (hq.dvd_of_dvd_pow h))
    dsimp [b]
    rw [Nat.factorization_mul hpow0 hc0, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hn, zero_add]
  have hu : u = (1 + 2 ^ a) * C := by
    dsimp only [u]
    rw [hb, Finset.prod_insert hcF, hb2]
    congr 1
    apply Finset.prod_congr rfl
    intro q hq
    rw [hbq q (Nat.prime_of_mem_primeFactors hq) (by rintro rfl; exact hcF hq)]
  have hC : C ≠ 0 := (Finset.prod_pos (fun q hq => by omega)).ne'
  apply Finset.card_le_card
  intro p hp
  obtain ⟨hpU, hpure⟩ := Finset.mem_filter.mp hp
  rw [hu, Nat.primeFactors_mul (by positivity) hC] at hpU
  rcases Finset.mem_union.mp hpU with h | h
  · have hp3 := mersenne_divisor_of_seed (Nat.prime_of_mem_primeFactors h) ha0
      (Nat.dvd_of_mem_primeFactors h) hpure
    simp [hp3]
  · exact Finset.mem_insert_of_mem h
