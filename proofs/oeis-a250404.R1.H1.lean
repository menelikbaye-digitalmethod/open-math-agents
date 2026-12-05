import OMAReductions.R_oeis_a250404_R1

-- Step oeis-a250404.R1.H1: hypothesis H1 of reduction oeis-a250404.R1

/-! 4294967295 = 3*5*17*257*65537 (Fermat primes); adding one prime q = 2^a+1 doubles the totient image {2^e : e < a} to {2^e : e < 2a}, ending at the proper divisors of 2^32. -/

theorem OMA.a250404_key (m q a n b : ℕ) (hq : q.Prime) (hqa : q = 2 ^ a + 1)
    (hcop : Nat.Coprime m q) (hm0 : m ≠ 0) (hn : n = m * q) (hb : b = 2 * a)
    (hm : m.divisors.image Nat.totient = (Finset.range a).image (2 ^ ·)) :
    n.divisors.image Nat.totient = (Finset.range b).image (2 ^ ·) := by
  subst hn hb
  have hq1 : Nat.totient q = 2 ^ a := by rw [Nat.totient_prime hq, hqa]; simp
  have hmq : m * q ≠ 0 := mul_ne_zero hm0 hq.ne_zero
  ext x
  simp only [Finset.mem_image, Nat.mem_divisors, Finset.mem_range]
  constructor
  · rintro ⟨d, ⟨hd, -⟩, rfl⟩
    obtain ⟨d1, d2, hd1, hd2, rfl⟩ := Nat.dvd_mul.mp hd
    have hmem : Nat.totient d1 ∈ (Finset.range a).image (2 ^ ·) := by
      rw [← hm]; exact Finset.mem_image_of_mem _ (Nat.mem_divisors.mpr ⟨hd1, hm0⟩)
    simp only [Finset.mem_image, Finset.mem_range] at hmem
    obtain ⟨e, he, he'⟩ := hmem
    rcases (Nat.dvd_prime hq).mp hd2 with rfl | rfl
    · exact ⟨e, by omega, by simpa using he'⟩
    · refine ⟨e + a, by omega, ?_⟩
      rw [Nat.totient_mul (Nat.Coprime.coprime_dvd_left hd1 hcop), hq1, pow_add, he']
  · rintro ⟨e, he, rfl⟩
    by_cases hea : e < a
    · have hmem : 2 ^ e ∈ m.divisors.image Nat.totient := by
        rw [hm]; exact Finset.mem_image_of_mem _ (Finset.mem_range.mpr hea)
      obtain ⟨d, hd, hde⟩ := Finset.mem_image.mp hmem
      rw [Nat.mem_divisors] at hd
      exact ⟨d, ⟨dvd_mul_of_dvd_left hd.1 q, hmq⟩, hde⟩
    · obtain ⟨f, rfl⟩ : ∃ f, e = f + a := ⟨e - a, by omega⟩
      have hmem : 2 ^ f ∈ m.divisors.image Nat.totient := by
        rw [hm]; exact Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega))
      obtain ⟨d, hd, hde⟩ := Finset.mem_image.mp hmem
      rw [Nat.mem_divisors] at hd
      refine ⟨d * q, ⟨Nat.mul_dvd_mul_right hd.1 q, hmq⟩, ?_⟩
      rw [Nat.totient_mul (Nat.Coprime.coprime_dvd_left hd.1 hcop), hq1, hde, pow_add]

theorem OMA.solution : OMA.R_oeis_a250404_R1.H1 := by
  show OMA.S_oeis_a250404.IsTerm 4294967295
  refine ⟨by norm_num, ?_⟩
  have h1 : (Nat.divisors 1).image Nat.totient = (Finset.range 1).image (2 ^ ·) := by simp
  have h3 := OMA.a250404_key 1 3 1 3 2 (by norm_num) (by norm_num) (by norm_num)
    one_ne_zero (by norm_num) (by norm_num) h1
  have h15 := OMA.a250404_key 3 5 2 15 4 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) h3
  have h255 := OMA.a250404_key 15 17 4 255 8 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) h15
  have h65535 := OMA.a250404_key 255 257 8 65535 16 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) h255
  have hfin := OMA.a250404_key 65535 65537 16 4294967295 32 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) h65535
  rw [hfin, show (4294967295 : ℕ) + 1 = 2 ^ 32 by norm_num,
    Nat.properDivisors_prime_pow Nat.prime_two, Finset.map_eq_image]
  rfl
