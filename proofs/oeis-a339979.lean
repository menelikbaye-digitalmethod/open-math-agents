import OMAStatements.S_oeis_a339979

open OMA.S_oeis_a339979

private theorem corefulDivisors_3375 :
    corefulDivisors 3375 = {15, 45, 75, 135, 225, 375, 675, 1125, 3375} := by
  have hrad : (∏ p ∈ (3375 : ℕ).primeFactors, p) = 15 := by
    have hfactor : (3375 : ℕ) = 3 ^ 3 * 5 ^ 3 := by decide
    rw [hfactor, Nat.primeFactors_mul (by decide) (by decide),
      Nat.primeFactors_prime_pow (by decide) Nat.prime_three,
      Nat.primeFactors_prime_pow (by decide) Nat.prime_five]
    decide
  have hcore (d : ℕ) (hd : d ∣ 3375) : d.primeFactors = (3375 : ℕ).primeFactors ↔ 15 ∣ d := by
    rw [← hrad, Nat.prod_primeFactors_dvd_iff (ne_zero_of_dvd_ne_zero (by decide) hd)]
    refine ⟨fun h ↦ ?_, Finset.Subset.antisymm (Nat.primeFactors_mono hd (by decide))⟩
    simp [h]
  suffices himage : corefulDivisors 3375 = (225 : ℕ).divisors.image (15 * ·) by
    have hdivisors : (225 : ℕ).divisors = {1, 3, 5, 9, 15, 25, 45, 75, 225} := by decide
    rw [himage, hdivisors]
    decide
  ext d
  simp only [corefulDivisors, Finset.mem_filter, Nat.mem_divisors, Finset.mem_image]
  constructor
  · rintro ⟨⟨hd, _⟩, hs⟩
    obtain ⟨e, rfl⟩ := (hcore d hd).mp hs
    exact ⟨e, ⟨Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 15) hd, by decide⟩, rfl⟩
  · rintro ⟨e, ⟨he, _⟩, rfl⟩
    have hd : 15 * e ∣ 3375 := Nat.mul_dvd_mul_left 15 he
    exact ⟨⟨hd, by decide⟩, (hcore _ hd).mpr (dvd_mul_right 15 e)⟩

private theorem properCorefulDivisors_3375 :
    properCorefulDivisors 3375 = {15, 45, 75, 135, 225, 375, 675, 1125} := by
  unfold properCorefulDivisors
  rw [← Finset.erase_insert Nat.self_notMem_properDivisors,
    Nat.insert_self_properDivisors (by decide : (3375 : ℕ) ≠ 0), Finset.filter_erase]
  change (corefulDivisors 3375).erase 3375 = _
  rw [corefulDivisors_3375]
  decide

private theorem halfZumkeller_3375 : IsCorefulHalfZumkeller 3375 := by
  unfold IsCorefulHalfZumkeller
  rw [properCorefulDivisors_3375]
  refine ⟨{75, 135, 1125}, {15, 45, 225, 375, 675}, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

private theorem notZumkeller_3375 : ¬ IsCorefulZumkeller 3375 := by
  have htotal : (∑ d ∈ corefulDivisors 3375, d) = 6045 := by
    rw [corefulDivisors_3375]
    decide
  rintro ⟨a, b, _, _, hdisj, hcover, hequal⟩
  have hsum : (∑ d ∈ a, d) + (∑ d ∈ b, d) = 6045 := by
    rw [← Finset.sum_union hdisj, hcover, htotal]
  omega

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a339979.main) := by
  intro h
  exact notZumkeller_3375 ((h.2 3375 (by decide)).mpr halfZumkeller_3375)
