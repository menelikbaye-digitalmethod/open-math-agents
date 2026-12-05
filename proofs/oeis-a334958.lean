import OMAStatements.S_oeis_a334958

open OMA.S_oeis_a334958 Finset

private theorem scaled_sum (n : ℕ) : (b n : ℚ) = (n.factorial : ℚ) * alternatingHarmonic n := by
  unfold b alternatingHarmonic
  rw [Int.cast_sum, mul_sum]
  apply sum_congr rfl
  intro i hi
  have hle : i+1 ≤ n := by rw [mem_range] at hi; omega
  have hd : i+1 ∣ n.factorial := Nat.dvd_factorial (by omega) hle
  simp only [Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_natCast]
  rw [Nat.cast_div hd (by exact_mod_cast Nat.succ_ne_zero i)]
  ring

private theorem scaled_succ (n : ℕ) :
    b (n+1) = (n+1 : ℤ)*b n + (-1 : ℤ)^n * (n.factorial : ℤ) := by
  apply (Int.cast_injective (α := ℚ))
  push_cast
  rw [scaled_sum (n+1), scaled_sum n, alternatingHarmonic, Finset.sum_range_succ]
  change ((n+1).factorial : ℚ) * (alternatingHarmonic n + (-1)^n / (↑(n+1 : ℕ) : ℚ)) = _
  rw [Nat.factorial_succ]
  push_cast
  have hn : (n : ℚ)+1 ≠ 0 := by positivity
  field_simp <;> ring

private theorem gcd_scaled (n : ℕ) : a n = Int.gcd (b n) (n.factorial : ℤ) := by
  unfold a
  rw [scaled_succ, add_comm, Int.gcd_add_mul_right_right]
  change (b n).natAbs.gcd (((-1 : ℤ)^n * (n.factorial : ℤ)).natAbs) =
    (b n).natAbs.gcd ((n.factorial : ℤ).natAbs)
  simp [Int.natAbs_mul, Int.natAbs_pow]

private theorem sum_as_divInt (n : ℕ) :
    alternatingHarmonic n = Rat.divInt (b n) (n.factorial : ℤ) := by
  rw [Rat.divInt_eq_div, Int.cast_natCast, scaled_sum]
  exact (mul_div_cancel_left₀ _ (by positivity)).symm

private theorem denominator_dvd (n : ℕ) : (alternatingHarmonic n).den ∣ n.factorial := by
  rw [sum_as_divInt]
  have h := Rat.den_dvd (b n) (n.factorial : ℤ)
  exact_mod_cast h

private theorem gcd_denominator (n : ℕ) :
    (a n : ℚ) = (n.factorial : ℚ) / ((alternatingHarmonic n).den : ℚ) := by
  let q := alternatingHarmonic n
  obtain ⟨k,hk⟩ := denominator_dvd n
  change n.factorial = q.den * k at hk
  have hQ : q = (q.num : ℚ) / (q.den : ℚ) := by
    simpa only [Rat.divInt_eq_div, Int.cast_natCast] using q.num_divInt_den.symm
  have hB : b n = q.num * (k : ℤ) := by
    apply (Int.cast_injective (α := ℚ))
    rw [scaled_sum, hk]
    change ((q.den*k : ℕ) : ℚ) * q = _
    push_cast
    conv_lhs => enter [2]; rw [hQ]
    have hd : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_ne_zero
    field_simp <;> ring
  rw [gcd_scaled, hB, hk, Nat.cast_mul, Int.gcd_mul_right]
  change ((q.num.natAbs.gcd q.den * k : ℕ) : ℚ) =
    ((q.den*k : ℕ) : ℚ) / (q.den : ℚ)
  rw [q.reduced.gcd_eq_one, one_mul, Nat.cast_mul, mul_div_cancel_left₀ _ (by positivity)]

private theorem negative_valuation (p : ℕ) (hp : p.Prime) (q : ℚ) :
    min 0 (padicValRat p q) = -(q.den.factorization p : ℤ) := by
  rw [Nat.factorization_def _ hp]
  by_cases hd : p ∣ q.den
  · have hnum : ¬ p ∣ q.num.natAbs := by
      intro hh
      have hv := Nat.dvd_gcd hh hd
      rw [q.reduced.gcd_eq_one] at hv
      exact hp.not_dvd_one hv
    simp only [padicValRat, padicValInt, padicValNat.eq_zero_of_not_dvd hnum, Nat.cast_zero, zero_sub]
    exact min_eq_right (by omega)
  · simp only [padicValRat, padicValInt, padicValNat.eq_zero_of_not_dvd hd, Nat.cast_zero, sub_zero, neg_zero]
    exact min_eq_left (by positivity)

private theorem valuation_product (n : ℕ) :
    (∏ p ∈ primesUpTo n, (p : ℚ)^min 0 (padicValRat p (alternatingHarmonic n))) =
      ((alternatingHarmonic n).den : ℚ)⁻¹ := by
  let q := alternatingHarmonic n
  have hsubset : q.den.primeFactors ⊆ primesUpTo n := by
    intro p hp
    obtain ⟨hprime,hd,_⟩ := Nat.mem_primeFactors.mp hp
    have hle := hprime.dvd_factorial.mp (hd.trans (denominator_dvd n))
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),hprime⟩
  have he : ∏ p ∈ primesUpTo n, p ^ q.den.factorization p = q.den := by
    rw [← Finset.prod_subset hsubset]
    · simpa [Finsupp.prod] using Nat.prod_factorization_pow_eq_self q.den_ne_zero
    · intro p hp hnp
      have hz : q.den.factorization p = 0 := by
        apply Nat.factorization_eq_zero_of_not_dvd
        intro hd
        exact hnp (Nat.mem_primeFactors.mpr ⟨(mem_filter.mp hp).2,hd,q.den_ne_zero⟩)
      simp [hz]
  change (∏ p ∈ primesUpTo n, (p : ℚ)^min 0 (padicValRat p q)) = (q.den : ℚ)⁻¹
  calc
    _ = ∏ p ∈ primesUpTo n, ((p : ℚ)^q.den.factorization p)⁻¹ := by
      apply prod_congr rfl
      intro p hp
      rw [negative_valuation p (mem_filter.mp hp).2, zpow_neg, zpow_natCast]
    _ = (q.den : ℚ)⁻¹ := by
      rw [prod_inv_distrib]
      exact congrArg Inv.inv (by exact_mod_cast he)

theorem OMA.solution : type_of% @OMA.S_oeis_a334958.main := by
  intro n _
  rw [valuation_product, gcd_denominator, div_eq_mul_inv]