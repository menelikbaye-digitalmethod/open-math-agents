import OMAStatements.S_oeis_a342092

open OMA.S_oeis_a342092

private theorem sigma_prime {p : ℕ} (hp : p.Prime) :
    ArithmeticFunction.sigma 1 p = 1 + p := by
  rw [ArithmeticFunction.sigma_one_apply, hp.divisors]
  simp [Ne.symm hp.ne_one]

private theorem aliquotSum_mul_distinct_primes {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) : aliquotSum (p * q) = 1 + p + q := by
  have hcoprime : p.Coprime q := hp.coprime_iff_not_dvd.mpr fun hd =>
    hpq ((hq.dvd_iff_eq hp.ne_one).mp hd).symm
  have hsum := (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime hcoprime
  rw [sigma_prime hp, sigma_prime hq, ArithmeticFunction.sigma_one_apply,
    Nat.sum_divisors_eq_sum_properDivisors_add_self] at hsum
  have hexpand : (1 + p) * (1 + q) = (1 + p + q) + p * q := by ring
  rw [hexpand] at hsum
  exact Nat.add_right_cancel hsum

private theorem five_untouchable : Untouchable 5 := by
  refine ⟨by decide, ?_⟩
  intro n hn hsum
  have divisor_le_five (d : ℕ) (hd : d ∈ n.properDivisors) : d ≤ 5 := by
    calc
      d ≤ aliquotSum n := Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _) hd
      _ = 5 := hsum
  have hsmall : n ≤ 25 := by
    by_contra! hlarge
    have hsubset : n.properDivisors ⊆ ({1} : Finset ℕ) := by
      intro d hd
      by_contra hnot
      have hdpos := Nat.pos_of_mem_properDivisors hd
      have hdne : d ≠ 1 := by simpa using hnot
      obtain ⟨e, he, hprod⟩ := (Nat.mem_properDivisors_iff_exists hn.ne').mp hd
      have he_mem : e ∈ n.properDivisors :=
        (Nat.mem_properDivisors_iff_exists hn.ne').mpr
          ⟨d, by omega, by simpa [Nat.mul_comm] using hprod⟩
      have hle := Nat.mul_le_mul (divisor_le_five d hd) (divisor_le_five e he_mem)
      omega
    have hle : aliquotSum n ≤ 1 := by
      calc
        aliquotSum n ≤ ∑ d ∈ ({1} : Finset ℕ), d :=
          Finset.sum_le_sum_of_subset_of_nonneg hsubset (fun _ _ _ => Nat.zero_le _)
        _ = 1 := by simp
    omega
  interval_cases n <;> revert hsum <;> decide

theorem OMA.solution : type_of% @OMA.S_oeis_a342092.main := by
  constructor
  · intro hGoldbach m hmOdd hmLarge
    have hEven : Even (m - 1) := by
      obtain ⟨j, hj⟩ := hmOdd
      exact ⟨j, by omega⟩
    obtain ⟨p, q, hp, hq, hpq, hpqSum⟩ := hGoldbach (m - 1) hEven (by omega)
    have hmSum : m = 1 + p + q := by omega
    exact ⟨p, q, hp, hq, hpq, hmSum, (aliquotSum_mul_distinct_primes hp hq hpq).trans hmSum.symm⟩
  · intro hRepresent k
    constructor
    · rintro ⟨hkOdd, _, hkNoPreimage⟩
      by_cases hkLarge : 7 < k
      · obtain ⟨p, q, hp, hq, _, _, hsum⟩ := hRepresent k hkOdd hkLarge
        exact (hkNoPreimage (p * q) (Nat.mul_pos hp.pos hq.pos) hsum).elim
      · obtain ⟨j, hj⟩ := hkOdd
        have hkSmall : k = 1 ∨ k = 3 ∨ k = 5 ∨ k = 7 := by omega
        rcases hkSmall with rfl | rfl | rfl | rfl
        · exact (hkNoPreimage 2 (by decide) (by decide)).elim
        · exact (hkNoPreimage 4 (by decide) (by decide)).elim
        · rfl
        · exact (hkNoPreimage 8 (by decide) (by decide)).elim
    · rintro rfl
      exact ⟨⟨2, by decide⟩, five_untouchable⟩
