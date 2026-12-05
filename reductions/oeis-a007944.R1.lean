import OMAStatements.S_oeis_a007944

-- Reduction oeis-a007944.R1 of A007944: a(n) is the largest even number k such that 6, 8, ..., k are sums of 2 of first n odd primes.
-- Credit: @hafidh561
-- The split: H1 is the finite range of binary Goldbach below 10000 (kernel-checkable, cf.
-- GoldbachConjecture.goldbach.R1.H1), H2 is the open tail above 10000. The target then follows:
-- if m <= p + 3 is a sum q + r of primes, one summand exceeding p = nth Prime n would force the
-- other to be at most 1, so both summands are among the first n odd primes.

namespace OMA.R_oeis_a007944_R1

private lemma le_left_of_odd_add_le {a b c : ℕ} (hb3 : 3 ≤ b)
    (ha : Odd a) (hc : Odd c) (h : a + b ≤ c + 3) : a ≤ c := by
  by_contra hle
  obtain ⟨x, hx⟩ := ha
  obtain ⟨y, hy⟩ := hc
  omega

private lemma le_of_mem_firstNOddPrimes {n x : ℕ}
    (hx : x ∈ OMA.S_oeis_a007944.firstNOddPrimes n) :
    x ≤ Nat.nth Nat.Prime n := by
  rw [OMA.S_oeis_a007944.firstNOddPrimes, Finset.mem_image] at hx
  obtain ⟨i, hi, rfl⟩ := hx
  rw [Finset.mem_range] at hi
  exact (Nat.nth_le_nth (p := Nat.Prime) Nat.infinite_setOfPred_prime).mpr (by omega)

private lemma mem_firstNOddPrimes {n q : ℕ} (hq : Nat.Prime q) (hq3 : 3 ≤ q)
    (hqp : q ≤ Nat.nth Nat.Prime n) :
    q ∈ OMA.S_oeis_a007944.firstNOddPrimes n := by
  rw [OMA.S_oeis_a007944.firstNOddPrimes, Finset.mem_image]
  obtain ⟨j, hj⟩ : ∃ j, Nat.nth Nat.Prime j = q := by
    have hqrange : q ∈ Set.range (Nat.nth Nat.Prime) := by
      rw [Nat.range_nth_of_infinite Nat.infinite_setOfPred_prime]
      exact hq
    exact hqrange
  have hjle : j ≤ n := by
    rw [← Nat.nth_le_nth (p := Nat.Prime) Nat.infinite_setOfPred_prime]
    rw [hj]
    exact hqp
  have hj1 : 1 ≤ j := by
    rcases Nat.eq_zero_or_pos j with h0 | hpos
    · subst h0
      rw [Nat.nth_prime_zero_eq_two] at hj
      omega
    · exact hpos
  refine ⟨j - 1, ?_, ?_⟩
  · rw [Finset.mem_range]
    omega
  · have hjj : j - 1 + 1 = j := by omega
    rw [hjj]
    exact hj

private lemma isSum_of_primes {n m q r : ℕ} (hq : Nat.Prime q) (hr : Nat.Prime r)
    (hqr : q + r = m) (hm6 : 6 ≤ m) (hme : Even m) (hmp : m ≤ Nat.nth Nat.Prime n + 3) :
    OMA.S_oeis_a007944.IsSumOfTwoFirstOddPrimes n m := by
  have hp : Nat.Prime (Nat.nth Nat.Prime n) := Nat.prime_nth_prime n
  have hp3 : 3 ≤ Nat.nth Nat.Prime n := by
    have h := Nat.add_two_le_nth_prime n
    omega
  have hpodd : Odd (Nat.nth Nat.Prime n) := hp.odd_iff.mpr hp3
  have hq_ne2 : q ≠ 2 := by
    rintro rfl
    have hr_even : Even r := by
      obtain ⟨t, ht⟩ := hme
      exact ⟨t - 1, by omega⟩
    have hr2 : r = 2 := hr.even_iff.mp hr_even
    omega
  have hr_ne2 : r ≠ 2 := by
    rintro rfl
    have hq_even : Even q := by
      obtain ⟨t, ht⟩ := hme
      exact ⟨t - 1, by omega⟩
    have hq2 : q = 2 := hq.even_iff.mp hq_even
    omega
  have hq3 : 3 ≤ q := by
    have h := hq.two_le
    omega
  have hr3 : 3 ≤ r := by
    have h := hr.two_le
    omega
  have hqodd : Odd q := hq.odd_of_ne_two hq_ne2
  have hrodd : Odd r := hr.odd_of_ne_two hr_ne2
  have hqle : q ≤ Nat.nth Nat.Prime n :=
    le_left_of_odd_add_le hr3 hqodd hpodd (by omega)
  have hrle : r ≤ Nat.nth Nat.Prime n :=
    le_left_of_odd_add_le hq3 hrodd hpodd (by omega)
  exact ⟨q, mem_firstNOddPrimes hq hq3 hqle, r, mem_firstNOddPrimes hr hr3 hrle, hqr⟩

def H1 : Prop := ∀ m : ℕ, 6 ≤ m → Even m → m ≤ 10000 → ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = m

def H2 : Prop := ∀ m : ℕ, 10000 < m → Even m → ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = m

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a007944.main := by
  intro h1 h2 n hn
  set p : ℕ := Nat.nth Nat.Prime n with hpdef
  have hp : Nat.Prime p := hpdef.symm ▸ Nat.prime_nth_prime n
  have hp3 : 3 ≤ p := by
    have h := Nat.add_two_le_nth_prime n
    omega
  have hpodd : Odd p := hp.odd_iff.mpr hp3
  have hmem : p + 3 ∈ {k : ℕ | Even k ∧ ∀ m : ℕ, 6 ≤ m → m ≤ k → Even m → OMA.S_oeis_a007944.IsSumOfTwoFirstOddPrimes n m} := by
    refine ⟨hpodd.add_odd ⟨1, by norm_num⟩, ?_⟩
    intro m hm6 hmk hme
    by_cases hsmall : m ≤ 10000
    · obtain ⟨q, r, hq, hr, hqr⟩ := h1 m hm6 hme hsmall
      exact isSum_of_primes hq hr hqr hm6 hme (by omega)
    · have hbig : 10000 < m := Nat.lt_of_not_le hsmall
      obtain ⟨q, r, hq, hr, hqr⟩ := h2 m hbig hme
      exact isSum_of_primes hq hr hqr hm6 hme (by omega)
  have hbdd : BddAbove {k : ℕ | Even k ∧ ∀ m : ℕ, 6 ≤ m → m ≤ k → Even m → OMA.S_oeis_a007944.IsSumOfTwoFirstOddPrimes n m} := by
    refine ⟨2 * p, ?_⟩
    intro k hk
    obtain ⟨hke, hkall⟩ := hk
    by_cases hkle : k ≤ 2 * p
    · exact hkle
    · push_neg at hkle
      have hk6 : 6 ≤ k := by omega
      obtain ⟨q, hqmem, r, hrmem, hqr⟩ := hkall k hk6 le_rfl hke
      have hqle : q ≤ p := by
        have h := le_of_mem_firstNOddPrimes hqmem
        omega
      have hrle : r ≤ p := by
        have h := le_of_mem_firstNOddPrimes hrmem
        omega
      omega
  have hle : p + 3 ≤ sSup {k : ℕ | Even k ∧ ∀ m : ℕ, 6 ≤ m → m ≤ k → Even m → OMA.S_oeis_a007944.IsSumOfTwoFirstOddPrimes n m} :=
    le_csSup hbdd hmem
  have ha : OMA.S_oeis_a007944.a n = sSup {k : ℕ | Even k ∧ ∀ m : ℕ, 6 ≤ m → m ≤ k → Even m → OMA.S_oeis_a007944.IsSumOfTwoFirstOddPrimes n m} := rfl
  rw [ha]
  exact hle

end OMA.R_oeis_a007944_R1
