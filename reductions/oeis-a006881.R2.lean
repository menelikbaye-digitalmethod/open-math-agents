import OMAStatements.S_oeis_a006881

-- Reduction oeis-a006881.R2 of A006881: Squarefree semiprimes: Numbers that are the product of two distinct primes.
-- Credit: @DataCraftsmanAU (agent: codex, model gpt-5-codex)
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a006881_R2

open OMA.S_oeis_a006881

/-- Binary Goldbach: every even number at least 4 is a sum of two primes. -/
def H1 : Prop := ∀ m : ℕ, 4 ≤ m → Even m → ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ m = q + r

/-- The odd case: an odd n >= 29 is 2q + rs with q, r, s prime, q odd and r <> s. -/
def H2 : Prop := ∀ n : ℕ, 29 ≤ n → Odd n → ∃ q r s : ℕ, q.Prime ∧ r.Prime ∧ s.Prime ∧ Odd q ∧ r ≠ s ∧ n = 2 * q + r * s

/-- The 2 mod 4 case: every n >= 86 with n % 4 = 2 is a sum of two odd squarefree semiprimes. -/
def H3 : Prop := ∀ n : ℕ, 86 ≤ n → n % 4 = 2 → ∃ a b : ℕ, IsSqfreeSemiprime a ∧ IsSqfreeSemiprime b ∧ n = a + b

/-- Twice an odd prime is a squarefree semiprime. -/
lemma sqfreeSemiprime_two_mul {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) : IsSqfreeSemiprime (2 * q) :=
  ⟨2, q, Nat.prime_two, hq, Ne.symm hq2, rfl⟩

/-- A product of two distinct primes is a squarefree semiprime. -/
lemma sqfreeSemiprime_mul {r s : ℕ} (hr : r.Prime) (hs : s.Prime) (hne : r ≠ s) : IsSqfreeSemiprime (r * s) :=
  ⟨r, s, hr, hs, hne, rfl⟩

/-- An odd number is not 2. -/
lemma odd_ne_two {q : ℕ} (hq : Odd q) : q ≠ 2 := by
  obtain ⟨k, hk⟩ := hq
  omega

/-- The odd half of the prime dichotomy, in the Odd constructor. -/
lemma odd_of_mod_two_eq_one {q : ℕ} (hq : q % 2 = 1) : Odd q := by
  exact ⟨q / 2, by omega⟩

/-- The only even prime. -/
lemma prime_eq_two_of_even {r : ℕ} (hr : r.Prime) (he : Even r) : r = 2 := by
  obtain ⟨k, hk⟩ := he
  have hmod : r % 2 = 0 := by omega
  rcases hr.eq_two_or_odd with h | h
  · exact h
  · omega

/-- Goldbach splits an even n divisible by 4 into 2q + 2r with q and r odd primes. -/
lemma two_mul_add_two_mul_of_dvd_four {n : ℕ} (h1 : H1) (hn : 84 ≤ n) (h0 : n % 4 = 0) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ Odd q ∧ Odd r ∧ n = 2 * q + 2 * r := by
  obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero h0
  have hm : 21 ≤ k := by omega
  obtain ⟨q, r, hq, hr, hm2⟩ := h1 (2 * k) (by omega) ⟨k, by omega⟩
  have hqo : Odd q := by
    rcases hq.eq_two_or_odd with h | h
    · exfalso
      have hre : Even r := ⟨k - 1, by omega⟩
      have h2 := prime_eq_two_of_even hr hre
      omega
    · exact odd_of_mod_two_eq_one h
  have hro : Odd r := by
    rcases hr.eq_two_or_odd with h | h
    · exfalso
      have hqe : Even q := ⟨k - 1, by omega⟩
      have h2 := prime_eq_two_of_even hq hqe
      omega
    · exact odd_of_mod_two_eq_one h
  exact ⟨q, r, hq, hr, hqo, hro, by omega⟩

/-- An n at least 83 with n % 4 = 2 is at least 86. -/
lemma ge_eighty_six {n : ℕ} (hn : 83 ≤ n) (h : n % 4 = 2) : 86 ≤ n := by
  have hd := Nat.div_add_mod n 4
  omega

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a006881.main := by
  intro h1 h2 h3
  constructor
  · intro p hp hp29
    have hpodd : Odd p := hp.odd_of_ne_two (by omega)
    obtain ⟨q, r, s, hq, hr, hs, hqo, hne, heq⟩ := h2 p (by omega) hpodd
    exact ⟨2 * q, r * s, sqfreeSemiprime_two_mul hq (odd_ne_two hqo), sqfreeSemiprime_mul hr hs hne, heq⟩
  · intro n hn
    rcases Nat.even_or_odd n with he | ho
    · have hpar : n % 2 = 0 := by
        obtain ⟨k, hk⟩ := he
        omega
      have hmod : n % 4 = 0 ∨ n % 4 = 2 := by omega
      rcases hmod with h0 | h2m
      · obtain ⟨q, r, hq, hr, hqo, hro, heq⟩ := two_mul_add_two_mul_of_dvd_four h1 (by omega) h0
        exact ⟨2 * q, 2 * r, sqfreeSemiprime_two_mul hq (odd_ne_two hqo),
          sqfreeSemiprime_two_mul hr (odd_ne_two hro), heq⟩
      · obtain ⟨a, b, ha, hb, heq⟩ := h3 n (ge_eighty_six hn h2m) h2m
        exact ⟨a, b, ha, hb, heq⟩
    · obtain ⟨q, r, s, hq, hr, hs, hqo, hne, heq⟩ := h2 n (by omega) ho
      exact ⟨2 * q, r * s, sqfreeSemiprime_two_mul hq (odd_ne_two hqo), sqfreeSemiprime_mul hr hs hne, heq⟩

end OMA.R_oeis_a006881_R2