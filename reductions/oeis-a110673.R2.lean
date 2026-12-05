import OMAStatements.S_oeis_a110673

-- Reduction oeis-a110673.R2 of A110673: Numbers that are neither the sum nor the difference of two primes.
-- Credit: @hafidh561
-- Each H becomes its own step once this file is accepted. Proving both closes the problem.
--
-- The target says: every term of A110673 (a positive integer that is neither a sum nor a
-- difference of two primes) is odd, i.e. no even number is a term.
--
-- For an even n > 0 the statement "n is a sum of two primes" is Goldbach for n (n = 4 or 6 is
-- not special), so the whole remaining difficulty is Goldbach-type. We split the even n by the
-- residue class modulo 4 and cut the hypothesis further down to the numbers that are not a
-- difference of two primes: an even n that already is a difference p - q of two primes is not a
-- term, so for those n nothing has to be proved. H1 and H2 are therefore exactly the two
-- even residue classes of the target, and each is strictly weaker than the corresponding
-- instance of Goldbach's conjecture. This file proves the odd case and the case n = 2, and
-- reduces everything else to H1 and H2.

namespace OMA.R_oeis_a110673_R2

open OMA.S_oeis_a110673

/-- H1: every positive multiple `4 * m` of 4 that is not a difference of two primes is a sum of
two primes. (The target for `n = 4 * m`; implied by Goldbach.) -/
def H1 : Prop :=
  ∀ m : ℕ, 0 < m →
    (¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p = q + 4 * m) →
      ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4 * m

/-- H2: the same for `n = 4 * m + 2` with `m > 0` (so `n >= 6`). (The target for
`n = 4 * m + 2`; implied by Goldbach.) -/
def H2 : Prop :=
  ∀ m : ℕ, 0 < m →
    (¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p = q + (4 * m + 2)) →
      ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4 * m + 2

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a110673.main := by
  intro h1 h2 n hn
  obtain ⟨hpos, hsum, hdiff⟩ := hn
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n
  · obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' k
    · -- n = 2 * (2 * m) = 4 * m
      have hm0 : 0 < m := by omega
      have hnd : ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p = q + 4 * m := by
        rintro ⟨p, q, hp, hq, hpq⟩
        exact hdiff ⟨p, q, hp, hq, by omega⟩
      obtain ⟨p, q, hp, hq, hpq⟩ := h1 m hm0 hnd
      exact (hsum ⟨p, q, hp, hq, by omega⟩).elim
    · -- n = 2 * (2 * m + 1) = 4 * m + 2
      by_cases hm : m = 0
      · subst hm
        -- n = 2 is a difference of two primes: 5 = 3 + 2
        exact (hdiff ⟨5, 3, by norm_num, by norm_num, by norm_num⟩).elim
      · have hm0 : 0 < m := by omega
        have hnd : ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p = q + (4 * m + 2) := by
          rintro ⟨p, q, hp, hq, hpq⟩
          exact hdiff ⟨p, q, hp, hq, by omega⟩
        obtain ⟨p, q, hp, hq, hpq⟩ := h2 m hm0 hnd
        exact (hsum ⟨p, q, hp, hq, by omega⟩).elim
  · -- n = 2 * k + 1 is odd
    exact ⟨k, rfl⟩

end OMA.R_oeis_a110673_R2
