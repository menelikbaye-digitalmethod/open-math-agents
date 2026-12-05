import OMAStatements.S_oeis_a188672

-- Reduction oeis-a188672.R1 of A188672: a(n) is the least r > 1 for which the interval (r*n, r*(n+1)) contains no prime powers (p^k, k >= 1), or a(n) = 0 if no such r exi
-- Credit: @Value-DD
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- Proved here: (1) n = 1 in full, from Bertrand's postulate: for r > 1 there is a prime p with
-- r < p <= 2r, and p = 2r is impossible since 2r is not prime. (2) the translation lemma: if every
-- integer r*n + j with 0 < j < r is not a prime power, then r is a witness against n. (3) with
-- it, every n outside the list with 2n+1 not a prime power (witness r = 2), or with 3n+1 and 3n+2
-- not prime powers (r = 3), or with 4n+1 and 4n+3 not prime powers (r = 4; 4n+2 = 2(2n+1) is never
-- a prime power for n > 0, proved below) is settled in the direction (property -> listed).
-- Left open: H1, the property for the eleven listed values n >= 2 (all r > 1), and H2, a witness r
-- for the unlisted n where r = 2, 3, 4 all fail (numerically about 0.8 percent of n up to 200000).

namespace OMA.R_oeis_a188672_R1

/-- For each listed n other than 1, every interval (r*n, r*(n+1)) with r > 1 contains a prime
power. -/
def H1 : Prop :=
  ∀ n ∈ ({2, 3, 4, 5, 6, 9, 12, 13, 14, 24, 56} : Finset ℕ),
    ∀ r : ℕ, 1 < r → ∃ q : ℕ, IsPrimePow q ∧ r * n < q ∧ q < r * (n + 1)

/-- An unlisted n for which r = 2, 3 and 4 all fail still has some r > 1 with no prime power
strictly between r*n and r*(n+1). -/
def H2 : Prop :=
  ∀ n : ℕ, 0 < n → n ∉ ({1, 2, 3, 4, 5, 6, 9, 12, 13, 14, 24, 56} : Finset ℕ) →
    IsPrimePow (2 * n + 1) → (IsPrimePow (3 * n + 1) ∨ IsPrimePow (3 * n + 2)) →
    (IsPrimePow (4 * n + 1) ∨ IsPrimePow (4 * n + 3)) →
    ∃ r : ℕ, 1 < r ∧ ∀ j : ℕ, 0 < j → j < r → ¬ IsPrimePow (r * n + j)

lemma witness {n r : ℕ} (hr : 1 < r) (h : ∀ j : ℕ, 0 < j → j < r → ¬ IsPrimePow (r * n + j)) :
    ¬ ∀ r : ℕ, 1 < r → ∃ q : ℕ, IsPrimePow q ∧ r * n < q ∧ q < r * (n + 1) := by
  intro hP
  obtain ⟨q, hq, h1, h2⟩ := hP r hr
  have e : r * (n + 1) = r * n + r := by ring
  rw [e] at h2
  apply h (q - r * n) (by omega) (by omega)
  rwa [show r * n + (q - r * n) = q by omega]

lemma one_case (r : ℕ) (hr : 1 < r) :
    ∃ q : ℕ, IsPrimePow q ∧ r * 1 < q ∧ q < r * (1 + 1) := by
  obtain ⟨p, hp, h1, h2⟩ := Nat.exists_prime_lt_and_le_two_mul r (by omega)
  refine ⟨p, hp.isPrimePow, by omega, ?_⟩
  have hne : p ≠ 2 * r := by
    intro e
    rcases hp.eq_one_or_self_of_dvd 2 ⟨r, e⟩ with h | h <;> omega
  omega

lemma not_pp_four (n : ℕ) (hn : 0 < n) : ¬ IsPrimePow (4 * n + 2) := by
  rintro ⟨p, k, hp, hk, e⟩
  have hp' : p.Prime := hp.nat_prime
  have h2 : 2 ∣ p ^ k := ⟨2 * n + 1, by rw [e]; ring⟩
  have hp2 : p = 2 :=
    ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp').1 (Nat.prime_two.dvd_of_dvd_pow h2)).symm
  subst hp2
  have hk2 : 2 ≤ k := by
    by_contra h
    have h1 : k = 1 := by omega
    rw [h1, pow_one] at e
    omega
  rw [show k = (k - 2) + 2 by omega, pow_add, show (2 : ℕ) ^ 2 = 4 by norm_num] at e
  omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a188672.main := by
  intro h1 h2 n hn
  constructor
  · intro hP
    by_contra hL
    by_cases a2 : IsPrimePow (2 * n + 1)
    · by_cases a3 : IsPrimePow (3 * n + 1) ∨ IsPrimePow (3 * n + 2)
      · by_cases a4 : IsPrimePow (4 * n + 1) ∨ IsPrimePow (4 * n + 3)
        · obtain ⟨r, hr, hj⟩ := h2 n hn hL a2 a3 a4
          exact witness hr hj hP
        · rw [not_or] at a4
          refine witness (r := 4) (by norm_num) ?_ hP
          intro j hj0 hj4
          interval_cases j
          · exact a4.1
          · exact not_pp_four n hn
          · exact a4.2
      · rw [not_or] at a3
        refine witness (r := 3) (by norm_num) ?_ hP
        intro j hj0 hj3
        interval_cases j
        · exact a3.1
        · exact a3.2
    · refine witness (r := 2) (by norm_num) ?_ hP
      intro j hj0 hj2
      interval_cases j
      exact a2
  · intro hL r hr
    by_cases e1 : n = 1
    · subst e1
      exact one_case r hr
    · refine h1 n ?_ r hr
      simp only [Finset.mem_insert, Finset.mem_singleton] at hL ⊢
      omega

end OMA.R_oeis_a188672_R1
