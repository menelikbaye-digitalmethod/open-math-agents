import OMAStatements.S_oeis_a037071

-- Reduction oeis-a037071.R2 of A037071: Smallest prime containing exactly n 9's.
-- Credit: @julianibarz
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a037071_R2

private theorem allNines (m : ℕ) :
    Nat.ofDigits 10 (List.replicate m 9) + 1 = 10 ^ m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [List.replicate_succ, Nat.ofDigits_cons, pow_succ', ← ih]
    ring

private theorem roundedPower (m : ℕ) : (10 ^ m / 9) * 9 + 1 = 10 ^ m := by
  have h : (10 : ℕ) ≡ 1 [MOD 9] := by norm_num [Nat.ModEq]
  have hmod : (10 : ℕ) ^ m % 9 = 1 := by
    simpa [Nat.ModEq] using h.pow m
  simpa [hmod, Nat.add_comm, Nat.mul_comm] using Nat.mod_add_div (10 ^ m) 9

/-- If a prime with n nines has more than n + 1 digits, a prime of at most n + 1
digits has that count too, for positive n. -/
def H1 : Prop :=
  ∀ n p : ℕ, 0 < n → Nat.Prime p → OMA.S_oeis_a037071.countDigit 9 p = n →
    10 ^ (n + 1) ≤ p →
    ∃ q : ℕ, q < 10 ^ (n + 1) ∧ Nat.Prime q ∧ OMA.S_oeis_a037071.countDigit 9 q = n

/-- A list with at most one different digit is constant or splits at its exceptional entry.
The list induction uses Mathlib's List.count_eq_length and List.eq_replicate_length. -/
def H2 : Prop :=
  ∀ (l : List ℕ) (d n : ℕ), l.count d = n → l.length ≤ n + 1 →
    l = List.replicate n d ∨
      ∃ a b c : ℕ, a + b = n ∧ c ≠ d ∧ l = List.replicate a d ++ c :: List.replicate b d

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a037071.main := by
  intro short shape n p hp
  obtain ⟨hpPrime, hpCount, hpLeast⟩ := hp
  by_cases hn : n = 0
  · rw [hn] at hpLeast ⊢
    have htwo : OMA.S_oeis_a037071.countDigit 9 2 = 0 := by
      simp [OMA.S_oeis_a037071.countDigit]
    have hp2 : p = 2 := by
      by_contra h
      exact hpLeast 2 (lt_of_le_of_ne hpPrime.two_le (Ne.symm h)) Nat.prime_two htwo
    subst p
    exact ⟨0, 2, by norm_num, by simp, by norm_num⟩
  have hpShort : p < 10 ^ (n + 1) := by
    by_contra! hlong
    obtain ⟨q, hqShort, hqPrime, hqCount⟩ := short n p (by omega) hpPrime hpCount hlong
    exact hpLeast q (hqShort.trans_le hlong) hqPrime hqCount
  have hpNotThree : p ≠ 3 := by
    intro heq
    subst p
    exact hn (by
      simpa [OMA.S_oeis_a037071.countDigit, Nat.digits_of_lt 10 3 (by omega) (by omega)]
        using hpCount.symm)
  have hpNotDvd : ¬ 3 ∣ p := fun h => hpNotThree ((hpPrime.dvd_iff_eq (by omega)).mp h)
  have hpLength : (Nat.digits 10 p).length ≤ n + 1 :=
    (Nat.digits_length_le_iff (by norm_num) p).mpr hpShort
  -- The digit sum of p is congruent modulo 3 to its exceptional digit, if present.
  rcases shape (Nat.digits 10 p) 9 n hpCount hpLength with hsame | ⟨a, b, c, hab, _, hdigits⟩
  · exfalso
    apply hpNotDvd
    rw [Nat.three_dvd_iff, hsame, List.sum_replicate, nsmul_eq_mul, Nat.dvd_iff_mod_eq_zero]
    omega
  have hcMem : c ∈ Nat.digits 10 p := by simp [hdigits]
  have hcLt : c < 10 := Nat.digits_lt_base (by norm_num) hcMem
  have hcMod : c % 3 ≠ 0 := by
    intro h
    apply hpNotDvd
    rw [Nat.three_dvd_iff, hdigits, List.sum_append, List.sum_cons, List.sum_replicate,
      List.sum_replicate, nsmul_eq_mul, nsmul_eq_mul, Nat.dvd_iff_mod_eq_zero]
    omega
  have hcAllowed : c ∈ ({1, 2, 4, 5, 7, 8} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  refine ⟨a, c, by omega, hcAllowed, ?_⟩
  have hpValue : Nat.ofDigits 10 (List.replicate a 9 ++ c :: List.replicate b 9) = p := by
    rw [← hdigits, Nat.ofDigits_digits]
  have hrep : List.replicate (n + 1) 9 = List.replicate a 9 ++ 9 :: List.replicate b 9 := by
    rw [← List.replicate_succ, ← List.replicate_add]
    congr 1
    omega
  have hcAdd : c + (9 - c) = 9 := by omega
  have hvalue : p + (9 - c) * 10 ^ a = Nat.ofDigits 10 (List.replicate (n + 1) 9) := calc
    p + (9 - c) * 10 ^ a =
        Nat.ofDigits 10 (List.replicate a 9) +
          10 ^ a * ((c + (9 - c)) + 10 * Nat.ofDigits 10 (List.replicate b 9)) := by
      rw [← hpValue, Nat.ofDigits_append, Nat.ofDigits_cons, List.length_replicate]
      ring
    _ = Nat.ofDigits 10 (List.replicate (n + 1) 9) := by
      rw [hrep, Nat.ofDigits_append, Nat.ofDigits_cons, List.length_replicate, hcAdd]
  have hrepValue := allNines (n + 1)
  have hround := roundedPower (n + 1)
  omega

end OMA.R_oeis_a037071_R2
