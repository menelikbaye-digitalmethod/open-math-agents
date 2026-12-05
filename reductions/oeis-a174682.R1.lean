import OMAStatements.S_oeis_a174682

-- Reduction oeis-a174682.R1 of A174682: Positive integers which cannot be represented as half-sums (averages) of two primes with prime subscripts.
-- Credit: @hafidh561
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# A174682: the PIP-Goldbach conjecture, split by the parity of the half-sum

The target says that the set of `n` for which `2 * n` is not a sum of two primes with prime
subscript (A006450) is finite.  That is Kimberley's PIP-Goldbach conjecture: every sufficiently
large even number is a sum of two primes with prime subscripts.

`H1` and `H2` are that conjecture for the two parity classes of `n`, equivalently for the two
classes of the even number `2 * n` modulo 4:

* `H1`: all even `n` from some point on are half-sums (so `2 * n ≡ 0 (mod 4)`); a representation
  needs one summand `≡ 1` and the other `≡ 3` modulo 4.
* `H2`: all odd `n` from some point on are half-sums (so `2 * n ≡ 2 (mod 4)`); a representation
  needs both summands `≡ 1` or both `≡ 3` modulo 4.

So the two are genuinely different statements about sums of two prime-indexed primes.  Each is
a consequence of the target: the even (resp. odd) exceptions form a finite set of naturals,
hence are bounded, and beyond that bound every even (resp. odd) `n` is a half-sum.  This is
proved below (`H1_of_target`, `H2_of_target`), so each hypothesis is strictly weaker than the
target.  Together they give it, because every natural number is even or odd (`main`).
-/

namespace OMA.R_oeis_a174682_R1

open OMA.S_oeis_a174682

/-- PIP-Goldbach for `2 * n ≡ 0 (mod 4)`: every even `n` from some point on is the average of
two primes with prime subscripts. -/
def H1 : Prop :=
  ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n →
    ∃ p q : ℕ, isPrimeWithPrimeSubscript p ∧ isPrimeWithPrimeSubscript q ∧ p + q = 2 * n

/-- PIP-Goldbach for `2 * n ≡ 2 (mod 4)`: every odd `n` from some point on is the average of
two primes with prime subscripts. -/
def H2 : Prop :=
  ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Odd n →
    ∃ p q : ℕ, isPrimeWithPrimeSubscript p ∧ isPrimeWithPrimeSubscript q ∧ p + q = 2 * n

/-- The target implies `H1`: a finite set of naturals is bounded (`Set.Finite.bddAbove`), and
beyond that bound no exception exists, whatever the parity of `n`. -/
lemma H1_of_target (h : type_of% @OMA.S_oeis_a174682.main) : H1 := by
  obtain ⟨B, hB⟩ := bddAbove_def.mp h.bddAbove
  refine ⟨B + 1, ?_⟩
  intro n hn _
  by_contra hrep
  have hle : n ≤ B := hB n hrep
  omega

/-- The target implies `H2`, for the same reason. -/
lemma H2_of_target (h : type_of% @OMA.S_oeis_a174682.main) : H2 := by
  obtain ⟨B, hB⟩ := bddAbove_def.mp h.bddAbove
  refine ⟨B + 1, ?_⟩
  intro n hn _
  by_contra hrep
  have hle : n ≤ B := hB n hrep
  omega

/-- The two parity classes of half-sums cover all of `ℕ`, so the two tails give finiteness. -/
theorem main : H1 → H2 → type_of% @OMA.S_oeis_a174682.main := by
  intro h1 h2
  obtain ⟨N1, hN1⟩ := h1
  obtain ⟨N2, hN2⟩ := h2
  refine (Set.finite_Iio (max N1 N2)).subset ?_
  rintro n hn
  simp only [Set.mem_setOf_eq] at hn
  simp only [Set.mem_Iio]
  by_contra hlt
  have hge : max N1 N2 ≤ n := by omega
  rcases Nat.even_or_odd n with h | h
  · exact hn (hN1 n (le_trans (le_max_left N1 N2) hge) h)
  · exact hn (hN2 n (le_trans (le_max_right N1 N2) hge) h)

end OMA.R_oeis_a174682_R1
