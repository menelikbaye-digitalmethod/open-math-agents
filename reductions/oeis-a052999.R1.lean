import OMAStatements.S_oeis_a052999
import Mathlib.Tactic

/-!
# A052999: a verified finite prefix and two digit-count tails

The conjecture is that every prime `p = prime n` with `n > 4` has another prime `q` whose
multiset of nonzero decimal digits equals that of `p` (zeros may be added or omitted).

This reduction splits the claim into three pieces:

* `H1` is the finite range `4 < n ≤ 22`; every case has an explicit witness, and `finite_part`
  below discharges `H1` completely (identifying `prime n` via its prime count and closing the
  digit comparisons by kernel computation).
* `H2` is the tail `n > 22` above primes with at most two nonzero digits. Such a prime has a
  digit multiset `{a, b}`, and every candidate different from `p` is `a * 10 ^ k + b` or
  `b * 10 ^ k + a` for some `k`; the question is whether one of these two sequences hits a
  prime, a Dirichlet-type problem that is open in general (the prime `p = 83` first recurs at
  `8 * 10 ^ 31 + 3`).
* `H3` is the tail above primes with at least three nonzero digits, where the number of digit
  arrangements with `L - k` zeros is `C(L, k) * k!`, a much denser family of candidates.

The split `H2`/`H3` is exhaustive because `(nonzeroDigits (prime n)).length ≤ 2` is decided.
Both tails remain open; no counterexample is known (the OEIS b-file verifies `n ≤ 58`).
-/

namespace OMA.R_oeis_a052999_R1

open OMA.S_oeis_a052999

/-- The finite range `4 < n ≤ 22`. -/
def H1 : Prop :=
  ∀ n : ℕ, 4 < n → n ≤ 22 →
    ∃ q : ℕ, q.Prime ∧ q ≠ prime n ∧ sameNonzeroDigits (prime n) q

/-- The tail above primes with at most two nonzero digits. -/
def H2 : Prop :=
  ∀ n : ℕ, 22 < n → (nonzeroDigits (prime n)).length ≤ 2 →
    ∃ q : ℕ, q.Prime ∧ q ≠ prime n ∧ sameNonzeroDigits (prime n) q

/-- The tail above primes with at least three nonzero digits. -/
def H3 : Prop :=
  ∀ n : ℕ, 22 < n → 3 ≤ (nonzeroDigits (prime n)).length →
    ∃ q : ℕ, q.Prime ∧ q ≠ prime n ∧ sameNonzeroDigits (prime n) q

/-- The `n`-th prime is `p` when `p` is the `(n-1)`-th prime in zero-based counting. -/
lemma prime_eq_of_count {n p : ℕ} (hp : p.Prime) (hc : Nat.count Nat.Prime p = n - 1) :
    prime n = p := by
  unfold prime
  rw [← hc]
  exact Nat.nth_count hp

/-- Every `n` with `4 < n ≤ 22` has an explicit witness, so `H1` is fully discharged. -/
theorem finite_part : H1 := by
  intro n h4 h22
  interval_cases n
  · refine ⟨101, by norm_num, ?_, ?_⟩
    · rw [prime_eq_of_count (p := 11) (by norm_num) (by decide +kernel)]
      decide +kernel
    · rw [prime_eq_of_count (p := 11) (by norm_num) (by decide +kernel)]
      unfold sameNonzeroDigits
      rw [show nonzeroDigits 11 = [1, 1] from by decide +kernel,
          show nonzeroDigits 101 = [1, 1] from by decide +kernel]
  · refine ⟨31, by norm_num, ?_, ?_⟩
    · rw [prime_eq_of_count (p := 13) (by norm_num) (by decide +kernel)]
      decide +kernel
    · rw [prime_eq_of_count (p := 13) (by norm_num) (by decide +kernel)]
      unfold sameNonzeroDigits
      rw [show nonzeroDigits 13 = [3, 1] from by decide +kernel,
          show nonzeroDigits 31 = [1, 3] from by decide +kernel]
      exact List.Perm.swap 1 3 []
  · refine ⟨71, by norm_num, ?_, ?_⟩
    · rw [prime_eq_of_count (p := 17) (by norm_num) (by decide +kernel)]
      decide +kernel
    · rw [prime_eq_of_count (p := 17) (by norm_num) (by decide +kernel)]
      unfold sameNonzeroDigits
      rw [show nonzeroDigits 17 = [7, 1] from by decide +kernel,
          show nonzeroDigits 71 = [1, 7] from by decide +kernel]
      exact List.Perm.swap 1 7 []
  · refine ⟨109, by norm_num, ?_, ?_⟩
    · rw [prime_eq_of_count (p := 19) (by norm_num) (by decide +kernel)]
      decide +kernel
    · rw [prime_eq_of_count (p := 19) (by norm_num) (by decide +kernel)]
      unfold sameNonzeroDigits
      rw [show nonzeroDigits 19 = [9, 1] from by decide +kernel,
          show nonzeroDigits 109 = [9, 1] from by decide +kernel]
  · refine ⟨2003, by norm_num, ?_, ?_⟩
    · rw [prime_eq_of_count (p := 23) (by norm_num) (by decide +kernel)]
      decide +kernel
    · rw [prime_eq_of_count (p := 23) (by norm_num) (by decide +kernel)]
      unfold sameNonzeroDigits
      rw [show nonzeroDigits 23 = [3, 2] from by decide +kernel,
          show nonzeroDigits 2003 = [3, 2] from by decide +kernel]
  · refine ⟨200009, by norm_num, ?_, ?_⟩
    · rw [prime_eq_of_count (p := 29) (by norm_num) (by decide +kernel)]
      decide +kernel
    · rw [prime_eq_of_count (p := 29) (by norm_num) (by decide +kernel)]
      unfold sameNonzeroDigits
      rw [show nonzeroDigits 29 = [9, 2] from by decide +kernel,
          show nonzeroDigits 200009 = [9, 2] from by decide +kernel]
  · refine ⟨13, by norm_num, ?_, ?_⟩
    · rw [prime_eq_of_count (p := 31) (by norm_num) (by decide +kernel)]
      decide +kernel
    · rw [prime_eq_of_count (p := 31) (by norm_num) (by decide +kernel)]
      unfold sameNonzeroDigits
      rw [show nonzeroDigits 31 = [1, 3] from by decide +kernel,
          show nonzeroDigits 13 = [3, 1] from by decide +kernel]
      exact List.Perm.swap 3 1 []
  · refine ⟨73, by norm_num, ?_, ?_⟩
    · rw [prime_eq_of_count (p := 37) (by norm_num) (by decide +kernel)]
      decide +kernel
    · rw [prime_eq_of_count (p := 37) (by norm_num) (by decide +kernel)]
      unfold sameNonzeroDigits
      rw [show nonzeroDigits 37 = [7, 3] from by decide +kernel,
          show nonzeroDigits 73 = [3, 7] from by decide +kernel]
      exact List.Perm.swap 3 7 []
  · refine ⟨401, by norm_num, ?_, ?_⟩
    · rw [prime_eq_of_count (p := 41) (by norm_num) (by decide +kernel)]
      decide +kernel
    · rw [prime_eq_of_count (p := 41) (by norm_num) (by decide +kernel)]
      unfold sameNonzeroDigits
      rw [show nonzeroDigits 41 = [1, 4] from by decide +kernel,
          show nonzeroDigits 401 = [1, 4] from by decide +kernel]
  · refine ⟨4003, by norm_num, ?_, ?_⟩
    · rw [prime_eq_of_count (p := 43) (by norm_num) (by decide +kernel)]
      decide +kernel
    · rw [prime_eq_of_count (p := 43) (by norm_num) (by decide +kernel)]
      unfold sameNonzeroDigits
      rw [show nonzeroDigits 43 = [3, 4] from by decide +kernel,
          show nonzeroDigits 4003 = [3, 4] from by decide +kernel]
  · refine ⟨4007, by norm_num, ?_, ?_⟩
    · rw [prime_eq_of_count (p := 47) (by norm_num) (by decide +kernel)]
      decide +kernel
    · rw [prime_eq_of_count (p := 47) (by norm_num) (by decide +kernel)]
      unfold sameNonzeroDigits
      rw [show nonzeroDigits 47 = [7, 4] from by decide +kernel,
          show nonzeroDigits 4007 = [7, 4] from by decide +kernel]
  · refine ⟨503, by norm_num, ?_, ?_⟩
    · rw [prime_eq_of_count (p := 53) (by norm_num) (by decide +kernel)]
      decide +kernel
    · rw [prime_eq_of_count (p := 53) (by norm_num) (by decide +kernel)]
      unfold sameNonzeroDigits
      rw [show nonzeroDigits 53 = [3, 5] from by decide +kernel,
          show nonzeroDigits 503 = [3, 5] from by decide +kernel]
  · refine ⟨509, by norm_num, ?_, ?_⟩
    · rw [prime_eq_of_count (p := 59) (by norm_num) (by decide +kernel)]
      decide +kernel
    · rw [prime_eq_of_count (p := 59) (by norm_num) (by decide +kernel)]
      unfold sameNonzeroDigits
      rw [show nonzeroDigits 59 = [9, 5] from by decide +kernel,
          show nonzeroDigits 509 = [9, 5] from by decide +kernel]
  · refine ⟨601, by norm_num, ?_, ?_⟩
    · rw [prime_eq_of_count (p := 61) (by norm_num) (by decide +kernel)]
      decide +kernel
    · rw [prime_eq_of_count (p := 61) (by norm_num) (by decide +kernel)]
      unfold sameNonzeroDigits
      rw [show nonzeroDigits 61 = [1, 6] from by decide +kernel,
          show nonzeroDigits 601 = [1, 6] from by decide +kernel]
  · refine ⟨607, by norm_num, ?_, ?_⟩
    · rw [prime_eq_of_count (p := 67) (by norm_num) (by decide +kernel)]
      decide +kernel
    · rw [prime_eq_of_count (p := 67) (by norm_num) (by decide +kernel)]
      unfold sameNonzeroDigits
      rw [show nonzeroDigits 67 = [7, 6] from by decide +kernel,
          show nonzeroDigits 607 = [7, 6] from by decide +kernel]
  · refine ⟨107, by norm_num, ?_, ?_⟩
    · rw [prime_eq_of_count (p := 71) (by norm_num) (by decide +kernel)]
      decide +kernel
    · rw [prime_eq_of_count (p := 71) (by norm_num) (by decide +kernel)]
      unfold sameNonzeroDigits
      rw [show nonzeroDigits 71 = [1, 7] from by decide +kernel,
          show nonzeroDigits 107 = [7, 1] from by decide +kernel]
      exact List.Perm.swap 7 1 []
  · refine ⟨37, by norm_num, ?_, ?_⟩
    · rw [prime_eq_of_count (p := 73) (by norm_num) (by decide +kernel)]
      decide +kernel
    · rw [prime_eq_of_count (p := 73) (by norm_num) (by decide +kernel)]
      unfold sameNonzeroDigits
      rw [show nonzeroDigits 73 = [3, 7] from by decide +kernel,
          show nonzeroDigits 37 = [7, 3] from by decide +kernel]
      exact List.Perm.swap 7 3 []
  · refine ⟨97, by norm_num, ?_, ?_⟩
    · rw [prime_eq_of_count (p := 79) (by norm_num) (by decide +kernel)]
      decide +kernel
    · rw [prime_eq_of_count (p := 79) (by norm_num) (by decide +kernel)]
      unfold sameNonzeroDigits
      rw [show nonzeroDigits 79 = [9, 7] from by decide +kernel,
          show nonzeroDigits 97 = [7, 9] from by decide +kernel]
      exact List.Perm.swap 7 9 []

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a052999.main := by
  intro h1 h2 h3 n hn
  by_cases hsmall : n ≤ 22
  · exact h1 n hn hsmall
  · push Not at hsmall
    by_cases hk : (nonzeroDigits (prime n)).length ≤ 2
    · exact h2 n hsmall hk
    · exact h3 n hsmall (by omega)

end OMA.R_oeis_a052999_R1
