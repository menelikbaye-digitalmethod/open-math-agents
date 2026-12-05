import OMAStatements.S_oeis_a093489

/-!
# Reduction of A093489: total signature symmetry

`a n` counts the `r` with `1 ≤ r < n` such that `n - r` and `n + r` have the same prime
signature.  The conjecture has two halves:

* part 1: no term vanishes for `n > 3` (a Goldbach-flavoured existence statement);
* part 2: every value is taken only finitely often (a counting statement).

This reduction proves the finite base case `4 ≤ n ≤ 1000` of part 1, by exhibiting for each `n`
a split `2n = p + q` into two distinct primes; then both prime signatures are `{1}`.  What
remains is

* `H1`: part 1 on the tail `n > 1000`;
* `H2`: part 2 for positive values only.  The case `k = 0` is derived here from `H1`: a
  vanishing term past 1000 is forbidden by `H1`, so at most the 1001 smaller values of `n`
  can have `a n = 0`.

Credit: @hafidh561
-/

namespace OMA.R_oeis_a093489_R1

/-- Part (1) of the conjecture on the tail `n > 1000`. -/
def H1 : Prop := ∀ n : ℕ, 1000 < n → OMA.S_oeis_a093489.a n ≠ 0

/-- Part (2) of the conjecture, restricted to positive values `k`. -/
def H2 : Prop := ∀ k : ℕ, 0 < k → {n : ℕ | OMA.S_oeis_a093489.a n = k}.Finite

namespace Aux

open OMA.S_oeis_a093489

/-- The prime signature of a prime is `{1}`. -/
lemma sig_prime {p : ℕ} (hp : p.Prime) : sig p = ({1} : Multiset ℕ) := by
  unfold sig
  rw [hp.primeFactors, hp.factorization]
  simp

/-- A witness `r` with `1 ≤ r < n` and equal signatures makes `a n` nonzero. -/
lemma a_ne_zero_of_witness {n r : ℕ} (h1 : 1 ≤ r) (h2 : r < n)
    (h : sig (n - r) = sig (n + r)) : a n ≠ 0 := by
  have hfin : ({r : ℕ | 1 ≤ r ∧ r < n ∧ sig (n - r) = sig (n + r)}).Finite :=
    Set.Finite.subset (Set.finite_Iio n) (by intro x hx; exact hx.2.1)
  have hpos : 0 < (Set.ncard {r : ℕ | 1 ≤ r ∧ r < n ∧ sig (n - r) = sig (n + r)}) :=
    (Set.ncard_pos hfin).mpr ⟨r, h1, h2, h⟩
  unfold a
  omega

end Aux

-- Base case, in blocks of 100 values of `n`.
lemma base_1 : ∀ n : ℕ, 3 < n → n ≤ 103 → OMA.S_oeis_a093489.a n ≠ 0 := by
  intro n hn hN
  interval_cases n
  · exact Aux.a_ne_zero_of_witness (n := 4) (r := 1) (by norm_num) (by norm_num)
      (by rw [show 4 - 1 = 3 by norm_num, show 4 + 1 = 5 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 5) (r := 2) (by norm_num) (by norm_num)
      (by rw [show 5 - 2 = 3 by norm_num, show 5 + 2 = 7 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 6) (r := 1) (by norm_num) (by norm_num)
      (by rw [show 6 - 1 = 5 by norm_num, show 6 + 1 = 7 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 7) (r := 4) (by norm_num) (by norm_num)
      (by rw [show 7 - 4 = 3 by norm_num, show 7 + 4 = 11 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 8) (r := 5) (by norm_num) (by norm_num)
      (by rw [show 8 - 5 = 3 by norm_num, show 8 + 5 = 13 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 9) (r := 4) (by norm_num) (by norm_num)
      (by rw [show 9 - 4 = 5 by norm_num, show 9 + 4 = 13 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 10) (r := 7) (by norm_num) (by norm_num)
      (by rw [show 10 - 7 = 3 by norm_num, show 10 + 7 = 17 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 11) (r := 8) (by norm_num) (by norm_num)
      (by rw [show 11 - 8 = 3 by norm_num, show 11 + 8 = 19 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 12) (r := 7) (by norm_num) (by norm_num)
      (by rw [show 12 - 7 = 5 by norm_num, show 12 + 7 = 19 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 13) (r := 10) (by norm_num) (by norm_num)
      (by rw [show 13 - 10 = 3 by norm_num, show 13 + 10 = 23 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 14) (r := 9) (by norm_num) (by norm_num)
      (by rw [show 14 - 9 = 5 by norm_num, show 14 + 9 = 23 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 15) (r := 8) (by norm_num) (by norm_num)
      (by rw [show 15 - 8 = 7 by norm_num, show 15 + 8 = 23 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 16) (r := 13) (by norm_num) (by norm_num)
      (by rw [show 16 - 13 = 3 by norm_num, show 16 + 13 = 29 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 17) (r := 14) (by norm_num) (by norm_num)
      (by rw [show 17 - 14 = 3 by norm_num, show 17 + 14 = 31 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 18) (r := 13) (by norm_num) (by norm_num)
      (by rw [show 18 - 13 = 5 by norm_num, show 18 + 13 = 31 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 19) (r := 12) (by norm_num) (by norm_num)
      (by rw [show 19 - 12 = 7 by norm_num, show 19 + 12 = 31 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 20) (r := 17) (by norm_num) (by norm_num)
      (by rw [show 20 - 17 = 3 by norm_num, show 20 + 17 = 37 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 21) (r := 16) (by norm_num) (by norm_num)
      (by rw [show 21 - 16 = 5 by norm_num, show 21 + 16 = 37 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 22) (r := 19) (by norm_num) (by norm_num)
      (by rw [show 22 - 19 = 3 by norm_num, show 22 + 19 = 41 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 23) (r := 20) (by norm_num) (by norm_num)
      (by rw [show 23 - 20 = 3 by norm_num, show 23 + 20 = 43 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 24) (r := 19) (by norm_num) (by norm_num)
      (by rw [show 24 - 19 = 5 by norm_num, show 24 + 19 = 43 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 25) (r := 22) (by norm_num) (by norm_num)
      (by rw [show 25 - 22 = 3 by norm_num, show 25 + 22 = 47 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 26) (r := 21) (by norm_num) (by norm_num)
      (by rw [show 26 - 21 = 5 by norm_num, show 26 + 21 = 47 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 27) (r := 20) (by norm_num) (by norm_num)
      (by rw [show 27 - 20 = 7 by norm_num, show 27 + 20 = 47 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 28) (r := 25) (by norm_num) (by norm_num)
      (by rw [show 28 - 25 = 3 by norm_num, show 28 + 25 = 53 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 29) (r := 24) (by norm_num) (by norm_num)
      (by rw [show 29 - 24 = 5 by norm_num, show 29 + 24 = 53 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 30) (r := 23) (by norm_num) (by norm_num)
      (by rw [show 30 - 23 = 7 by norm_num, show 30 + 23 = 53 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 31) (r := 28) (by norm_num) (by norm_num)
      (by rw [show 31 - 28 = 3 by norm_num, show 31 + 28 = 59 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 32) (r := 29) (by norm_num) (by norm_num)
      (by rw [show 32 - 29 = 3 by norm_num, show 32 + 29 = 61 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 33) (r := 28) (by norm_num) (by norm_num)
      (by rw [show 33 - 28 = 5 by norm_num, show 33 + 28 = 61 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 34) (r := 27) (by norm_num) (by norm_num)
      (by rw [show 34 - 27 = 7 by norm_num, show 34 + 27 = 61 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 35) (r := 32) (by norm_num) (by norm_num)
      (by rw [show 35 - 32 = 3 by norm_num, show 35 + 32 = 67 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 36) (r := 31) (by norm_num) (by norm_num)
      (by rw [show 36 - 31 = 5 by norm_num, show 36 + 31 = 67 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 37) (r := 34) (by norm_num) (by norm_num)
      (by rw [show 37 - 34 = 3 by norm_num, show 37 + 34 = 71 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 38) (r := 35) (by norm_num) (by norm_num)
      (by rw [show 38 - 35 = 3 by norm_num, show 38 + 35 = 73 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 39) (r := 34) (by norm_num) (by norm_num)
      (by rw [show 39 - 34 = 5 by norm_num, show 39 + 34 = 73 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 40) (r := 33) (by norm_num) (by norm_num)
      (by rw [show 40 - 33 = 7 by norm_num, show 40 + 33 = 73 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 41) (r := 38) (by norm_num) (by norm_num)
      (by rw [show 41 - 38 = 3 by norm_num, show 41 + 38 = 79 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 42) (r := 37) (by norm_num) (by norm_num)
      (by rw [show 42 - 37 = 5 by norm_num, show 42 + 37 = 79 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 43) (r := 40) (by norm_num) (by norm_num)
      (by rw [show 43 - 40 = 3 by norm_num, show 43 + 40 = 83 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 44) (r := 39) (by norm_num) (by norm_num)
      (by rw [show 44 - 39 = 5 by norm_num, show 44 + 39 = 83 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 45) (r := 38) (by norm_num) (by norm_num)
      (by rw [show 45 - 38 = 7 by norm_num, show 45 + 38 = 83 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 46) (r := 43) (by norm_num) (by norm_num)
      (by rw [show 46 - 43 = 3 by norm_num, show 46 + 43 = 89 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 47) (r := 42) (by norm_num) (by norm_num)
      (by rw [show 47 - 42 = 5 by norm_num, show 47 + 42 = 89 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 48) (r := 41) (by norm_num) (by norm_num)
      (by rw [show 48 - 41 = 7 by norm_num, show 48 + 41 = 89 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 49) (r := 30) (by norm_num) (by norm_num)
      (by rw [show 49 - 30 = 19 by norm_num, show 49 + 30 = 79 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 50) (r := 47) (by norm_num) (by norm_num)
      (by rw [show 50 - 47 = 3 by norm_num, show 50 + 47 = 97 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 51) (r := 46) (by norm_num) (by norm_num)
      (by rw [show 51 - 46 = 5 by norm_num, show 51 + 46 = 97 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 52) (r := 49) (by norm_num) (by norm_num)
      (by rw [show 52 - 49 = 3 by norm_num, show 52 + 49 = 101 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 53) (r := 50) (by norm_num) (by norm_num)
      (by rw [show 53 - 50 = 3 by norm_num, show 53 + 50 = 103 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 54) (r := 49) (by norm_num) (by norm_num)
      (by rw [show 54 - 49 = 5 by norm_num, show 54 + 49 = 103 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 55) (r := 52) (by norm_num) (by norm_num)
      (by rw [show 55 - 52 = 3 by norm_num, show 55 + 52 = 107 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 56) (r := 53) (by norm_num) (by norm_num)
      (by rw [show 56 - 53 = 3 by norm_num, show 56 + 53 = 109 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 57) (r := 52) (by norm_num) (by norm_num)
      (by rw [show 57 - 52 = 5 by norm_num, show 57 + 52 = 109 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 58) (r := 55) (by norm_num) (by norm_num)
      (by rw [show 58 - 55 = 3 by norm_num, show 58 + 55 = 113 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 59) (r := 54) (by norm_num) (by norm_num)
      (by rw [show 59 - 54 = 5 by norm_num, show 59 + 54 = 113 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 60) (r := 53) (by norm_num) (by norm_num)
      (by rw [show 60 - 53 = 7 by norm_num, show 60 + 53 = 113 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 61) (r := 48) (by norm_num) (by norm_num)
      (by rw [show 61 - 48 = 13 by norm_num, show 61 + 48 = 109 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 62) (r := 51) (by norm_num) (by norm_num)
      (by rw [show 62 - 51 = 11 by norm_num, show 62 + 51 = 113 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 63) (r := 50) (by norm_num) (by norm_num)
      (by rw [show 63 - 50 = 13 by norm_num, show 63 + 50 = 113 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 64) (r := 45) (by norm_num) (by norm_num)
      (by rw [show 64 - 45 = 19 by norm_num, show 64 + 45 = 109 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 65) (r := 62) (by norm_num) (by norm_num)
      (by rw [show 65 - 62 = 3 by norm_num, show 65 + 62 = 127 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 66) (r := 61) (by norm_num) (by norm_num)
      (by rw [show 66 - 61 = 5 by norm_num, show 66 + 61 = 127 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 67) (r := 64) (by norm_num) (by norm_num)
      (by rw [show 67 - 64 = 3 by norm_num, show 67 + 64 = 131 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 68) (r := 63) (by norm_num) (by norm_num)
      (by rw [show 68 - 63 = 5 by norm_num, show 68 + 63 = 131 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 69) (r := 62) (by norm_num) (by norm_num)
      (by rw [show 69 - 62 = 7 by norm_num, show 69 + 62 = 131 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 70) (r := 67) (by norm_num) (by norm_num)
      (by rw [show 70 - 67 = 3 by norm_num, show 70 + 67 = 137 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 71) (r := 68) (by norm_num) (by norm_num)
      (by rw [show 71 - 68 = 3 by norm_num, show 71 + 68 = 139 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 72) (r := 67) (by norm_num) (by norm_num)
      (by rw [show 72 - 67 = 5 by norm_num, show 72 + 67 = 139 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 73) (r := 66) (by norm_num) (by norm_num)
      (by rw [show 73 - 66 = 7 by norm_num, show 73 + 66 = 139 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 74) (r := 63) (by norm_num) (by norm_num)
      (by rw [show 74 - 63 = 11 by norm_num, show 74 + 63 = 137 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 75) (r := 64) (by norm_num) (by norm_num)
      (by rw [show 75 - 64 = 11 by norm_num, show 75 + 64 = 139 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 76) (r := 73) (by norm_num) (by norm_num)
      (by rw [show 76 - 73 = 3 by norm_num, show 76 + 73 = 149 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 77) (r := 74) (by norm_num) (by norm_num)
      (by rw [show 77 - 74 = 3 by norm_num, show 77 + 74 = 151 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 78) (r := 73) (by norm_num) (by norm_num)
      (by rw [show 78 - 73 = 5 by norm_num, show 78 + 73 = 151 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 79) (r := 72) (by norm_num) (by norm_num)
      (by rw [show 79 - 72 = 7 by norm_num, show 79 + 72 = 151 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 80) (r := 77) (by norm_num) (by norm_num)
      (by rw [show 80 - 77 = 3 by norm_num, show 80 + 77 = 157 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 81) (r := 76) (by norm_num) (by norm_num)
      (by rw [show 81 - 76 = 5 by norm_num, show 81 + 76 = 157 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 82) (r := 75) (by norm_num) (by norm_num)
      (by rw [show 82 - 75 = 7 by norm_num, show 82 + 75 = 157 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 83) (r := 80) (by norm_num) (by norm_num)
      (by rw [show 83 - 80 = 3 by norm_num, show 83 + 80 = 163 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 84) (r := 79) (by norm_num) (by norm_num)
      (by rw [show 84 - 79 = 5 by norm_num, show 84 + 79 = 163 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 85) (r := 82) (by norm_num) (by norm_num)
      (by rw [show 85 - 82 = 3 by norm_num, show 85 + 82 = 167 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 86) (r := 81) (by norm_num) (by norm_num)
      (by rw [show 86 - 81 = 5 by norm_num, show 86 + 81 = 167 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 87) (r := 80) (by norm_num) (by norm_num)
      (by rw [show 87 - 80 = 7 by norm_num, show 87 + 80 = 167 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 88) (r := 85) (by norm_num) (by norm_num)
      (by rw [show 88 - 85 = 3 by norm_num, show 88 + 85 = 173 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 89) (r := 84) (by norm_num) (by norm_num)
      (by rw [show 89 - 84 = 5 by norm_num, show 89 + 84 = 173 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 90) (r := 83) (by norm_num) (by norm_num)
      (by rw [show 90 - 83 = 7 by norm_num, show 90 + 83 = 173 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 91) (r := 88) (by norm_num) (by norm_num)
      (by rw [show 91 - 88 = 3 by norm_num, show 91 + 88 = 179 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 92) (r := 89) (by norm_num) (by norm_num)
      (by rw [show 92 - 89 = 3 by norm_num, show 92 + 89 = 181 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 93) (r := 88) (by norm_num) (by norm_num)
      (by rw [show 93 - 88 = 5 by norm_num, show 93 + 88 = 181 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 94) (r := 87) (by norm_num) (by norm_num)
      (by rw [show 94 - 87 = 7 by norm_num, show 94 + 87 = 181 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 95) (r := 84) (by norm_num) (by norm_num)
      (by rw [show 95 - 84 = 11 by norm_num, show 95 + 84 = 179 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 96) (r := 85) (by norm_num) (by norm_num)
      (by rw [show 96 - 85 = 11 by norm_num, show 96 + 85 = 181 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 97) (r := 94) (by norm_num) (by norm_num)
      (by rw [show 97 - 94 = 3 by norm_num, show 97 + 94 = 191 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 98) (r := 95) (by norm_num) (by norm_num)
      (by rw [show 98 - 95 = 3 by norm_num, show 98 + 95 = 193 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 99) (r := 94) (by norm_num) (by norm_num)
      (by rw [show 99 - 94 = 5 by norm_num, show 99 + 94 = 193 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 100) (r := 97) (by norm_num) (by norm_num)
      (by rw [show 100 - 97 = 3 by norm_num, show 100 + 97 = 197 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 101) (r := 98) (by norm_num) (by norm_num)
      (by rw [show 101 - 98 = 3 by norm_num, show 101 + 98 = 199 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 102) (r := 97) (by norm_num) (by norm_num)
      (by rw [show 102 - 97 = 5 by norm_num, show 102 + 97 = 199 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 103) (r := 96) (by norm_num) (by norm_num)
      (by rw [show 103 - 96 = 7 by norm_num, show 103 + 96 = 199 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])

lemma base_2 : ∀ n : ℕ, 103 < n → n ≤ 203 → OMA.S_oeis_a093489.a n ≠ 0 := by
  intro n hn hN
  interval_cases n
  · exact Aux.a_ne_zero_of_witness (n := 104) (r := 93) (by norm_num) (by norm_num)
      (by rw [show 104 - 93 = 11 by norm_num, show 104 + 93 = 197 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 105) (r := 94) (by norm_num) (by norm_num)
      (by rw [show 105 - 94 = 11 by norm_num, show 105 + 94 = 199 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 106) (r := 93) (by norm_num) (by norm_num)
      (by rw [show 106 - 93 = 13 by norm_num, show 106 + 93 = 199 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 107) (r := 104) (by norm_num) (by norm_num)
      (by rw [show 107 - 104 = 3 by norm_num, show 107 + 104 = 211 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 108) (r := 103) (by norm_num) (by norm_num)
      (by rw [show 108 - 103 = 5 by norm_num, show 108 + 103 = 211 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 109) (r := 102) (by norm_num) (by norm_num)
      (by rw [show 109 - 102 = 7 by norm_num, show 109 + 102 = 211 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 110) (r := 87) (by norm_num) (by norm_num)
      (by rw [show 110 - 87 = 23 by norm_num, show 110 + 87 = 197 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 111) (r := 100) (by norm_num) (by norm_num)
      (by rw [show 111 - 100 = 11 by norm_num, show 111 + 100 = 211 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 112) (r := 99) (by norm_num) (by norm_num)
      (by rw [show 112 - 99 = 13 by norm_num, show 112 + 99 = 211 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 113) (r := 110) (by norm_num) (by norm_num)
      (by rw [show 113 - 110 = 3 by norm_num, show 113 + 110 = 223 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 114) (r := 109) (by norm_num) (by norm_num)
      (by rw [show 114 - 109 = 5 by norm_num, show 114 + 109 = 223 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 115) (r := 112) (by norm_num) (by norm_num)
      (by rw [show 115 - 112 = 3 by norm_num, show 115 + 112 = 227 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 116) (r := 113) (by norm_num) (by norm_num)
      (by rw [show 116 - 113 = 3 by norm_num, show 116 + 113 = 229 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 117) (r := 112) (by norm_num) (by norm_num)
      (by rw [show 117 - 112 = 5 by norm_num, show 117 + 112 = 229 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 118) (r := 115) (by norm_num) (by norm_num)
      (by rw [show 118 - 115 = 3 by norm_num, show 118 + 115 = 233 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 119) (r := 114) (by norm_num) (by norm_num)
      (by rw [show 119 - 114 = 5 by norm_num, show 119 + 114 = 233 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 120) (r := 113) (by norm_num) (by norm_num)
      (by rw [show 120 - 113 = 7 by norm_num, show 120 + 113 = 233 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 121) (r := 118) (by norm_num) (by norm_num)
      (by rw [show 121 - 118 = 3 by norm_num, show 121 + 118 = 239 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 122) (r := 119) (by norm_num) (by norm_num)
      (by rw [show 122 - 119 = 3 by norm_num, show 122 + 119 = 241 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 123) (r := 118) (by norm_num) (by norm_num)
      (by rw [show 123 - 118 = 5 by norm_num, show 123 + 118 = 241 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 124) (r := 117) (by norm_num) (by norm_num)
      (by rw [show 124 - 117 = 7 by norm_num, show 124 + 117 = 241 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 125) (r := 114) (by norm_num) (by norm_num)
      (by rw [show 125 - 114 = 11 by norm_num, show 125 + 114 = 239 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 126) (r := 115) (by norm_num) (by norm_num)
      (by rw [show 126 - 115 = 11 by norm_num, show 126 + 115 = 241 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 127) (r := 124) (by norm_num) (by norm_num)
      (by rw [show 127 - 124 = 3 by norm_num, show 127 + 124 = 251 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 128) (r := 123) (by norm_num) (by norm_num)
      (by rw [show 128 - 123 = 5 by norm_num, show 128 + 123 = 251 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 129) (r := 122) (by norm_num) (by norm_num)
      (by rw [show 129 - 122 = 7 by norm_num, show 129 + 122 = 251 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 130) (r := 127) (by norm_num) (by norm_num)
      (by rw [show 130 - 127 = 3 by norm_num, show 130 + 127 = 257 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 131) (r := 126) (by norm_num) (by norm_num)
      (by rw [show 131 - 126 = 5 by norm_num, show 131 + 126 = 257 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 132) (r := 125) (by norm_num) (by norm_num)
      (by rw [show 132 - 125 = 7 by norm_num, show 132 + 125 = 257 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 133) (r := 130) (by norm_num) (by norm_num)
      (by rw [show 133 - 130 = 3 by norm_num, show 133 + 130 = 263 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 134) (r := 129) (by norm_num) (by norm_num)
      (by rw [show 134 - 129 = 5 by norm_num, show 134 + 129 = 263 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 135) (r := 128) (by norm_num) (by norm_num)
      (by rw [show 135 - 128 = 7 by norm_num, show 135 + 128 = 263 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 136) (r := 133) (by norm_num) (by norm_num)
      (by rw [show 136 - 133 = 3 by norm_num, show 136 + 133 = 269 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 137) (r := 134) (by norm_num) (by norm_num)
      (by rw [show 137 - 134 = 3 by norm_num, show 137 + 134 = 271 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 138) (r := 133) (by norm_num) (by norm_num)
      (by rw [show 138 - 133 = 5 by norm_num, show 138 + 133 = 271 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 139) (r := 132) (by norm_num) (by norm_num)
      (by rw [show 139 - 132 = 7 by norm_num, show 139 + 132 = 271 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 140) (r := 137) (by norm_num) (by norm_num)
      (by rw [show 140 - 137 = 3 by norm_num, show 140 + 137 = 277 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 141) (r := 136) (by norm_num) (by norm_num)
      (by rw [show 141 - 136 = 5 by norm_num, show 141 + 136 = 277 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 142) (r := 139) (by norm_num) (by norm_num)
      (by rw [show 142 - 139 = 3 by norm_num, show 142 + 139 = 281 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 143) (r := 140) (by norm_num) (by norm_num)
      (by rw [show 143 - 140 = 3 by norm_num, show 143 + 140 = 283 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 144) (r := 139) (by norm_num) (by norm_num)
      (by rw [show 144 - 139 = 5 by norm_num, show 144 + 139 = 283 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 145) (r := 138) (by norm_num) (by norm_num)
      (by rw [show 145 - 138 = 7 by norm_num, show 145 + 138 = 283 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 146) (r := 135) (by norm_num) (by norm_num)
      (by rw [show 146 - 135 = 11 by norm_num, show 146 + 135 = 281 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 147) (r := 136) (by norm_num) (by norm_num)
      (by rw [show 147 - 136 = 11 by norm_num, show 147 + 136 = 283 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 148) (r := 145) (by norm_num) (by norm_num)
      (by rw [show 148 - 145 = 3 by norm_num, show 148 + 145 = 293 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 149) (r := 144) (by norm_num) (by norm_num)
      (by rw [show 149 - 144 = 5 by norm_num, show 149 + 144 = 293 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 150) (r := 143) (by norm_num) (by norm_num)
      (by rw [show 150 - 143 = 7 by norm_num, show 150 + 143 = 293 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 151) (r := 132) (by norm_num) (by norm_num)
      (by rw [show 151 - 132 = 19 by norm_num, show 151 + 132 = 283 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 152) (r := 141) (by norm_num) (by norm_num)
      (by rw [show 152 - 141 = 11 by norm_num, show 152 + 141 = 293 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 153) (r := 140) (by norm_num) (by norm_num)
      (by rw [show 153 - 140 = 13 by norm_num, show 153 + 140 = 293 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 154) (r := 123) (by norm_num) (by norm_num)
      (by rw [show 154 - 123 = 31 by norm_num, show 154 + 123 = 277 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 155) (r := 152) (by norm_num) (by norm_num)
      (by rw [show 155 - 152 = 3 by norm_num, show 155 + 152 = 307 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 156) (r := 151) (by norm_num) (by norm_num)
      (by rw [show 156 - 151 = 5 by norm_num, show 156 + 151 = 307 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 157) (r := 154) (by norm_num) (by norm_num)
      (by rw [show 157 - 154 = 3 by norm_num, show 157 + 154 = 311 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 158) (r := 155) (by norm_num) (by norm_num)
      (by rw [show 158 - 155 = 3 by norm_num, show 158 + 155 = 313 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 159) (r := 154) (by norm_num) (by norm_num)
      (by rw [show 159 - 154 = 5 by norm_num, show 159 + 154 = 313 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 160) (r := 157) (by norm_num) (by norm_num)
      (by rw [show 160 - 157 = 3 by norm_num, show 160 + 157 = 317 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 161) (r := 156) (by norm_num) (by norm_num)
      (by rw [show 161 - 156 = 5 by norm_num, show 161 + 156 = 317 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 162) (r := 155) (by norm_num) (by norm_num)
      (by rw [show 162 - 155 = 7 by norm_num, show 162 + 155 = 317 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 163) (r := 150) (by norm_num) (by norm_num)
      (by rw [show 163 - 150 = 13 by norm_num, show 163 + 150 = 313 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 164) (r := 153) (by norm_num) (by norm_num)
      (by rw [show 164 - 153 = 11 by norm_num, show 164 + 153 = 317 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 165) (r := 152) (by norm_num) (by norm_num)
      (by rw [show 165 - 152 = 13 by norm_num, show 165 + 152 = 317 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 166) (r := 147) (by norm_num) (by norm_num)
      (by rw [show 166 - 147 = 19 by norm_num, show 166 + 147 = 313 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 167) (r := 164) (by norm_num) (by norm_num)
      (by rw [show 167 - 164 = 3 by norm_num, show 167 + 164 = 331 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 168) (r := 163) (by norm_num) (by norm_num)
      (by rw [show 168 - 163 = 5 by norm_num, show 168 + 163 = 331 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 169) (r := 162) (by norm_num) (by norm_num)
      (by rw [show 169 - 162 = 7 by norm_num, show 169 + 162 = 331 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 170) (r := 167) (by norm_num) (by norm_num)
      (by rw [show 170 - 167 = 3 by norm_num, show 170 + 167 = 337 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 171) (r := 166) (by norm_num) (by norm_num)
      (by rw [show 171 - 166 = 5 by norm_num, show 171 + 166 = 337 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 172) (r := 165) (by norm_num) (by norm_num)
      (by rw [show 172 - 165 = 7 by norm_num, show 172 + 165 = 337 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 173) (r := 144) (by norm_num) (by norm_num)
      (by rw [show 173 - 144 = 29 by norm_num, show 173 + 144 = 317 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 174) (r := 163) (by norm_num) (by norm_num)
      (by rw [show 174 - 163 = 11 by norm_num, show 174 + 163 = 337 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 175) (r := 172) (by norm_num) (by norm_num)
      (by rw [show 175 - 172 = 3 by norm_num, show 175 + 172 = 347 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 176) (r := 173) (by norm_num) (by norm_num)
      (by rw [show 176 - 173 = 3 by norm_num, show 176 + 173 = 349 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 177) (r := 172) (by norm_num) (by norm_num)
      (by rw [show 177 - 172 = 5 by norm_num, show 177 + 172 = 349 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 178) (r := 175) (by norm_num) (by norm_num)
      (by rw [show 178 - 175 = 3 by norm_num, show 178 + 175 = 353 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 179) (r := 174) (by norm_num) (by norm_num)
      (by rw [show 179 - 174 = 5 by norm_num, show 179 + 174 = 353 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 180) (r := 173) (by norm_num) (by norm_num)
      (by rw [show 180 - 173 = 7 by norm_num, show 180 + 173 = 353 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 181) (r := 178) (by norm_num) (by norm_num)
      (by rw [show 181 - 178 = 3 by norm_num, show 181 + 178 = 359 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 182) (r := 177) (by norm_num) (by norm_num)
      (by rw [show 182 - 177 = 5 by norm_num, show 182 + 177 = 359 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 183) (r := 176) (by norm_num) (by norm_num)
      (by rw [show 183 - 176 = 7 by norm_num, show 183 + 176 = 359 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 184) (r := 165) (by norm_num) (by norm_num)
      (by rw [show 184 - 165 = 19 by norm_num, show 184 + 165 = 349 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 185) (r := 182) (by norm_num) (by norm_num)
      (by rw [show 185 - 182 = 3 by norm_num, show 185 + 182 = 367 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 186) (r := 181) (by norm_num) (by norm_num)
      (by rw [show 186 - 181 = 5 by norm_num, show 186 + 181 = 367 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 187) (r := 180) (by norm_num) (by norm_num)
      (by rw [show 187 - 180 = 7 by norm_num, show 187 + 180 = 367 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 188) (r := 185) (by norm_num) (by norm_num)
      (by rw [show 188 - 185 = 3 by norm_num, show 188 + 185 = 373 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 189) (r := 184) (by norm_num) (by norm_num)
      (by rw [show 189 - 184 = 5 by norm_num, show 189 + 184 = 373 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 190) (r := 183) (by norm_num) (by norm_num)
      (by rw [show 190 - 183 = 7 by norm_num, show 190 + 183 = 373 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 191) (r := 188) (by norm_num) (by norm_num)
      (by rw [show 191 - 188 = 3 by norm_num, show 191 + 188 = 379 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 192) (r := 187) (by norm_num) (by norm_num)
      (by rw [show 192 - 187 = 5 by norm_num, show 192 + 187 = 379 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 193) (r := 190) (by norm_num) (by norm_num)
      (by rw [show 193 - 190 = 3 by norm_num, show 193 + 190 = 383 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 194) (r := 189) (by norm_num) (by norm_num)
      (by rw [show 194 - 189 = 5 by norm_num, show 194 + 189 = 383 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 195) (r := 188) (by norm_num) (by norm_num)
      (by rw [show 195 - 188 = 7 by norm_num, show 195 + 188 = 383 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 196) (r := 193) (by norm_num) (by norm_num)
      (by rw [show 196 - 193 = 3 by norm_num, show 196 + 193 = 389 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 197) (r := 192) (by norm_num) (by norm_num)
      (by rw [show 197 - 192 = 5 by norm_num, show 197 + 192 = 389 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 198) (r := 191) (by norm_num) (by norm_num)
      (by rw [show 198 - 191 = 7 by norm_num, show 198 + 191 = 389 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 199) (r := 180) (by norm_num) (by norm_num)
      (by rw [show 199 - 180 = 19 by norm_num, show 199 + 180 = 379 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 200) (r := 197) (by norm_num) (by norm_num)
      (by rw [show 200 - 197 = 3 by norm_num, show 200 + 197 = 397 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 201) (r := 196) (by norm_num) (by norm_num)
      (by rw [show 201 - 196 = 5 by norm_num, show 201 + 196 = 397 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 202) (r := 199) (by norm_num) (by norm_num)
      (by rw [show 202 - 199 = 3 by norm_num, show 202 + 199 = 401 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 203) (r := 198) (by norm_num) (by norm_num)
      (by rw [show 203 - 198 = 5 by norm_num, show 203 + 198 = 401 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])

lemma base_3 : ∀ n : ℕ, 203 < n → n ≤ 303 → OMA.S_oeis_a093489.a n ≠ 0 := by
  intro n hn hN
  interval_cases n
  · exact Aux.a_ne_zero_of_witness (n := 204) (r := 197) (by norm_num) (by norm_num)
      (by rw [show 204 - 197 = 7 by norm_num, show 204 + 197 = 401 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 205) (r := 192) (by norm_num) (by norm_num)
      (by rw [show 205 - 192 = 13 by norm_num, show 205 + 192 = 397 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 206) (r := 203) (by norm_num) (by norm_num)
      (by rw [show 206 - 203 = 3 by norm_num, show 206 + 203 = 409 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 207) (r := 202) (by norm_num) (by norm_num)
      (by rw [show 207 - 202 = 5 by norm_num, show 207 + 202 = 409 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 208) (r := 201) (by norm_num) (by norm_num)
      (by rw [show 208 - 201 = 7 by norm_num, show 208 + 201 = 409 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 209) (r := 192) (by norm_num) (by norm_num)
      (by rw [show 209 - 192 = 17 by norm_num, show 209 + 192 = 401 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 210) (r := 199) (by norm_num) (by norm_num)
      (by rw [show 210 - 199 = 11 by norm_num, show 210 + 199 = 409 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 211) (r := 208) (by norm_num) (by norm_num)
      (by rw [show 211 - 208 = 3 by norm_num, show 211 + 208 = 419 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 212) (r := 209) (by norm_num) (by norm_num)
      (by rw [show 212 - 209 = 3 by norm_num, show 212 + 209 = 421 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 213) (r := 208) (by norm_num) (by norm_num)
      (by rw [show 213 - 208 = 5 by norm_num, show 213 + 208 = 421 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 214) (r := 207) (by norm_num) (by norm_num)
      (by rw [show 214 - 207 = 7 by norm_num, show 214 + 207 = 421 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 215) (r := 204) (by norm_num) (by norm_num)
      (by rw [show 215 - 204 = 11 by norm_num, show 215 + 204 = 419 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 216) (r := 205) (by norm_num) (by norm_num)
      (by rw [show 216 - 205 = 11 by norm_num, show 216 + 205 = 421 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 217) (r := 214) (by norm_num) (by norm_num)
      (by rw [show 217 - 214 = 3 by norm_num, show 217 + 214 = 431 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 218) (r := 215) (by norm_num) (by norm_num)
      (by rw [show 218 - 215 = 3 by norm_num, show 218 + 215 = 433 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 219) (r := 214) (by norm_num) (by norm_num)
      (by rw [show 219 - 214 = 5 by norm_num, show 219 + 214 = 433 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 220) (r := 213) (by norm_num) (by norm_num)
      (by rw [show 220 - 213 = 7 by norm_num, show 220 + 213 = 433 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 221) (r := 218) (by norm_num) (by norm_num)
      (by rw [show 221 - 218 = 3 by norm_num, show 221 + 218 = 439 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 222) (r := 217) (by norm_num) (by norm_num)
      (by rw [show 222 - 217 = 5 by norm_num, show 222 + 217 = 439 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 223) (r := 220) (by norm_num) (by norm_num)
      (by rw [show 223 - 220 = 3 by norm_num, show 223 + 220 = 443 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 224) (r := 219) (by norm_num) (by norm_num)
      (by rw [show 224 - 219 = 5 by norm_num, show 224 + 219 = 443 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 225) (r := 218) (by norm_num) (by norm_num)
      (by rw [show 225 - 218 = 7 by norm_num, show 225 + 218 = 443 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 226) (r := 223) (by norm_num) (by norm_num)
      (by rw [show 226 - 223 = 3 by norm_num, show 226 + 223 = 449 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 227) (r := 222) (by norm_num) (by norm_num)
      (by rw [show 227 - 222 = 5 by norm_num, show 227 + 222 = 449 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 228) (r := 221) (by norm_num) (by norm_num)
      (by rw [show 228 - 221 = 7 by norm_num, show 228 + 221 = 449 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 229) (r := 210) (by norm_num) (by norm_num)
      (by rw [show 229 - 210 = 19 by norm_num, show 229 + 210 = 439 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 230) (r := 227) (by norm_num) (by norm_num)
      (by rw [show 230 - 227 = 3 by norm_num, show 230 + 227 = 457 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 231) (r := 226) (by norm_num) (by norm_num)
      (by rw [show 231 - 226 = 5 by norm_num, show 231 + 226 = 457 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 232) (r := 229) (by norm_num) (by norm_num)
      (by rw [show 232 - 229 = 3 by norm_num, show 232 + 229 = 461 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 233) (r := 230) (by norm_num) (by norm_num)
      (by rw [show 233 - 230 = 3 by norm_num, show 233 + 230 = 463 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 234) (r := 229) (by norm_num) (by norm_num)
      (by rw [show 234 - 229 = 5 by norm_num, show 234 + 229 = 463 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 235) (r := 232) (by norm_num) (by norm_num)
      (by rw [show 235 - 232 = 3 by norm_num, show 235 + 232 = 467 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 236) (r := 231) (by norm_num) (by norm_num)
      (by rw [show 236 - 231 = 5 by norm_num, show 236 + 231 = 467 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 237) (r := 230) (by norm_num) (by norm_num)
      (by rw [show 237 - 230 = 7 by norm_num, show 237 + 230 = 467 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 238) (r := 225) (by norm_num) (by norm_num)
      (by rw [show 238 - 225 = 13 by norm_num, show 238 + 225 = 463 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 239) (r := 228) (by norm_num) (by norm_num)
      (by rw [show 239 - 228 = 11 by norm_num, show 239 + 228 = 467 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 240) (r := 227) (by norm_num) (by norm_num)
      (by rw [show 240 - 227 = 13 by norm_num, show 240 + 227 = 467 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 241) (r := 238) (by norm_num) (by norm_num)
      (by rw [show 241 - 238 = 3 by norm_num, show 241 + 238 = 479 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 242) (r := 237) (by norm_num) (by norm_num)
      (by rw [show 242 - 237 = 5 by norm_num, show 242 + 237 = 479 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 243) (r := 236) (by norm_num) (by norm_num)
      (by rw [show 243 - 236 = 7 by norm_num, show 243 + 236 = 479 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 244) (r := 213) (by norm_num) (by norm_num)
      (by rw [show 244 - 213 = 31 by norm_num, show 244 + 213 = 457 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 245) (r := 242) (by norm_num) (by norm_num)
      (by rw [show 245 - 242 = 3 by norm_num, show 245 + 242 = 487 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 246) (r := 241) (by norm_num) (by norm_num)
      (by rw [show 246 - 241 = 5 by norm_num, show 246 + 241 = 487 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 247) (r := 244) (by norm_num) (by norm_num)
      (by rw [show 247 - 244 = 3 by norm_num, show 247 + 244 = 491 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 248) (r := 243) (by norm_num) (by norm_num)
      (by rw [show 248 - 243 = 5 by norm_num, show 248 + 243 = 491 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 249) (r := 242) (by norm_num) (by norm_num)
      (by rw [show 249 - 242 = 7 by norm_num, show 249 + 242 = 491 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 250) (r := 237) (by norm_num) (by norm_num)
      (by rw [show 250 - 237 = 13 by norm_num, show 250 + 237 = 487 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 251) (r := 248) (by norm_num) (by norm_num)
      (by rw [show 251 - 248 = 3 by norm_num, show 251 + 248 = 499 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 252) (r := 247) (by norm_num) (by norm_num)
      (by rw [show 252 - 247 = 5 by norm_num, show 252 + 247 = 499 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 253) (r := 250) (by norm_num) (by norm_num)
      (by rw [show 253 - 250 = 3 by norm_num, show 253 + 250 = 503 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 254) (r := 249) (by norm_num) (by norm_num)
      (by rw [show 254 - 249 = 5 by norm_num, show 254 + 249 = 503 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 255) (r := 248) (by norm_num) (by norm_num)
      (by rw [show 255 - 248 = 7 by norm_num, show 255 + 248 = 503 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 256) (r := 253) (by norm_num) (by norm_num)
      (by rw [show 256 - 253 = 3 by norm_num, show 256 + 253 = 509 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 257) (r := 252) (by norm_num) (by norm_num)
      (by rw [show 257 - 252 = 5 by norm_num, show 257 + 252 = 509 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 258) (r := 251) (by norm_num) (by norm_num)
      (by rw [show 258 - 251 = 7 by norm_num, show 258 + 251 = 509 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 259) (r := 240) (by norm_num) (by norm_num)
      (by rw [show 259 - 240 = 19 by norm_num, show 259 + 240 = 499 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 260) (r := 249) (by norm_num) (by norm_num)
      (by rw [show 260 - 249 = 11 by norm_num, show 260 + 249 = 509 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 261) (r := 248) (by norm_num) (by norm_num)
      (by rw [show 261 - 248 = 13 by norm_num, show 261 + 248 = 509 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 262) (r := 259) (by norm_num) (by norm_num)
      (by rw [show 262 - 259 = 3 by norm_num, show 262 + 259 = 521 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 263) (r := 260) (by norm_num) (by norm_num)
      (by rw [show 263 - 260 = 3 by norm_num, show 263 + 260 = 523 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 264) (r := 259) (by norm_num) (by norm_num)
      (by rw [show 264 - 259 = 5 by norm_num, show 264 + 259 = 523 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 265) (r := 258) (by norm_num) (by norm_num)
      (by rw [show 265 - 258 = 7 by norm_num, show 265 + 258 = 523 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 266) (r := 255) (by norm_num) (by norm_num)
      (by rw [show 266 - 255 = 11 by norm_num, show 266 + 255 = 521 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 267) (r := 256) (by norm_num) (by norm_num)
      (by rw [show 267 - 256 = 11 by norm_num, show 267 + 256 = 523 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 268) (r := 255) (by norm_num) (by norm_num)
      (by rw [show 268 - 255 = 13 by norm_num, show 268 + 255 = 523 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 269) (r := 252) (by norm_num) (by norm_num)
      (by rw [show 269 - 252 = 17 by norm_num, show 269 + 252 = 521 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 270) (r := 253) (by norm_num) (by norm_num)
      (by rw [show 270 - 253 = 17 by norm_num, show 270 + 253 = 523 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 271) (r := 252) (by norm_num) (by norm_num)
      (by rw [show 271 - 252 = 19 by norm_num, show 271 + 252 = 523 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 272) (r := 269) (by norm_num) (by norm_num)
      (by rw [show 272 - 269 = 3 by norm_num, show 272 + 269 = 541 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 273) (r := 268) (by norm_num) (by norm_num)
      (by rw [show 273 - 268 = 5 by norm_num, show 273 + 268 = 541 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 274) (r := 267) (by norm_num) (by norm_num)
      (by rw [show 274 - 267 = 7 by norm_num, show 274 + 267 = 541 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 275) (r := 272) (by norm_num) (by norm_num)
      (by rw [show 275 - 272 = 3 by norm_num, show 275 + 272 = 547 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 276) (r := 271) (by norm_num) (by norm_num)
      (by rw [show 276 - 271 = 5 by norm_num, show 276 + 271 = 547 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 277) (r := 270) (by norm_num) (by norm_num)
      (by rw [show 277 - 270 = 7 by norm_num, show 277 + 270 = 547 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 278) (r := 231) (by norm_num) (by norm_num)
      (by rw [show 278 - 231 = 47 by norm_num, show 278 + 231 = 509 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 279) (r := 268) (by norm_num) (by norm_num)
      (by rw [show 279 - 268 = 11 by norm_num, show 279 + 268 = 547 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 280) (r := 277) (by norm_num) (by norm_num)
      (by rw [show 280 - 277 = 3 by norm_num, show 280 + 277 = 557 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 281) (r := 276) (by norm_num) (by norm_num)
      (by rw [show 281 - 276 = 5 by norm_num, show 281 + 276 = 557 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 282) (r := 275) (by norm_num) (by norm_num)
      (by rw [show 282 - 275 = 7 by norm_num, show 282 + 275 = 557 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 283) (r := 280) (by norm_num) (by norm_num)
      (by rw [show 283 - 280 = 3 by norm_num, show 283 + 280 = 563 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 284) (r := 279) (by norm_num) (by norm_num)
      (by rw [show 284 - 279 = 5 by norm_num, show 284 + 279 = 563 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 285) (r := 278) (by norm_num) (by norm_num)
      (by rw [show 285 - 278 = 7 by norm_num, show 285 + 278 = 563 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 286) (r := 283) (by norm_num) (by norm_num)
      (by rw [show 286 - 283 = 3 by norm_num, show 286 + 283 = 569 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 287) (r := 284) (by norm_num) (by norm_num)
      (by rw [show 287 - 284 = 3 by norm_num, show 287 + 284 = 571 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 288) (r := 283) (by norm_num) (by norm_num)
      (by rw [show 288 - 283 = 5 by norm_num, show 288 + 283 = 571 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 289) (r := 282) (by norm_num) (by norm_num)
      (by rw [show 289 - 282 = 7 by norm_num, show 289 + 282 = 571 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 290) (r := 287) (by norm_num) (by norm_num)
      (by rw [show 290 - 287 = 3 by norm_num, show 290 + 287 = 577 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 291) (r := 286) (by norm_num) (by norm_num)
      (by rw [show 291 - 286 = 5 by norm_num, show 291 + 286 = 577 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 292) (r := 285) (by norm_num) (by norm_num)
      (by rw [show 292 - 285 = 7 by norm_num, show 292 + 285 = 577 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 293) (r := 276) (by norm_num) (by norm_num)
      (by rw [show 293 - 276 = 17 by norm_num, show 293 + 276 = 569 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 294) (r := 283) (by norm_num) (by norm_num)
      (by rw [show 294 - 283 = 11 by norm_num, show 294 + 283 = 577 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 295) (r := 292) (by norm_num) (by norm_num)
      (by rw [show 295 - 292 = 3 by norm_num, show 295 + 292 = 587 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 296) (r := 291) (by norm_num) (by norm_num)
      (by rw [show 296 - 291 = 5 by norm_num, show 296 + 291 = 587 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 297) (r := 290) (by norm_num) (by norm_num)
      (by rw [show 297 - 290 = 7 by norm_num, show 297 + 290 = 587 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 298) (r := 295) (by norm_num) (by norm_num)
      (by rw [show 298 - 295 = 3 by norm_num, show 298 + 295 = 593 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 299) (r := 294) (by norm_num) (by norm_num)
      (by rw [show 299 - 294 = 5 by norm_num, show 299 + 294 = 593 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 300) (r := 293) (by norm_num) (by norm_num)
      (by rw [show 300 - 293 = 7 by norm_num, show 300 + 293 = 593 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 301) (r := 298) (by norm_num) (by norm_num)
      (by rw [show 301 - 298 = 3 by norm_num, show 301 + 298 = 599 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 302) (r := 299) (by norm_num) (by norm_num)
      (by rw [show 302 - 299 = 3 by norm_num, show 302 + 299 = 601 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 303) (r := 298) (by norm_num) (by norm_num)
      (by rw [show 303 - 298 = 5 by norm_num, show 303 + 298 = 601 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])

lemma base_4 : ∀ n : ℕ, 303 < n → n ≤ 403 → OMA.S_oeis_a093489.a n ≠ 0 := by
  intro n hn hN
  interval_cases n
  · exact Aux.a_ne_zero_of_witness (n := 304) (r := 297) (by norm_num) (by norm_num)
      (by rw [show 304 - 297 = 7 by norm_num, show 304 + 297 = 601 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 305) (r := 302) (by norm_num) (by norm_num)
      (by rw [show 305 - 302 = 3 by norm_num, show 305 + 302 = 607 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 306) (r := 301) (by norm_num) (by norm_num)
      (by rw [show 306 - 301 = 5 by norm_num, show 306 + 301 = 607 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 307) (r := 300) (by norm_num) (by norm_num)
      (by rw [show 307 - 300 = 7 by norm_num, show 307 + 300 = 607 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 308) (r := 305) (by norm_num) (by norm_num)
      (by rw [show 308 - 305 = 3 by norm_num, show 308 + 305 = 613 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 309) (r := 304) (by norm_num) (by norm_num)
      (by rw [show 309 - 304 = 5 by norm_num, show 309 + 304 = 613 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 310) (r := 307) (by norm_num) (by norm_num)
      (by rw [show 310 - 307 = 3 by norm_num, show 310 + 307 = 617 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 311) (r := 308) (by norm_num) (by norm_num)
      (by rw [show 311 - 308 = 3 by norm_num, show 311 + 308 = 619 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 312) (r := 307) (by norm_num) (by norm_num)
      (by rw [show 312 - 307 = 5 by norm_num, show 312 + 307 = 619 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 313) (r := 306) (by norm_num) (by norm_num)
      (by rw [show 313 - 306 = 7 by norm_num, show 313 + 306 = 619 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 314) (r := 303) (by norm_num) (by norm_num)
      (by rw [show 314 - 303 = 11 by norm_num, show 314 + 303 = 617 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 315) (r := 304) (by norm_num) (by norm_num)
      (by rw [show 315 - 304 = 11 by norm_num, show 315 + 304 = 619 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 316) (r := 303) (by norm_num) (by norm_num)
      (by rw [show 316 - 303 = 13 by norm_num, show 316 + 303 = 619 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 317) (r := 314) (by norm_num) (by norm_num)
      (by rw [show 317 - 314 = 3 by norm_num, show 317 + 314 = 631 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 318) (r := 313) (by norm_num) (by norm_num)
      (by rw [show 318 - 313 = 5 by norm_num, show 318 + 313 = 631 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 319) (r := 312) (by norm_num) (by norm_num)
      (by rw [show 319 - 312 = 7 by norm_num, show 319 + 312 = 631 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 320) (r := 297) (by norm_num) (by norm_num)
      (by rw [show 320 - 297 = 23 by norm_num, show 320 + 297 = 617 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 321) (r := 310) (by norm_num) (by norm_num)
      (by rw [show 321 - 310 = 11 by norm_num, show 321 + 310 = 631 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 322) (r := 319) (by norm_num) (by norm_num)
      (by rw [show 322 - 319 = 3 by norm_num, show 322 + 319 = 641 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 323) (r := 320) (by norm_num) (by norm_num)
      (by rw [show 323 - 320 = 3 by norm_num, show 323 + 320 = 643 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 324) (r := 319) (by norm_num) (by norm_num)
      (by rw [show 324 - 319 = 5 by norm_num, show 324 + 319 = 643 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 325) (r := 322) (by norm_num) (by norm_num)
      (by rw [show 325 - 322 = 3 by norm_num, show 325 + 322 = 647 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 326) (r := 321) (by norm_num) (by norm_num)
      (by rw [show 326 - 321 = 5 by norm_num, show 326 + 321 = 647 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 327) (r := 320) (by norm_num) (by norm_num)
      (by rw [show 327 - 320 = 7 by norm_num, show 327 + 320 = 647 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 328) (r := 325) (by norm_num) (by norm_num)
      (by rw [show 328 - 325 = 3 by norm_num, show 328 + 325 = 653 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 329) (r := 324) (by norm_num) (by norm_num)
      (by rw [show 329 - 324 = 5 by norm_num, show 329 + 324 = 653 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 330) (r := 323) (by norm_num) (by norm_num)
      (by rw [show 330 - 323 = 7 by norm_num, show 330 + 323 = 653 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 331) (r := 328) (by norm_num) (by norm_num)
      (by rw [show 331 - 328 = 3 by norm_num, show 331 + 328 = 659 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 332) (r := 329) (by norm_num) (by norm_num)
      (by rw [show 332 - 329 = 3 by norm_num, show 332 + 329 = 661 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 333) (r := 328) (by norm_num) (by norm_num)
      (by rw [show 333 - 328 = 5 by norm_num, show 333 + 328 = 661 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 334) (r := 327) (by norm_num) (by norm_num)
      (by rw [show 334 - 327 = 7 by norm_num, show 334 + 327 = 661 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 335) (r := 324) (by norm_num) (by norm_num)
      (by rw [show 335 - 324 = 11 by norm_num, show 335 + 324 = 659 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 336) (r := 325) (by norm_num) (by norm_num)
      (by rw [show 336 - 325 = 11 by norm_num, show 336 + 325 = 661 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 337) (r := 324) (by norm_num) (by norm_num)
      (by rw [show 337 - 324 = 13 by norm_num, show 337 + 324 = 661 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 338) (r := 335) (by norm_num) (by norm_num)
      (by rw [show 338 - 335 = 3 by norm_num, show 338 + 335 = 673 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 339) (r := 334) (by norm_num) (by norm_num)
      (by rw [show 339 - 334 = 5 by norm_num, show 339 + 334 = 673 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 340) (r := 337) (by norm_num) (by norm_num)
      (by rw [show 340 - 337 = 3 by norm_num, show 340 + 337 = 677 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 341) (r := 336) (by norm_num) (by norm_num)
      (by rw [show 341 - 336 = 5 by norm_num, show 341 + 336 = 677 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 342) (r := 335) (by norm_num) (by norm_num)
      (by rw [show 342 - 335 = 7 by norm_num, show 342 + 335 = 677 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 343) (r := 340) (by norm_num) (by norm_num)
      (by rw [show 343 - 340 = 3 by norm_num, show 343 + 340 = 683 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 344) (r := 339) (by norm_num) (by norm_num)
      (by rw [show 344 - 339 = 5 by norm_num, show 344 + 339 = 683 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 345) (r := 338) (by norm_num) (by norm_num)
      (by rw [show 345 - 338 = 7 by norm_num, show 345 + 338 = 683 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 346) (r := 327) (by norm_num) (by norm_num)
      (by rw [show 346 - 327 = 19 by norm_num, show 346 + 327 = 673 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 347) (r := 344) (by norm_num) (by norm_num)
      (by rw [show 347 - 344 = 3 by norm_num, show 347 + 344 = 691 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 348) (r := 343) (by norm_num) (by norm_num)
      (by rw [show 348 - 343 = 5 by norm_num, show 348 + 343 = 691 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 349) (r := 342) (by norm_num) (by norm_num)
      (by rw [show 349 - 342 = 7 by norm_num, show 349 + 342 = 691 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 350) (r := 333) (by norm_num) (by norm_num)
      (by rw [show 350 - 333 = 17 by norm_num, show 350 + 333 = 683 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 351) (r := 340) (by norm_num) (by norm_num)
      (by rw [show 351 - 340 = 11 by norm_num, show 351 + 340 = 691 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 352) (r := 349) (by norm_num) (by norm_num)
      (by rw [show 352 - 349 = 3 by norm_num, show 352 + 349 = 701 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 353) (r := 348) (by norm_num) (by norm_num)
      (by rw [show 353 - 348 = 5 by norm_num, show 353 + 348 = 701 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 354) (r := 347) (by norm_num) (by norm_num)
      (by rw [show 354 - 347 = 7 by norm_num, show 354 + 347 = 701 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 355) (r := 336) (by norm_num) (by norm_num)
      (by rw [show 355 - 336 = 19 by norm_num, show 355 + 336 = 691 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 356) (r := 353) (by norm_num) (by norm_num)
      (by rw [show 356 - 353 = 3 by norm_num, show 356 + 353 = 709 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 357) (r := 352) (by norm_num) (by norm_num)
      (by rw [show 357 - 352 = 5 by norm_num, show 357 + 352 = 709 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 358) (r := 351) (by norm_num) (by norm_num)
      (by rw [show 358 - 351 = 7 by norm_num, show 358 + 351 = 709 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 359) (r := 342) (by norm_num) (by norm_num)
      (by rw [show 359 - 342 = 17 by norm_num, show 359 + 342 = 701 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 360) (r := 349) (by norm_num) (by norm_num)
      (by rw [show 360 - 349 = 11 by norm_num, show 360 + 349 = 709 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 361) (r := 358) (by norm_num) (by norm_num)
      (by rw [show 361 - 358 = 3 by norm_num, show 361 + 358 = 719 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 362) (r := 357) (by norm_num) (by norm_num)
      (by rw [show 362 - 357 = 5 by norm_num, show 362 + 357 = 719 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 363) (r := 356) (by norm_num) (by norm_num)
      (by rw [show 363 - 356 = 7 by norm_num, show 363 + 356 = 719 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 364) (r := 345) (by norm_num) (by norm_num)
      (by rw [show 364 - 345 = 19 by norm_num, show 364 + 345 = 709 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 365) (r := 362) (by norm_num) (by norm_num)
      (by rw [show 365 - 362 = 3 by norm_num, show 365 + 362 = 727 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 366) (r := 361) (by norm_num) (by norm_num)
      (by rw [show 366 - 361 = 5 by norm_num, show 366 + 361 = 727 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 367) (r := 360) (by norm_num) (by norm_num)
      (by rw [show 367 - 360 = 7 by norm_num, show 367 + 360 = 727 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 368) (r := 365) (by norm_num) (by norm_num)
      (by rw [show 368 - 365 = 3 by norm_num, show 368 + 365 = 733 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 369) (r := 364) (by norm_num) (by norm_num)
      (by rw [show 369 - 364 = 5 by norm_num, show 369 + 364 = 733 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 370) (r := 363) (by norm_num) (by norm_num)
      (by rw [show 370 - 363 = 7 by norm_num, show 370 + 363 = 733 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 371) (r := 368) (by norm_num) (by norm_num)
      (by rw [show 371 - 368 = 3 by norm_num, show 371 + 368 = 739 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 372) (r := 367) (by norm_num) (by norm_num)
      (by rw [show 372 - 367 = 5 by norm_num, show 372 + 367 = 739 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 373) (r := 370) (by norm_num) (by norm_num)
      (by rw [show 373 - 370 = 3 by norm_num, show 373 + 370 = 743 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 374) (r := 369) (by norm_num) (by norm_num)
      (by rw [show 374 - 369 = 5 by norm_num, show 374 + 369 = 743 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 375) (r := 368) (by norm_num) (by norm_num)
      (by rw [show 375 - 368 = 7 by norm_num, show 375 + 368 = 743 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 376) (r := 363) (by norm_num) (by norm_num)
      (by rw [show 376 - 363 = 13 by norm_num, show 376 + 363 = 739 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 377) (r := 374) (by norm_num) (by norm_num)
      (by rw [show 377 - 374 = 3 by norm_num, show 377 + 374 = 751 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 378) (r := 373) (by norm_num) (by norm_num)
      (by rw [show 378 - 373 = 5 by norm_num, show 378 + 373 = 751 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 379) (r := 372) (by norm_num) (by norm_num)
      (by rw [show 379 - 372 = 7 by norm_num, show 379 + 372 = 751 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 380) (r := 377) (by norm_num) (by norm_num)
      (by rw [show 380 - 377 = 3 by norm_num, show 380 + 377 = 757 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 381) (r := 376) (by norm_num) (by norm_num)
      (by rw [show 381 - 376 = 5 by norm_num, show 381 + 376 = 757 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 382) (r := 379) (by norm_num) (by norm_num)
      (by rw [show 382 - 379 = 3 by norm_num, show 382 + 379 = 761 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 383) (r := 378) (by norm_num) (by norm_num)
      (by rw [show 383 - 378 = 5 by norm_num, show 383 + 378 = 761 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 384) (r := 377) (by norm_num) (by norm_num)
      (by rw [show 384 - 377 = 7 by norm_num, show 384 + 377 = 761 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 385) (r := 372) (by norm_num) (by norm_num)
      (by rw [show 385 - 372 = 13 by norm_num, show 385 + 372 = 757 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 386) (r := 383) (by norm_num) (by norm_num)
      (by rw [show 386 - 383 = 3 by norm_num, show 386 + 383 = 769 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 387) (r := 382) (by norm_num) (by norm_num)
      (by rw [show 387 - 382 = 5 by norm_num, show 387 + 382 = 769 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 388) (r := 385) (by norm_num) (by norm_num)
      (by rw [show 388 - 385 = 3 by norm_num, show 388 + 385 = 773 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 389) (r := 384) (by norm_num) (by norm_num)
      (by rw [show 389 - 384 = 5 by norm_num, show 389 + 384 = 773 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 390) (r := 383) (by norm_num) (by norm_num)
      (by rw [show 390 - 383 = 7 by norm_num, show 390 + 383 = 773 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 391) (r := 378) (by norm_num) (by norm_num)
      (by rw [show 391 - 378 = 13 by norm_num, show 391 + 378 = 769 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 392) (r := 381) (by norm_num) (by norm_num)
      (by rw [show 392 - 381 = 11 by norm_num, show 392 + 381 = 773 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 393) (r := 380) (by norm_num) (by norm_num)
      (by rw [show 393 - 380 = 13 by norm_num, show 393 + 380 = 773 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 394) (r := 375) (by norm_num) (by norm_num)
      (by rw [show 394 - 375 = 19 by norm_num, show 394 + 375 = 769 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 395) (r := 392) (by norm_num) (by norm_num)
      (by rw [show 395 - 392 = 3 by norm_num, show 395 + 392 = 787 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 396) (r := 391) (by norm_num) (by norm_num)
      (by rw [show 396 - 391 = 5 by norm_num, show 396 + 391 = 787 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 397) (r := 390) (by norm_num) (by norm_num)
      (by rw [show 397 - 390 = 7 by norm_num, show 397 + 390 = 787 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 398) (r := 375) (by norm_num) (by norm_num)
      (by rw [show 398 - 375 = 23 by norm_num, show 398 + 375 = 773 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 399) (r := 388) (by norm_num) (by norm_num)
      (by rw [show 399 - 388 = 11 by norm_num, show 399 + 388 = 787 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 400) (r := 397) (by norm_num) (by norm_num)
      (by rw [show 400 - 397 = 3 by norm_num, show 400 + 397 = 797 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 401) (r := 396) (by norm_num) (by norm_num)
      (by rw [show 401 - 396 = 5 by norm_num, show 401 + 396 = 797 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 402) (r := 395) (by norm_num) (by norm_num)
      (by rw [show 402 - 395 = 7 by norm_num, show 402 + 395 = 797 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 403) (r := 384) (by norm_num) (by norm_num)
      (by rw [show 403 - 384 = 19 by norm_num, show 403 + 384 = 787 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])

lemma base_5 : ∀ n : ℕ, 403 < n → n ≤ 503 → OMA.S_oeis_a093489.a n ≠ 0 := by
  intro n hn hN
  interval_cases n
  · exact Aux.a_ne_zero_of_witness (n := 404) (r := 393) (by norm_num) (by norm_num)
      (by rw [show 404 - 393 = 11 by norm_num, show 404 + 393 = 797 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 405) (r := 392) (by norm_num) (by norm_num)
      (by rw [show 405 - 392 = 13 by norm_num, show 405 + 392 = 797 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 406) (r := 403) (by norm_num) (by norm_num)
      (by rw [show 406 - 403 = 3 by norm_num, show 406 + 403 = 809 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 407) (r := 404) (by norm_num) (by norm_num)
      (by rw [show 407 - 404 = 3 by norm_num, show 407 + 404 = 811 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 408) (r := 403) (by norm_num) (by norm_num)
      (by rw [show 408 - 403 = 5 by norm_num, show 408 + 403 = 811 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 409) (r := 402) (by norm_num) (by norm_num)
      (by rw [show 409 - 402 = 7 by norm_num, show 409 + 402 = 811 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 410) (r := 399) (by norm_num) (by norm_num)
      (by rw [show 410 - 399 = 11 by norm_num, show 410 + 399 = 809 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 411) (r := 400) (by norm_num) (by norm_num)
      (by rw [show 411 - 400 = 11 by norm_num, show 411 + 400 = 811 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 412) (r := 409) (by norm_num) (by norm_num)
      (by rw [show 412 - 409 = 3 by norm_num, show 412 + 409 = 821 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 413) (r := 410) (by norm_num) (by norm_num)
      (by rw [show 413 - 410 = 3 by norm_num, show 413 + 410 = 823 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 414) (r := 409) (by norm_num) (by norm_num)
      (by rw [show 414 - 409 = 5 by norm_num, show 414 + 409 = 823 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 415) (r := 412) (by norm_num) (by norm_num)
      (by rw [show 415 - 412 = 3 by norm_num, show 415 + 412 = 827 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 416) (r := 413) (by norm_num) (by norm_num)
      (by rw [show 416 - 413 = 3 by norm_num, show 416 + 413 = 829 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 417) (r := 412) (by norm_num) (by norm_num)
      (by rw [show 417 - 412 = 5 by norm_num, show 417 + 412 = 829 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 418) (r := 411) (by norm_num) (by norm_num)
      (by rw [show 418 - 411 = 7 by norm_num, show 418 + 411 = 829 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 419) (r := 408) (by norm_num) (by norm_num)
      (by rw [show 419 - 408 = 11 by norm_num, show 419 + 408 = 827 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 420) (r := 409) (by norm_num) (by norm_num)
      (by rw [show 420 - 409 = 11 by norm_num, show 420 + 409 = 829 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 421) (r := 418) (by norm_num) (by norm_num)
      (by rw [show 421 - 418 = 3 by norm_num, show 421 + 418 = 839 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 422) (r := 417) (by norm_num) (by norm_num)
      (by rw [show 422 - 417 = 5 by norm_num, show 422 + 417 = 839 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 423) (r := 416) (by norm_num) (by norm_num)
      (by rw [show 423 - 416 = 7 by norm_num, show 423 + 416 = 839 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 424) (r := 405) (by norm_num) (by norm_num)
      (by rw [show 424 - 405 = 19 by norm_num, show 424 + 405 = 829 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 425) (r := 414) (by norm_num) (by norm_num)
      (by rw [show 425 - 414 = 11 by norm_num, show 425 + 414 = 839 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 426) (r := 413) (by norm_num) (by norm_num)
      (by rw [show 426 - 413 = 13 by norm_num, show 426 + 413 = 839 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 427) (r := 396) (by norm_num) (by norm_num)
      (by rw [show 427 - 396 = 31 by norm_num, show 427 + 396 = 823 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 428) (r := 425) (by norm_num) (by norm_num)
      (by rw [show 428 - 425 = 3 by norm_num, show 428 + 425 = 853 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 429) (r := 424) (by norm_num) (by norm_num)
      (by rw [show 429 - 424 = 5 by norm_num, show 429 + 424 = 853 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 430) (r := 427) (by norm_num) (by norm_num)
      (by rw [show 430 - 427 = 3 by norm_num, show 430 + 427 = 857 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 431) (r := 428) (by norm_num) (by norm_num)
      (by rw [show 431 - 428 = 3 by norm_num, show 431 + 428 = 859 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 432) (r := 427) (by norm_num) (by norm_num)
      (by rw [show 432 - 427 = 5 by norm_num, show 432 + 427 = 859 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 433) (r := 430) (by norm_num) (by norm_num)
      (by rw [show 433 - 430 = 3 by norm_num, show 433 + 430 = 863 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 434) (r := 429) (by norm_num) (by norm_num)
      (by rw [show 434 - 429 = 5 by norm_num, show 434 + 429 = 863 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 435) (r := 428) (by norm_num) (by norm_num)
      (by rw [show 435 - 428 = 7 by norm_num, show 435 + 428 = 863 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 436) (r := 423) (by norm_num) (by norm_num)
      (by rw [show 436 - 423 = 13 by norm_num, show 436 + 423 = 859 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 437) (r := 426) (by norm_num) (by norm_num)
      (by rw [show 437 - 426 = 11 by norm_num, show 437 + 426 = 863 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 438) (r := 425) (by norm_num) (by norm_num)
      (by rw [show 438 - 425 = 13 by norm_num, show 438 + 425 = 863 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 439) (r := 420) (by norm_num) (by norm_num)
      (by rw [show 439 - 420 = 19 by norm_num, show 439 + 420 = 859 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 440) (r := 437) (by norm_num) (by norm_num)
      (by rw [show 440 - 437 = 3 by norm_num, show 440 + 437 = 877 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 441) (r := 436) (by norm_num) (by norm_num)
      (by rw [show 441 - 436 = 5 by norm_num, show 441 + 436 = 877 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 442) (r := 439) (by norm_num) (by norm_num)
      (by rw [show 442 - 439 = 3 by norm_num, show 442 + 439 = 881 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 443) (r := 440) (by norm_num) (by norm_num)
      (by rw [show 443 - 440 = 3 by norm_num, show 443 + 440 = 883 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 444) (r := 439) (by norm_num) (by norm_num)
      (by rw [show 444 - 439 = 5 by norm_num, show 444 + 439 = 883 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 445) (r := 442) (by norm_num) (by norm_num)
      (by rw [show 445 - 442 = 3 by norm_num, show 445 + 442 = 887 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 446) (r := 441) (by norm_num) (by norm_num)
      (by rw [show 446 - 441 = 5 by norm_num, show 446 + 441 = 887 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 447) (r := 440) (by norm_num) (by norm_num)
      (by rw [show 447 - 440 = 7 by norm_num, show 447 + 440 = 887 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 448) (r := 435) (by norm_num) (by norm_num)
      (by rw [show 448 - 435 = 13 by norm_num, show 448 + 435 = 883 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 449) (r := 438) (by norm_num) (by norm_num)
      (by rw [show 449 - 438 = 11 by norm_num, show 449 + 438 = 887 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 450) (r := 437) (by norm_num) (by norm_num)
      (by rw [show 450 - 437 = 13 by norm_num, show 450 + 437 = 887 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 451) (r := 432) (by norm_num) (by norm_num)
      (by rw [show 451 - 432 = 19 by norm_num, show 451 + 432 = 883 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 452) (r := 435) (by norm_num) (by norm_num)
      (by rw [show 452 - 435 = 17 by norm_num, show 452 + 435 = 887 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 453) (r := 434) (by norm_num) (by norm_num)
      (by rw [show 453 - 434 = 19 by norm_num, show 453 + 434 = 887 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 454) (r := 423) (by norm_num) (by norm_num)
      (by rw [show 454 - 423 = 31 by norm_num, show 454 + 423 = 877 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 455) (r := 452) (by norm_num) (by norm_num)
      (by rw [show 455 - 452 = 3 by norm_num, show 455 + 452 = 907 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 456) (r := 451) (by norm_num) (by norm_num)
      (by rw [show 456 - 451 = 5 by norm_num, show 456 + 451 = 907 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 457) (r := 454) (by norm_num) (by norm_num)
      (by rw [show 457 - 454 = 3 by norm_num, show 457 + 454 = 911 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 458) (r := 453) (by norm_num) (by norm_num)
      (by rw [show 458 - 453 = 5 by norm_num, show 458 + 453 = 911 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 459) (r := 452) (by norm_num) (by norm_num)
      (by rw [show 459 - 452 = 7 by norm_num, show 459 + 452 = 911 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 460) (r := 447) (by norm_num) (by norm_num)
      (by rw [show 460 - 447 = 13 by norm_num, show 460 + 447 = 907 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 461) (r := 458) (by norm_num) (by norm_num)
      (by rw [show 461 - 458 = 3 by norm_num, show 461 + 458 = 919 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 462) (r := 457) (by norm_num) (by norm_num)
      (by rw [show 462 - 457 = 5 by norm_num, show 462 + 457 = 919 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 463) (r := 456) (by norm_num) (by norm_num)
      (by rw [show 463 - 456 = 7 by norm_num, show 463 + 456 = 919 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 464) (r := 447) (by norm_num) (by norm_num)
      (by rw [show 464 - 447 = 17 by norm_num, show 464 + 447 = 911 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 465) (r := 454) (by norm_num) (by norm_num)
      (by rw [show 465 - 454 = 11 by norm_num, show 465 + 454 = 919 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 466) (r := 463) (by norm_num) (by norm_num)
      (by rw [show 466 - 463 = 3 by norm_num, show 466 + 463 = 929 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 467) (r := 462) (by norm_num) (by norm_num)
      (by rw [show 467 - 462 = 5 by norm_num, show 467 + 462 = 929 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 468) (r := 461) (by norm_num) (by norm_num)
      (by rw [show 468 - 461 = 7 by norm_num, show 468 + 461 = 929 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 469) (r := 450) (by norm_num) (by norm_num)
      (by rw [show 469 - 450 = 19 by norm_num, show 469 + 450 = 919 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 470) (r := 467) (by norm_num) (by norm_num)
      (by rw [show 470 - 467 = 3 by norm_num, show 470 + 467 = 937 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 471) (r := 466) (by norm_num) (by norm_num)
      (by rw [show 471 - 466 = 5 by norm_num, show 471 + 466 = 937 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 472) (r := 469) (by norm_num) (by norm_num)
      (by rw [show 472 - 469 = 3 by norm_num, show 472 + 469 = 941 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 473) (r := 468) (by norm_num) (by norm_num)
      (by rw [show 473 - 468 = 5 by norm_num, show 473 + 468 = 941 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 474) (r := 467) (by norm_num) (by norm_num)
      (by rw [show 474 - 467 = 7 by norm_num, show 474 + 467 = 941 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 475) (r := 472) (by norm_num) (by norm_num)
      (by rw [show 475 - 472 = 3 by norm_num, show 475 + 472 = 947 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 476) (r := 471) (by norm_num) (by norm_num)
      (by rw [show 476 - 471 = 5 by norm_num, show 476 + 471 = 947 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 477) (r := 470) (by norm_num) (by norm_num)
      (by rw [show 477 - 470 = 7 by norm_num, show 477 + 470 = 947 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 478) (r := 475) (by norm_num) (by norm_num)
      (by rw [show 478 - 475 = 3 by norm_num, show 478 + 475 = 953 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 479) (r := 474) (by norm_num) (by norm_num)
      (by rw [show 479 - 474 = 5 by norm_num, show 479 + 474 = 953 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 480) (r := 473) (by norm_num) (by norm_num)
      (by rw [show 480 - 473 = 7 by norm_num, show 480 + 473 = 953 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 481) (r := 438) (by norm_num) (by norm_num)
      (by rw [show 481 - 438 = 43 by norm_num, show 481 + 438 = 919 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 482) (r := 471) (by norm_num) (by norm_num)
      (by rw [show 482 - 471 = 11 by norm_num, show 482 + 471 = 953 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 483) (r := 470) (by norm_num) (by norm_num)
      (by rw [show 483 - 470 = 13 by norm_num, show 483 + 470 = 953 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 484) (r := 453) (by norm_num) (by norm_num)
      (by rw [show 484 - 453 = 31 by norm_num, show 484 + 453 = 937 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 485) (r := 482) (by norm_num) (by norm_num)
      (by rw [show 485 - 482 = 3 by norm_num, show 485 + 482 = 967 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 486) (r := 481) (by norm_num) (by norm_num)
      (by rw [show 486 - 481 = 5 by norm_num, show 486 + 481 = 967 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 487) (r := 484) (by norm_num) (by norm_num)
      (by rw [show 487 - 484 = 3 by norm_num, show 487 + 484 = 971 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 488) (r := 483) (by norm_num) (by norm_num)
      (by rw [show 488 - 483 = 5 by norm_num, show 488 + 483 = 971 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 489) (r := 482) (by norm_num) (by norm_num)
      (by rw [show 489 - 482 = 7 by norm_num, show 489 + 482 = 971 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 490) (r := 487) (by norm_num) (by norm_num)
      (by rw [show 490 - 487 = 3 by norm_num, show 490 + 487 = 977 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 491) (r := 486) (by norm_num) (by norm_num)
      (by rw [show 491 - 486 = 5 by norm_num, show 491 + 486 = 977 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 492) (r := 485) (by norm_num) (by norm_num)
      (by rw [show 492 - 485 = 7 by norm_num, show 492 + 485 = 977 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 493) (r := 490) (by norm_num) (by norm_num)
      (by rw [show 493 - 490 = 3 by norm_num, show 493 + 490 = 983 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 494) (r := 489) (by norm_num) (by norm_num)
      (by rw [show 494 - 489 = 5 by norm_num, show 494 + 489 = 983 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 495) (r := 488) (by norm_num) (by norm_num)
      (by rw [show 495 - 488 = 7 by norm_num, show 495 + 488 = 983 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 496) (r := 423) (by norm_num) (by norm_num)
      (by rw [show 496 - 423 = 73 by norm_num, show 496 + 423 = 919 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 497) (r := 494) (by norm_num) (by norm_num)
      (by rw [show 497 - 494 = 3 by norm_num, show 497 + 494 = 991 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 498) (r := 493) (by norm_num) (by norm_num)
      (by rw [show 498 - 493 = 5 by norm_num, show 498 + 493 = 991 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 499) (r := 492) (by norm_num) (by norm_num)
      (by rw [show 499 - 492 = 7 by norm_num, show 499 + 492 = 991 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 500) (r := 497) (by norm_num) (by norm_num)
      (by rw [show 500 - 497 = 3 by norm_num, show 500 + 497 = 997 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 501) (r := 496) (by norm_num) (by norm_num)
      (by rw [show 501 - 496 = 5 by norm_num, show 501 + 496 = 997 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 502) (r := 495) (by norm_num) (by norm_num)
      (by rw [show 502 - 495 = 7 by norm_num, show 502 + 495 = 997 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 503) (r := 480) (by norm_num) (by norm_num)
      (by rw [show 503 - 480 = 23 by norm_num, show 503 + 480 = 983 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])

lemma base_6 : ∀ n : ℕ, 503 < n → n ≤ 603 → OMA.S_oeis_a093489.a n ≠ 0 := by
  intro n hn hN
  interval_cases n
  · exact Aux.a_ne_zero_of_witness (n := 504) (r := 493) (by norm_num) (by norm_num)
      (by rw [show 504 - 493 = 11 by norm_num, show 504 + 493 = 997 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 505) (r := 492) (by norm_num) (by norm_num)
      (by rw [show 505 - 492 = 13 by norm_num, show 505 + 492 = 997 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 506) (r := 503) (by norm_num) (by norm_num)
      (by rw [show 506 - 503 = 3 by norm_num, show 506 + 503 = 1009 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 507) (r := 502) (by norm_num) (by norm_num)
      (by rw [show 507 - 502 = 5 by norm_num, show 507 + 502 = 1009 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 508) (r := 505) (by norm_num) (by norm_num)
      (by rw [show 508 - 505 = 3 by norm_num, show 508 + 505 = 1013 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 509) (r := 504) (by norm_num) (by norm_num)
      (by rw [show 509 - 504 = 5 by norm_num, show 509 + 504 = 1013 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 510) (r := 503) (by norm_num) (by norm_num)
      (by rw [show 510 - 503 = 7 by norm_num, show 510 + 503 = 1013 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 511) (r := 508) (by norm_num) (by norm_num)
      (by rw [show 511 - 508 = 3 by norm_num, show 511 + 508 = 1019 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 512) (r := 509) (by norm_num) (by norm_num)
      (by rw [show 512 - 509 = 3 by norm_num, show 512 + 509 = 1021 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 513) (r := 508) (by norm_num) (by norm_num)
      (by rw [show 513 - 508 = 5 by norm_num, show 513 + 508 = 1021 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 514) (r := 507) (by norm_num) (by norm_num)
      (by rw [show 514 - 507 = 7 by norm_num, show 514 + 507 = 1021 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 515) (r := 504) (by norm_num) (by norm_num)
      (by rw [show 515 - 504 = 11 by norm_num, show 515 + 504 = 1019 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 516) (r := 505) (by norm_num) (by norm_num)
      (by rw [show 516 - 505 = 11 by norm_num, show 516 + 505 = 1021 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 517) (r := 514) (by norm_num) (by norm_num)
      (by rw [show 517 - 514 = 3 by norm_num, show 517 + 514 = 1031 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 518) (r := 515) (by norm_num) (by norm_num)
      (by rw [show 518 - 515 = 3 by norm_num, show 518 + 515 = 1033 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 519) (r := 514) (by norm_num) (by norm_num)
      (by rw [show 519 - 514 = 5 by norm_num, show 519 + 514 = 1033 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 520) (r := 513) (by norm_num) (by norm_num)
      (by rw [show 520 - 513 = 7 by norm_num, show 520 + 513 = 1033 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 521) (r := 518) (by norm_num) (by norm_num)
      (by rw [show 521 - 518 = 3 by norm_num, show 521 + 518 = 1039 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 522) (r := 517) (by norm_num) (by norm_num)
      (by rw [show 522 - 517 = 5 by norm_num, show 522 + 517 = 1039 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 523) (r := 516) (by norm_num) (by norm_num)
      (by rw [show 523 - 516 = 7 by norm_num, show 523 + 516 = 1039 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 524) (r := 507) (by norm_num) (by norm_num)
      (by rw [show 524 - 507 = 17 by norm_num, show 524 + 507 = 1031 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 525) (r := 514) (by norm_num) (by norm_num)
      (by rw [show 525 - 514 = 11 by norm_num, show 525 + 514 = 1039 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 526) (r := 523) (by norm_num) (by norm_num)
      (by rw [show 526 - 523 = 3 by norm_num, show 526 + 523 = 1049 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 527) (r := 524) (by norm_num) (by norm_num)
      (by rw [show 527 - 524 = 3 by norm_num, show 527 + 524 = 1051 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 528) (r := 523) (by norm_num) (by norm_num)
      (by rw [show 528 - 523 = 5 by norm_num, show 528 + 523 = 1051 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 529) (r := 522) (by norm_num) (by norm_num)
      (by rw [show 529 - 522 = 7 by norm_num, show 529 + 522 = 1051 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 530) (r := 519) (by norm_num) (by norm_num)
      (by rw [show 530 - 519 = 11 by norm_num, show 530 + 519 = 1049 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 531) (r := 520) (by norm_num) (by norm_num)
      (by rw [show 531 - 520 = 11 by norm_num, show 531 + 520 = 1051 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 532) (r := 529) (by norm_num) (by norm_num)
      (by rw [show 532 - 529 = 3 by norm_num, show 532 + 529 = 1061 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 533) (r := 530) (by norm_num) (by norm_num)
      (by rw [show 533 - 530 = 3 by norm_num, show 533 + 530 = 1063 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 534) (r := 529) (by norm_num) (by norm_num)
      (by rw [show 534 - 529 = 5 by norm_num, show 534 + 529 = 1063 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 535) (r := 528) (by norm_num) (by norm_num)
      (by rw [show 535 - 528 = 7 by norm_num, show 535 + 528 = 1063 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 536) (r := 533) (by norm_num) (by norm_num)
      (by rw [show 536 - 533 = 3 by norm_num, show 536 + 533 = 1069 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 537) (r := 532) (by norm_num) (by norm_num)
      (by rw [show 537 - 532 = 5 by norm_num, show 537 + 532 = 1069 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 538) (r := 531) (by norm_num) (by norm_num)
      (by rw [show 538 - 531 = 7 by norm_num, show 538 + 531 = 1069 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 539) (r := 522) (by norm_num) (by norm_num)
      (by rw [show 539 - 522 = 17 by norm_num, show 539 + 522 = 1061 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 540) (r := 529) (by norm_num) (by norm_num)
      (by rw [show 540 - 529 = 11 by norm_num, show 540 + 529 = 1069 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 541) (r := 528) (by norm_num) (by norm_num)
      (by rw [show 541 - 528 = 13 by norm_num, show 541 + 528 = 1069 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 542) (r := 519) (by norm_num) (by norm_num)
      (by rw [show 542 - 519 = 23 by norm_num, show 542 + 519 = 1061 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 543) (r := 526) (by norm_num) (by norm_num)
      (by rw [show 543 - 526 = 17 by norm_num, show 543 + 526 = 1069 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 544) (r := 525) (by norm_num) (by norm_num)
      (by rw [show 544 - 525 = 19 by norm_num, show 544 + 525 = 1069 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 545) (r := 542) (by norm_num) (by norm_num)
      (by rw [show 545 - 542 = 3 by norm_num, show 545 + 542 = 1087 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 546) (r := 541) (by norm_num) (by norm_num)
      (by rw [show 546 - 541 = 5 by norm_num, show 546 + 541 = 1087 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 547) (r := 544) (by norm_num) (by norm_num)
      (by rw [show 547 - 544 = 3 by norm_num, show 547 + 544 = 1091 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 548) (r := 545) (by norm_num) (by norm_num)
      (by rw [show 548 - 545 = 3 by norm_num, show 548 + 545 = 1093 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 549) (r := 544) (by norm_num) (by norm_num)
      (by rw [show 549 - 544 = 5 by norm_num, show 549 + 544 = 1093 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 550) (r := 547) (by norm_num) (by norm_num)
      (by rw [show 550 - 547 = 3 by norm_num, show 550 + 547 = 1097 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 551) (r := 546) (by norm_num) (by norm_num)
      (by rw [show 551 - 546 = 5 by norm_num, show 551 + 546 = 1097 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 552) (r := 545) (by norm_num) (by norm_num)
      (by rw [show 552 - 545 = 7 by norm_num, show 552 + 545 = 1097 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 553) (r := 550) (by norm_num) (by norm_num)
      (by rw [show 553 - 550 = 3 by norm_num, show 553 + 550 = 1103 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 554) (r := 549) (by norm_num) (by norm_num)
      (by rw [show 554 - 549 = 5 by norm_num, show 554 + 549 = 1103 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 555) (r := 548) (by norm_num) (by norm_num)
      (by rw [show 555 - 548 = 7 by norm_num, show 555 + 548 = 1103 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 556) (r := 553) (by norm_num) (by norm_num)
      (by rw [show 556 - 553 = 3 by norm_num, show 556 + 553 = 1109 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 557) (r := 552) (by norm_num) (by norm_num)
      (by rw [show 557 - 552 = 5 by norm_num, show 557 + 552 = 1109 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 558) (r := 551) (by norm_num) (by norm_num)
      (by rw [show 558 - 551 = 7 by norm_num, show 558 + 551 = 1109 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 559) (r := 528) (by norm_num) (by norm_num)
      (by rw [show 559 - 528 = 31 by norm_num, show 559 + 528 = 1087 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 560) (r := 557) (by norm_num) (by norm_num)
      (by rw [show 560 - 557 = 3 by norm_num, show 560 + 557 = 1117 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 561) (r := 556) (by norm_num) (by norm_num)
      (by rw [show 561 - 556 = 5 by norm_num, show 561 + 556 = 1117 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 562) (r := 555) (by norm_num) (by norm_num)
      (by rw [show 562 - 555 = 7 by norm_num, show 562 + 555 = 1117 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 563) (r := 560) (by norm_num) (by norm_num)
      (by rw [show 563 - 560 = 3 by norm_num, show 563 + 560 = 1123 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 564) (r := 559) (by norm_num) (by norm_num)
      (by rw [show 564 - 559 = 5 by norm_num, show 564 + 559 = 1123 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 565) (r := 558) (by norm_num) (by norm_num)
      (by rw [show 565 - 558 = 7 by norm_num, show 565 + 558 = 1123 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 566) (r := 563) (by norm_num) (by norm_num)
      (by rw [show 566 - 563 = 3 by norm_num, show 566 + 563 = 1129 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 567) (r := 562) (by norm_num) (by norm_num)
      (by rw [show 567 - 562 = 5 by norm_num, show 567 + 562 = 1129 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 568) (r := 561) (by norm_num) (by norm_num)
      (by rw [show 568 - 561 = 7 by norm_num, show 568 + 561 = 1129 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 569) (r := 540) (by norm_num) (by norm_num)
      (by rw [show 569 - 540 = 29 by norm_num, show 569 + 540 = 1109 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 570) (r := 559) (by norm_num) (by norm_num)
      (by rw [show 570 - 559 = 11 by norm_num, show 570 + 559 = 1129 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 571) (r := 558) (by norm_num) (by norm_num)
      (by rw [show 571 - 558 = 13 by norm_num, show 571 + 558 = 1129 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 572) (r := 531) (by norm_num) (by norm_num)
      (by rw [show 572 - 531 = 41 by norm_num, show 572 + 531 = 1103 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 573) (r := 556) (by norm_num) (by norm_num)
      (by rw [show 573 - 556 = 17 by norm_num, show 573 + 556 = 1129 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 574) (r := 555) (by norm_num) (by norm_num)
      (by rw [show 574 - 555 = 19 by norm_num, show 574 + 555 = 1129 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 575) (r := 534) (by norm_num) (by norm_num)
      (by rw [show 575 - 534 = 41 by norm_num, show 575 + 534 = 1109 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 576) (r := 553) (by norm_num) (by norm_num)
      (by rw [show 576 - 553 = 23 by norm_num, show 576 + 553 = 1129 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 577) (r := 574) (by norm_num) (by norm_num)
      (by rw [show 577 - 574 = 3 by norm_num, show 577 + 574 = 1151 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 578) (r := 575) (by norm_num) (by norm_num)
      (by rw [show 578 - 575 = 3 by norm_num, show 578 + 575 = 1153 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 579) (r := 574) (by norm_num) (by norm_num)
      (by rw [show 579 - 574 = 5 by norm_num, show 579 + 574 = 1153 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 580) (r := 573) (by norm_num) (by norm_num)
      (by rw [show 580 - 573 = 7 by norm_num, show 580 + 573 = 1153 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 581) (r := 570) (by norm_num) (by norm_num)
      (by rw [show 581 - 570 = 11 by norm_num, show 581 + 570 = 1151 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 582) (r := 571) (by norm_num) (by norm_num)
      (by rw [show 582 - 571 = 11 by norm_num, show 582 + 571 = 1153 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 583) (r := 580) (by norm_num) (by norm_num)
      (by rw [show 583 - 580 = 3 by norm_num, show 583 + 580 = 1163 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 584) (r := 579) (by norm_num) (by norm_num)
      (by rw [show 584 - 579 = 5 by norm_num, show 584 + 579 = 1163 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 585) (r := 578) (by norm_num) (by norm_num)
      (by rw [show 585 - 578 = 7 by norm_num, show 585 + 578 = 1163 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 586) (r := 567) (by norm_num) (by norm_num)
      (by rw [show 586 - 567 = 19 by norm_num, show 586 + 567 = 1153 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 587) (r := 584) (by norm_num) (by norm_num)
      (by rw [show 587 - 584 = 3 by norm_num, show 587 + 584 = 1171 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 588) (r := 583) (by norm_num) (by norm_num)
      (by rw [show 588 - 583 = 5 by norm_num, show 588 + 583 = 1171 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 589) (r := 582) (by norm_num) (by norm_num)
      (by rw [show 589 - 582 = 7 by norm_num, show 589 + 582 = 1171 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 590) (r := 573) (by norm_num) (by norm_num)
      (by rw [show 590 - 573 = 17 by norm_num, show 590 + 573 = 1163 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 591) (r := 580) (by norm_num) (by norm_num)
      (by rw [show 591 - 580 = 11 by norm_num, show 591 + 580 = 1171 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 592) (r := 589) (by norm_num) (by norm_num)
      (by rw [show 592 - 589 = 3 by norm_num, show 592 + 589 = 1181 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 593) (r := 588) (by norm_num) (by norm_num)
      (by rw [show 593 - 588 = 5 by norm_num, show 593 + 588 = 1181 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 594) (r := 587) (by norm_num) (by norm_num)
      (by rw [show 594 - 587 = 7 by norm_num, show 594 + 587 = 1181 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 595) (r := 592) (by norm_num) (by norm_num)
      (by rw [show 595 - 592 = 3 by norm_num, show 595 + 592 = 1187 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 596) (r := 591) (by norm_num) (by norm_num)
      (by rw [show 596 - 591 = 5 by norm_num, show 596 + 591 = 1187 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 597) (r := 590) (by norm_num) (by norm_num)
      (by rw [show 597 - 590 = 7 by norm_num, show 597 + 590 = 1187 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 598) (r := 595) (by norm_num) (by norm_num)
      (by rw [show 598 - 595 = 3 by norm_num, show 598 + 595 = 1193 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 599) (r := 594) (by norm_num) (by norm_num)
      (by rw [show 599 - 594 = 5 by norm_num, show 599 + 594 = 1193 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 600) (r := 593) (by norm_num) (by norm_num)
      (by rw [show 600 - 593 = 7 by norm_num, show 600 + 593 = 1193 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 601) (r := 570) (by norm_num) (by norm_num)
      (by rw [show 601 - 570 = 31 by norm_num, show 601 + 570 = 1171 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 602) (r := 599) (by norm_num) (by norm_num)
      (by rw [show 602 - 599 = 3 by norm_num, show 602 + 599 = 1201 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 603) (r := 598) (by norm_num) (by norm_num)
      (by rw [show 603 - 598 = 5 by norm_num, show 603 + 598 = 1201 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])

lemma base_7 : ∀ n : ℕ, 603 < n → n ≤ 703 → OMA.S_oeis_a093489.a n ≠ 0 := by
  intro n hn hN
  interval_cases n
  · exact Aux.a_ne_zero_of_witness (n := 604) (r := 597) (by norm_num) (by norm_num)
      (by rw [show 604 - 597 = 7 by norm_num, show 604 + 597 = 1201 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 605) (r := 588) (by norm_num) (by norm_num)
      (by rw [show 605 - 588 = 17 by norm_num, show 605 + 588 = 1193 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 606) (r := 595) (by norm_num) (by norm_num)
      (by rw [show 606 - 595 = 11 by norm_num, show 606 + 595 = 1201 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 607) (r := 594) (by norm_num) (by norm_num)
      (by rw [show 607 - 594 = 13 by norm_num, show 607 + 594 = 1201 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 608) (r := 605) (by norm_num) (by norm_num)
      (by rw [show 608 - 605 = 3 by norm_num, show 608 + 605 = 1213 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 609) (r := 604) (by norm_num) (by norm_num)
      (by rw [show 609 - 604 = 5 by norm_num, show 609 + 604 = 1213 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 610) (r := 607) (by norm_num) (by norm_num)
      (by rw [show 610 - 607 = 3 by norm_num, show 610 + 607 = 1217 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 611) (r := 606) (by norm_num) (by norm_num)
      (by rw [show 611 - 606 = 5 by norm_num, show 611 + 606 = 1217 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 612) (r := 605) (by norm_num) (by norm_num)
      (by rw [show 612 - 605 = 7 by norm_num, show 612 + 605 = 1217 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 613) (r := 610) (by norm_num) (by norm_num)
      (by rw [show 613 - 610 = 3 by norm_num, show 613 + 610 = 1223 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 614) (r := 609) (by norm_num) (by norm_num)
      (by rw [show 614 - 609 = 5 by norm_num, show 614 + 609 = 1223 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 615) (r := 608) (by norm_num) (by norm_num)
      (by rw [show 615 - 608 = 7 by norm_num, show 615 + 608 = 1223 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 616) (r := 613) (by norm_num) (by norm_num)
      (by rw [show 616 - 613 = 3 by norm_num, show 616 + 613 = 1229 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 617) (r := 614) (by norm_num) (by norm_num)
      (by rw [show 617 - 614 = 3 by norm_num, show 617 + 614 = 1231 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 618) (r := 613) (by norm_num) (by norm_num)
      (by rw [show 618 - 613 = 5 by norm_num, show 618 + 613 = 1231 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 619) (r := 612) (by norm_num) (by norm_num)
      (by rw [show 619 - 612 = 7 by norm_num, show 619 + 612 = 1231 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 620) (r := 617) (by norm_num) (by norm_num)
      (by rw [show 620 - 617 = 3 by norm_num, show 620 + 617 = 1237 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 621) (r := 616) (by norm_num) (by norm_num)
      (by rw [show 621 - 616 = 5 by norm_num, show 621 + 616 = 1237 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 622) (r := 615) (by norm_num) (by norm_num)
      (by rw [show 622 - 615 = 7 by norm_num, show 622 + 615 = 1237 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 623) (r := 606) (by norm_num) (by norm_num)
      (by rw [show 623 - 606 = 17 by norm_num, show 623 + 606 = 1229 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 624) (r := 613) (by norm_num) (by norm_num)
      (by rw [show 624 - 613 = 11 by norm_num, show 624 + 613 = 1237 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 625) (r := 612) (by norm_num) (by norm_num)
      (by rw [show 625 - 612 = 13 by norm_num, show 625 + 612 = 1237 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 626) (r := 623) (by norm_num) (by norm_num)
      (by rw [show 626 - 623 = 3 by norm_num, show 626 + 623 = 1249 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 627) (r := 622) (by norm_num) (by norm_num)
      (by rw [show 627 - 622 = 5 by norm_num, show 627 + 622 = 1249 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 628) (r := 621) (by norm_num) (by norm_num)
      (by rw [show 628 - 621 = 7 by norm_num, show 628 + 621 = 1249 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 629) (r := 600) (by norm_num) (by norm_num)
      (by rw [show 629 - 600 = 29 by norm_num, show 629 + 600 = 1229 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 630) (r := 619) (by norm_num) (by norm_num)
      (by rw [show 630 - 619 = 11 by norm_num, show 630 + 619 = 1249 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 631) (r := 628) (by norm_num) (by norm_num)
      (by rw [show 631 - 628 = 3 by norm_num, show 631 + 628 = 1259 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 632) (r := 627) (by norm_num) (by norm_num)
      (by rw [show 632 - 627 = 5 by norm_num, show 632 + 627 = 1259 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 633) (r := 626) (by norm_num) (by norm_num)
      (by rw [show 633 - 626 = 7 by norm_num, show 633 + 626 = 1259 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 634) (r := 615) (by norm_num) (by norm_num)
      (by rw [show 634 - 615 = 19 by norm_num, show 634 + 615 = 1249 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 635) (r := 624) (by norm_num) (by norm_num)
      (by rw [show 635 - 624 = 11 by norm_num, show 635 + 624 = 1259 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 636) (r := 623) (by norm_num) (by norm_num)
      (by rw [show 636 - 623 = 13 by norm_num, show 636 + 623 = 1259 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 637) (r := 600) (by norm_num) (by norm_num)
      (by rw [show 637 - 600 = 37 by norm_num, show 637 + 600 = 1237 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 638) (r := 621) (by norm_num) (by norm_num)
      (by rw [show 638 - 621 = 17 by norm_num, show 638 + 621 = 1259 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 639) (r := 620) (by norm_num) (by norm_num)
      (by rw [show 639 - 620 = 19 by norm_num, show 639 + 620 = 1259 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 640) (r := 637) (by norm_num) (by norm_num)
      (by rw [show 640 - 637 = 3 by norm_num, show 640 + 637 = 1277 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 641) (r := 638) (by norm_num) (by norm_num)
      (by rw [show 641 - 638 = 3 by norm_num, show 641 + 638 = 1279 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 642) (r := 637) (by norm_num) (by norm_num)
      (by rw [show 642 - 637 = 5 by norm_num, show 642 + 637 = 1279 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 643) (r := 640) (by norm_num) (by norm_num)
      (by rw [show 643 - 640 = 3 by norm_num, show 643 + 640 = 1283 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 644) (r := 639) (by norm_num) (by norm_num)
      (by rw [show 644 - 639 = 5 by norm_num, show 644 + 639 = 1283 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 645) (r := 638) (by norm_num) (by norm_num)
      (by rw [show 645 - 638 = 7 by norm_num, show 645 + 638 = 1283 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 646) (r := 643) (by norm_num) (by norm_num)
      (by rw [show 646 - 643 = 3 by norm_num, show 646 + 643 = 1289 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 647) (r := 644) (by norm_num) (by norm_num)
      (by rw [show 647 - 644 = 3 by norm_num, show 647 + 644 = 1291 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 648) (r := 643) (by norm_num) (by norm_num)
      (by rw [show 648 - 643 = 5 by norm_num, show 648 + 643 = 1291 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 649) (r := 642) (by norm_num) (by norm_num)
      (by rw [show 649 - 642 = 7 by norm_num, show 649 + 642 = 1291 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 650) (r := 647) (by norm_num) (by norm_num)
      (by rw [show 650 - 647 = 3 by norm_num, show 650 + 647 = 1297 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 651) (r := 646) (by norm_num) (by norm_num)
      (by rw [show 651 - 646 = 5 by norm_num, show 651 + 646 = 1297 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 652) (r := 649) (by norm_num) (by norm_num)
      (by rw [show 652 - 649 = 3 by norm_num, show 652 + 649 = 1301 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 653) (r := 650) (by norm_num) (by norm_num)
      (by rw [show 653 - 650 = 3 by norm_num, show 653 + 650 = 1303 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 654) (r := 649) (by norm_num) (by norm_num)
      (by rw [show 654 - 649 = 5 by norm_num, show 654 + 649 = 1303 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 655) (r := 652) (by norm_num) (by norm_num)
      (by rw [show 655 - 652 = 3 by norm_num, show 655 + 652 = 1307 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 656) (r := 651) (by norm_num) (by norm_num)
      (by rw [show 656 - 651 = 5 by norm_num, show 656 + 651 = 1307 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 657) (r := 650) (by norm_num) (by norm_num)
      (by rw [show 657 - 650 = 7 by norm_num, show 657 + 650 = 1307 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 658) (r := 645) (by norm_num) (by norm_num)
      (by rw [show 658 - 645 = 13 by norm_num, show 658 + 645 = 1303 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 659) (r := 648) (by norm_num) (by norm_num)
      (by rw [show 659 - 648 = 11 by norm_num, show 659 + 648 = 1307 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 660) (r := 647) (by norm_num) (by norm_num)
      (by rw [show 660 - 647 = 13 by norm_num, show 660 + 647 = 1307 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 661) (r := 658) (by norm_num) (by norm_num)
      (by rw [show 661 - 658 = 3 by norm_num, show 661 + 658 = 1319 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 662) (r := 659) (by norm_num) (by norm_num)
      (by rw [show 662 - 659 = 3 by norm_num, show 662 + 659 = 1321 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 663) (r := 658) (by norm_num) (by norm_num)
      (by rw [show 663 - 658 = 5 by norm_num, show 663 + 658 = 1321 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 664) (r := 657) (by norm_num) (by norm_num)
      (by rw [show 664 - 657 = 7 by norm_num, show 664 + 657 = 1321 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 665) (r := 662) (by norm_num) (by norm_num)
      (by rw [show 665 - 662 = 3 by norm_num, show 665 + 662 = 1327 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 666) (r := 661) (by norm_num) (by norm_num)
      (by rw [show 666 - 661 = 5 by norm_num, show 666 + 661 = 1327 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 667) (r := 660) (by norm_num) (by norm_num)
      (by rw [show 667 - 660 = 7 by norm_num, show 667 + 660 = 1327 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 668) (r := 651) (by norm_num) (by norm_num)
      (by rw [show 668 - 651 = 17 by norm_num, show 668 + 651 = 1319 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 669) (r := 658) (by norm_num) (by norm_num)
      (by rw [show 669 - 658 = 11 by norm_num, show 669 + 658 = 1327 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 670) (r := 657) (by norm_num) (by norm_num)
      (by rw [show 670 - 657 = 13 by norm_num, show 670 + 657 = 1327 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 671) (r := 648) (by norm_num) (by norm_num)
      (by rw [show 671 - 648 = 23 by norm_num, show 671 + 648 = 1319 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 672) (r := 655) (by norm_num) (by norm_num)
      (by rw [show 672 - 655 = 17 by norm_num, show 672 + 655 = 1327 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 673) (r := 654) (by norm_num) (by norm_num)
      (by rw [show 673 - 654 = 19 by norm_num, show 673 + 654 = 1327 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 674) (r := 645) (by norm_num) (by norm_num)
      (by rw [show 674 - 645 = 29 by norm_num, show 674 + 645 = 1319 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 675) (r := 652) (by norm_num) (by norm_num)
      (by rw [show 675 - 652 = 23 by norm_num, show 675 + 652 = 1327 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 676) (r := 645) (by norm_num) (by norm_num)
      (by rw [show 676 - 645 = 31 by norm_num, show 676 + 645 = 1321 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 677) (r := 630) (by norm_num) (by norm_num)
      (by rw [show 677 - 630 = 47 by norm_num, show 677 + 630 = 1307 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 678) (r := 649) (by norm_num) (by norm_num)
      (by rw [show 678 - 649 = 29 by norm_num, show 678 + 649 = 1327 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 679) (r := 648) (by norm_num) (by norm_num)
      (by rw [show 679 - 648 = 31 by norm_num, show 679 + 648 = 1327 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 680) (r := 639) (by norm_num) (by norm_num)
      (by rw [show 680 - 639 = 41 by norm_num, show 680 + 639 = 1319 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 681) (r := 640) (by norm_num) (by norm_num)
      (by rw [show 681 - 640 = 41 by norm_num, show 681 + 640 = 1321 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 682) (r := 679) (by norm_num) (by norm_num)
      (by rw [show 682 - 679 = 3 by norm_num, show 682 + 679 = 1361 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 683) (r := 678) (by norm_num) (by norm_num)
      (by rw [show 683 - 678 = 5 by norm_num, show 683 + 678 = 1361 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 684) (r := 677) (by norm_num) (by norm_num)
      (by rw [show 684 - 677 = 7 by norm_num, show 684 + 677 = 1361 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 685) (r := 682) (by norm_num) (by norm_num)
      (by rw [show 685 - 682 = 3 by norm_num, show 685 + 682 = 1367 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 686) (r := 681) (by norm_num) (by norm_num)
      (by rw [show 686 - 681 = 5 by norm_num, show 686 + 681 = 1367 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 687) (r := 680) (by norm_num) (by norm_num)
      (by rw [show 687 - 680 = 7 by norm_num, show 687 + 680 = 1367 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 688) (r := 685) (by norm_num) (by norm_num)
      (by rw [show 688 - 685 = 3 by norm_num, show 688 + 685 = 1373 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 689) (r := 684) (by norm_num) (by norm_num)
      (by rw [show 689 - 684 = 5 by norm_num, show 689 + 684 = 1373 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 690) (r := 683) (by norm_num) (by norm_num)
      (by rw [show 690 - 683 = 7 by norm_num, show 690 + 683 = 1373 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 691) (r := 630) (by norm_num) (by norm_num)
      (by rw [show 691 - 630 = 61 by norm_num, show 691 + 630 = 1321 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 692) (r := 689) (by norm_num) (by norm_num)
      (by rw [show 692 - 689 = 3 by norm_num, show 692 + 689 = 1381 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 693) (r := 688) (by norm_num) (by norm_num)
      (by rw [show 693 - 688 = 5 by norm_num, show 693 + 688 = 1381 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 694) (r := 687) (by norm_num) (by norm_num)
      (by rw [show 694 - 687 = 7 by norm_num, show 694 + 687 = 1381 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 695) (r := 678) (by norm_num) (by norm_num)
      (by rw [show 695 - 678 = 17 by norm_num, show 695 + 678 = 1373 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 696) (r := 685) (by norm_num) (by norm_num)
      (by rw [show 696 - 685 = 11 by norm_num, show 696 + 685 = 1381 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 697) (r := 684) (by norm_num) (by norm_num)
      (by rw [show 697 - 684 = 13 by norm_num, show 697 + 684 = 1381 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 698) (r := 675) (by norm_num) (by norm_num)
      (by rw [show 698 - 675 = 23 by norm_num, show 698 + 675 = 1373 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 699) (r := 682) (by norm_num) (by norm_num)
      (by rw [show 699 - 682 = 17 by norm_num, show 699 + 682 = 1381 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 700) (r := 681) (by norm_num) (by norm_num)
      (by rw [show 700 - 681 = 19 by norm_num, show 700 + 681 = 1381 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 701) (r := 698) (by norm_num) (by norm_num)
      (by rw [show 701 - 698 = 3 by norm_num, show 701 + 698 = 1399 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 702) (r := 697) (by norm_num) (by norm_num)
      (by rw [show 702 - 697 = 5 by norm_num, show 702 + 697 = 1399 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 703) (r := 696) (by norm_num) (by norm_num)
      (by rw [show 703 - 696 = 7 by norm_num, show 703 + 696 = 1399 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])

lemma base_8 : ∀ n : ℕ, 703 < n → n ≤ 803 → OMA.S_oeis_a093489.a n ≠ 0 := by
  intro n hn hN
  interval_cases n
  · exact Aux.a_ne_zero_of_witness (n := 704) (r := 663) (by norm_num) (by norm_num)
      (by rw [show 704 - 663 = 41 by norm_num, show 704 + 663 = 1367 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 705) (r := 694) (by norm_num) (by norm_num)
      (by rw [show 705 - 694 = 11 by norm_num, show 705 + 694 = 1399 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 706) (r := 703) (by norm_num) (by norm_num)
      (by rw [show 706 - 703 = 3 by norm_num, show 706 + 703 = 1409 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 707) (r := 702) (by norm_num) (by norm_num)
      (by rw [show 707 - 702 = 5 by norm_num, show 707 + 702 = 1409 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 708) (r := 701) (by norm_num) (by norm_num)
      (by rw [show 708 - 701 = 7 by norm_num, show 708 + 701 = 1409 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 709) (r := 690) (by norm_num) (by norm_num)
      (by rw [show 709 - 690 = 19 by norm_num, show 709 + 690 = 1399 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 710) (r := 699) (by norm_num) (by norm_num)
      (by rw [show 710 - 699 = 11 by norm_num, show 710 + 699 = 1409 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 711) (r := 698) (by norm_num) (by norm_num)
      (by rw [show 711 - 698 = 13 by norm_num, show 711 + 698 = 1409 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 712) (r := 669) (by norm_num) (by norm_num)
      (by rw [show 712 - 669 = 43 by norm_num, show 712 + 669 = 1381 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 713) (r := 710) (by norm_num) (by norm_num)
      (by rw [show 713 - 710 = 3 by norm_num, show 713 + 710 = 1423 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 714) (r := 709) (by norm_num) (by norm_num)
      (by rw [show 714 - 709 = 5 by norm_num, show 714 + 709 = 1423 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 715) (r := 712) (by norm_num) (by norm_num)
      (by rw [show 715 - 712 = 3 by norm_num, show 715 + 712 = 1427 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 716) (r := 713) (by norm_num) (by norm_num)
      (by rw [show 716 - 713 = 3 by norm_num, show 716 + 713 = 1429 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 717) (r := 712) (by norm_num) (by norm_num)
      (by rw [show 717 - 712 = 5 by norm_num, show 717 + 712 = 1429 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 718) (r := 715) (by norm_num) (by norm_num)
      (by rw [show 718 - 715 = 3 by norm_num, show 718 + 715 = 1433 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 719) (r := 714) (by norm_num) (by norm_num)
      (by rw [show 719 - 714 = 5 by norm_num, show 719 + 714 = 1433 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 720) (r := 713) (by norm_num) (by norm_num)
      (by rw [show 720 - 713 = 7 by norm_num, show 720 + 713 = 1433 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 721) (r := 718) (by norm_num) (by norm_num)
      (by rw [show 721 - 718 = 3 by norm_num, show 721 + 718 = 1439 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 722) (r := 717) (by norm_num) (by norm_num)
      (by rw [show 722 - 717 = 5 by norm_num, show 722 + 717 = 1439 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 723) (r := 716) (by norm_num) (by norm_num)
      (by rw [show 723 - 716 = 7 by norm_num, show 723 + 716 = 1439 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 724) (r := 705) (by norm_num) (by norm_num)
      (by rw [show 724 - 705 = 19 by norm_num, show 724 + 705 = 1429 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 725) (r := 722) (by norm_num) (by norm_num)
      (by rw [show 725 - 722 = 3 by norm_num, show 725 + 722 = 1447 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 726) (r := 721) (by norm_num) (by norm_num)
      (by rw [show 726 - 721 = 5 by norm_num, show 726 + 721 = 1447 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 727) (r := 724) (by norm_num) (by norm_num)
      (by rw [show 727 - 724 = 3 by norm_num, show 727 + 724 = 1451 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 728) (r := 725) (by norm_num) (by norm_num)
      (by rw [show 728 - 725 = 3 by norm_num, show 728 + 725 = 1453 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 729) (r := 724) (by norm_num) (by norm_num)
      (by rw [show 729 - 724 = 5 by norm_num, show 729 + 724 = 1453 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 730) (r := 723) (by norm_num) (by norm_num)
      (by rw [show 730 - 723 = 7 by norm_num, show 730 + 723 = 1453 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 731) (r := 728) (by norm_num) (by norm_num)
      (by rw [show 731 - 728 = 3 by norm_num, show 731 + 728 = 1459 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 732) (r := 727) (by norm_num) (by norm_num)
      (by rw [show 732 - 727 = 5 by norm_num, show 732 + 727 = 1459 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 733) (r := 726) (by norm_num) (by norm_num)
      (by rw [show 733 - 726 = 7 by norm_num, show 733 + 726 = 1459 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 734) (r := 717) (by norm_num) (by norm_num)
      (by rw [show 734 - 717 = 17 by norm_num, show 734 + 717 = 1451 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 735) (r := 724) (by norm_num) (by norm_num)
      (by rw [show 735 - 724 = 11 by norm_num, show 735 + 724 = 1459 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 736) (r := 723) (by norm_num) (by norm_num)
      (by rw [show 736 - 723 = 13 by norm_num, show 736 + 723 = 1459 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 737) (r := 734) (by norm_num) (by norm_num)
      (by rw [show 737 - 734 = 3 by norm_num, show 737 + 734 = 1471 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 738) (r := 733) (by norm_num) (by norm_num)
      (by rw [show 738 - 733 = 5 by norm_num, show 738 + 733 = 1471 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 739) (r := 732) (by norm_num) (by norm_num)
      (by rw [show 739 - 732 = 7 by norm_num, show 739 + 732 = 1471 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 740) (r := 711) (by norm_num) (by norm_num)
      (by rw [show 740 - 711 = 29 by norm_num, show 740 + 711 = 1451 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 741) (r := 730) (by norm_num) (by norm_num)
      (by rw [show 741 - 730 = 11 by norm_num, show 741 + 730 = 1471 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 742) (r := 739) (by norm_num) (by norm_num)
      (by rw [show 742 - 739 = 3 by norm_num, show 742 + 739 = 1481 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 743) (r := 740) (by norm_num) (by norm_num)
      (by rw [show 743 - 740 = 3 by norm_num, show 743 + 740 = 1483 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 744) (r := 739) (by norm_num) (by norm_num)
      (by rw [show 744 - 739 = 5 by norm_num, show 744 + 739 = 1483 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 745) (r := 742) (by norm_num) (by norm_num)
      (by rw [show 745 - 742 = 3 by norm_num, show 745 + 742 = 1487 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 746) (r := 743) (by norm_num) (by norm_num)
      (by rw [show 746 - 743 = 3 by norm_num, show 746 + 743 = 1489 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 747) (r := 742) (by norm_num) (by norm_num)
      (by rw [show 747 - 742 = 5 by norm_num, show 747 + 742 = 1489 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 748) (r := 745) (by norm_num) (by norm_num)
      (by rw [show 748 - 745 = 3 by norm_num, show 748 + 745 = 1493 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 749) (r := 744) (by norm_num) (by norm_num)
      (by rw [show 749 - 744 = 5 by norm_num, show 749 + 744 = 1493 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 750) (r := 743) (by norm_num) (by norm_num)
      (by rw [show 750 - 743 = 7 by norm_num, show 750 + 743 = 1493 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 751) (r := 748) (by norm_num) (by norm_num)
      (by rw [show 751 - 748 = 3 by norm_num, show 751 + 748 = 1499 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 752) (r := 747) (by norm_num) (by norm_num)
      (by rw [show 752 - 747 = 5 by norm_num, show 752 + 747 = 1499 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 753) (r := 746) (by norm_num) (by norm_num)
      (by rw [show 753 - 746 = 7 by norm_num, show 753 + 746 = 1499 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 754) (r := 735) (by norm_num) (by norm_num)
      (by rw [show 754 - 735 = 19 by norm_num, show 754 + 735 = 1489 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 755) (r := 744) (by norm_num) (by norm_num)
      (by rw [show 755 - 744 = 11 by norm_num, show 755 + 744 = 1499 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 756) (r := 743) (by norm_num) (by norm_num)
      (by rw [show 756 - 743 = 13 by norm_num, show 756 + 743 = 1499 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 757) (r := 754) (by norm_num) (by norm_num)
      (by rw [show 757 - 754 = 3 by norm_num, show 757 + 754 = 1511 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 758) (r := 753) (by norm_num) (by norm_num)
      (by rw [show 758 - 753 = 5 by norm_num, show 758 + 753 = 1511 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 759) (r := 752) (by norm_num) (by norm_num)
      (by rw [show 759 - 752 = 7 by norm_num, show 759 + 752 = 1511 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 760) (r := 729) (by norm_num) (by norm_num)
      (by rw [show 760 - 729 = 31 by norm_num, show 760 + 729 = 1489 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 761) (r := 750) (by norm_num) (by norm_num)
      (by rw [show 761 - 750 = 11 by norm_num, show 761 + 750 = 1511 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 762) (r := 749) (by norm_num) (by norm_num)
      (by rw [show 762 - 749 = 13 by norm_num, show 762 + 749 = 1511 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 763) (r := 760) (by norm_num) (by norm_num)
      (by rw [show 763 - 760 = 3 by norm_num, show 763 + 760 = 1523 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 764) (r := 759) (by norm_num) (by norm_num)
      (by rw [show 764 - 759 = 5 by norm_num, show 764 + 759 = 1523 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 765) (r := 758) (by norm_num) (by norm_num)
      (by rw [show 765 - 758 = 7 by norm_num, show 765 + 758 = 1523 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 766) (r := 723) (by norm_num) (by norm_num)
      (by rw [show 766 - 723 = 43 by norm_num, show 766 + 723 = 1489 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 767) (r := 764) (by norm_num) (by norm_num)
      (by rw [show 767 - 764 = 3 by norm_num, show 767 + 764 = 1531 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 768) (r := 763) (by norm_num) (by norm_num)
      (by rw [show 768 - 763 = 5 by norm_num, show 768 + 763 = 1531 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 769) (r := 762) (by norm_num) (by norm_num)
      (by rw [show 769 - 762 = 7 by norm_num, show 769 + 762 = 1531 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 770) (r := 753) (by norm_num) (by norm_num)
      (by rw [show 770 - 753 = 17 by norm_num, show 770 + 753 = 1523 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 771) (r := 760) (by norm_num) (by norm_num)
      (by rw [show 771 - 760 = 11 by norm_num, show 771 + 760 = 1531 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 772) (r := 759) (by norm_num) (by norm_num)
      (by rw [show 772 - 759 = 13 by norm_num, show 772 + 759 = 1531 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 773) (r := 770) (by norm_num) (by norm_num)
      (by rw [show 773 - 770 = 3 by norm_num, show 773 + 770 = 1543 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 774) (r := 769) (by norm_num) (by norm_num)
      (by rw [show 774 - 769 = 5 by norm_num, show 774 + 769 = 1543 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 775) (r := 768) (by norm_num) (by norm_num)
      (by rw [show 775 - 768 = 7 by norm_num, show 775 + 768 = 1543 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 776) (r := 773) (by norm_num) (by norm_num)
      (by rw [show 776 - 773 = 3 by norm_num, show 776 + 773 = 1549 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 777) (r := 772) (by norm_num) (by norm_num)
      (by rw [show 777 - 772 = 5 by norm_num, show 777 + 772 = 1549 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 778) (r := 775) (by norm_num) (by norm_num)
      (by rw [show 778 - 775 = 3 by norm_num, show 778 + 775 = 1553 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 779) (r := 774) (by norm_num) (by norm_num)
      (by rw [show 779 - 774 = 5 by norm_num, show 779 + 774 = 1553 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 780) (r := 773) (by norm_num) (by norm_num)
      (by rw [show 780 - 773 = 7 by norm_num, show 780 + 773 = 1553 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 781) (r := 778) (by norm_num) (by norm_num)
      (by rw [show 781 - 778 = 3 by norm_num, show 781 + 778 = 1559 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 782) (r := 777) (by norm_num) (by norm_num)
      (by rw [show 782 - 777 = 5 by norm_num, show 782 + 777 = 1559 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 783) (r := 776) (by norm_num) (by norm_num)
      (by rw [show 783 - 776 = 7 by norm_num, show 783 + 776 = 1559 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 784) (r := 765) (by norm_num) (by norm_num)
      (by rw [show 784 - 765 = 19 by norm_num, show 784 + 765 = 1549 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 785) (r := 782) (by norm_num) (by norm_num)
      (by rw [show 785 - 782 = 3 by norm_num, show 785 + 782 = 1567 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 786) (r := 781) (by norm_num) (by norm_num)
      (by rw [show 786 - 781 = 5 by norm_num, show 786 + 781 = 1567 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 787) (r := 784) (by norm_num) (by norm_num)
      (by rw [show 787 - 784 = 3 by norm_num, show 787 + 784 = 1571 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 788) (r := 783) (by norm_num) (by norm_num)
      (by rw [show 788 - 783 = 5 by norm_num, show 788 + 783 = 1571 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 789) (r := 782) (by norm_num) (by norm_num)
      (by rw [show 789 - 782 = 7 by norm_num, show 789 + 782 = 1571 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 790) (r := 777) (by norm_num) (by norm_num)
      (by rw [show 790 - 777 = 13 by norm_num, show 790 + 777 = 1567 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 791) (r := 788) (by norm_num) (by norm_num)
      (by rw [show 791 - 788 = 3 by norm_num, show 791 + 788 = 1579 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 792) (r := 787) (by norm_num) (by norm_num)
      (by rw [show 792 - 787 = 5 by norm_num, show 792 + 787 = 1579 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 793) (r := 790) (by norm_num) (by norm_num)
      (by rw [show 793 - 790 = 3 by norm_num, show 793 + 790 = 1583 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 794) (r := 789) (by norm_num) (by norm_num)
      (by rw [show 794 - 789 = 5 by norm_num, show 794 + 789 = 1583 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 795) (r := 788) (by norm_num) (by norm_num)
      (by rw [show 795 - 788 = 7 by norm_num, show 795 + 788 = 1583 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 796) (r := 783) (by norm_num) (by norm_num)
      (by rw [show 796 - 783 = 13 by norm_num, show 796 + 783 = 1579 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 797) (r := 786) (by norm_num) (by norm_num)
      (by rw [show 797 - 786 = 11 by norm_num, show 797 + 786 = 1583 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 798) (r := 785) (by norm_num) (by norm_num)
      (by rw [show 798 - 785 = 13 by norm_num, show 798 + 785 = 1583 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 799) (r := 780) (by norm_num) (by norm_num)
      (by rw [show 799 - 780 = 19 by norm_num, show 799 + 780 = 1579 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 800) (r := 797) (by norm_num) (by norm_num)
      (by rw [show 800 - 797 = 3 by norm_num, show 800 + 797 = 1597 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 801) (r := 796) (by norm_num) (by norm_num)
      (by rw [show 801 - 796 = 5 by norm_num, show 801 + 796 = 1597 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 802) (r := 799) (by norm_num) (by norm_num)
      (by rw [show 802 - 799 = 3 by norm_num, show 802 + 799 = 1601 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 803) (r := 798) (by norm_num) (by norm_num)
      (by rw [show 803 - 798 = 5 by norm_num, show 803 + 798 = 1601 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])

lemma base_9 : ∀ n : ℕ, 803 < n → n ≤ 903 → OMA.S_oeis_a093489.a n ≠ 0 := by
  intro n hn hN
  interval_cases n
  · exact Aux.a_ne_zero_of_witness (n := 804) (r := 797) (by norm_num) (by norm_num)
      (by rw [show 804 - 797 = 7 by norm_num, show 804 + 797 = 1601 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 805) (r := 802) (by norm_num) (by norm_num)
      (by rw [show 805 - 802 = 3 by norm_num, show 805 + 802 = 1607 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 806) (r := 803) (by norm_num) (by norm_num)
      (by rw [show 806 - 803 = 3 by norm_num, show 806 + 803 = 1609 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 807) (r := 802) (by norm_num) (by norm_num)
      (by rw [show 807 - 802 = 5 by norm_num, show 807 + 802 = 1609 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 808) (r := 805) (by norm_num) (by norm_num)
      (by rw [show 808 - 805 = 3 by norm_num, show 808 + 805 = 1613 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 809) (r := 804) (by norm_num) (by norm_num)
      (by rw [show 809 - 804 = 5 by norm_num, show 809 + 804 = 1613 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 810) (r := 803) (by norm_num) (by norm_num)
      (by rw [show 810 - 803 = 7 by norm_num, show 810 + 803 = 1613 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 811) (r := 808) (by norm_num) (by norm_num)
      (by rw [show 811 - 808 = 3 by norm_num, show 811 + 808 = 1619 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 812) (r := 809) (by norm_num) (by norm_num)
      (by rw [show 812 - 809 = 3 by norm_num, show 812 + 809 = 1621 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 813) (r := 808) (by norm_num) (by norm_num)
      (by rw [show 813 - 808 = 5 by norm_num, show 813 + 808 = 1621 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 814) (r := 807) (by norm_num) (by norm_num)
      (by rw [show 814 - 807 = 7 by norm_num, show 814 + 807 = 1621 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 815) (r := 812) (by norm_num) (by norm_num)
      (by rw [show 815 - 812 = 3 by norm_num, show 815 + 812 = 1627 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 816) (r := 811) (by norm_num) (by norm_num)
      (by rw [show 816 - 811 = 5 by norm_num, show 816 + 811 = 1627 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 817) (r := 810) (by norm_num) (by norm_num)
      (by rw [show 817 - 810 = 7 by norm_num, show 817 + 810 = 1627 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 818) (r := 801) (by norm_num) (by norm_num)
      (by rw [show 818 - 801 = 17 by norm_num, show 818 + 801 = 1619 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 819) (r := 808) (by norm_num) (by norm_num)
      (by rw [show 819 - 808 = 11 by norm_num, show 819 + 808 = 1627 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 820) (r := 817) (by norm_num) (by norm_num)
      (by rw [show 820 - 817 = 3 by norm_num, show 820 + 817 = 1637 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 821) (r := 816) (by norm_num) (by norm_num)
      (by rw [show 821 - 816 = 5 by norm_num, show 821 + 816 = 1637 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 822) (r := 815) (by norm_num) (by norm_num)
      (by rw [show 822 - 815 = 7 by norm_num, show 822 + 815 = 1637 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 823) (r := 804) (by norm_num) (by norm_num)
      (by rw [show 823 - 804 = 19 by norm_num, show 823 + 804 = 1627 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 824) (r := 813) (by norm_num) (by norm_num)
      (by rw [show 824 - 813 = 11 by norm_num, show 824 + 813 = 1637 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 825) (r := 812) (by norm_num) (by norm_num)
      (by rw [show 825 - 812 = 13 by norm_num, show 825 + 812 = 1637 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 826) (r := 795) (by norm_num) (by norm_num)
      (by rw [show 826 - 795 = 31 by norm_num, show 826 + 795 = 1621 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 827) (r := 810) (by norm_num) (by norm_num)
      (by rw [show 827 - 810 = 17 by norm_num, show 827 + 810 = 1637 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 828) (r := 809) (by norm_num) (by norm_num)
      (by rw [show 828 - 809 = 19 by norm_num, show 828 + 809 = 1637 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 829) (r := 798) (by norm_num) (by norm_num)
      (by rw [show 829 - 798 = 31 by norm_num, show 829 + 798 = 1627 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 830) (r := 827) (by norm_num) (by norm_num)
      (by rw [show 830 - 827 = 3 by norm_num, show 830 + 827 = 1657 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 831) (r := 826) (by norm_num) (by norm_num)
      (by rw [show 831 - 826 = 5 by norm_num, show 831 + 826 = 1657 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 832) (r := 825) (by norm_num) (by norm_num)
      (by rw [show 832 - 825 = 7 by norm_num, show 832 + 825 = 1657 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 833) (r := 830) (by norm_num) (by norm_num)
      (by rw [show 833 - 830 = 3 by norm_num, show 833 + 830 = 1663 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 834) (r := 829) (by norm_num) (by norm_num)
      (by rw [show 834 - 829 = 5 by norm_num, show 834 + 829 = 1663 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 835) (r := 832) (by norm_num) (by norm_num)
      (by rw [show 835 - 832 = 3 by norm_num, show 835 + 832 = 1667 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 836) (r := 833) (by norm_num) (by norm_num)
      (by rw [show 836 - 833 = 3 by norm_num, show 836 + 833 = 1669 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 837) (r := 832) (by norm_num) (by norm_num)
      (by rw [show 837 - 832 = 5 by norm_num, show 837 + 832 = 1669 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 838) (r := 831) (by norm_num) (by norm_num)
      (by rw [show 838 - 831 = 7 by norm_num, show 838 + 831 = 1669 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 839) (r := 828) (by norm_num) (by norm_num)
      (by rw [show 839 - 828 = 11 by norm_num, show 839 + 828 = 1667 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 840) (r := 829) (by norm_num) (by norm_num)
      (by rw [show 840 - 829 = 11 by norm_num, show 840 + 829 = 1669 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 841) (r := 828) (by norm_num) (by norm_num)
      (by rw [show 841 - 828 = 13 by norm_num, show 841 + 828 = 1669 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 842) (r := 825) (by norm_num) (by norm_num)
      (by rw [show 842 - 825 = 17 by norm_num, show 842 + 825 = 1667 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 843) (r := 826) (by norm_num) (by norm_num)
      (by rw [show 843 - 826 = 17 by norm_num, show 843 + 826 = 1669 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 844) (r := 825) (by norm_num) (by norm_num)
      (by rw [show 844 - 825 = 19 by norm_num, show 844 + 825 = 1669 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 845) (r := 822) (by norm_num) (by norm_num)
      (by rw [show 845 - 822 = 23 by norm_num, show 845 + 822 = 1667 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 846) (r := 823) (by norm_num) (by norm_num)
      (by rw [show 846 - 823 = 23 by norm_num, show 846 + 823 = 1669 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 847) (r := 816) (by norm_num) (by norm_num)
      (by rw [show 847 - 816 = 31 by norm_num, show 847 + 816 = 1663 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 848) (r := 845) (by norm_num) (by norm_num)
      (by rw [show 848 - 845 = 3 by norm_num, show 848 + 845 = 1693 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 849) (r := 844) (by norm_num) (by norm_num)
      (by rw [show 849 - 844 = 5 by norm_num, show 849 + 844 = 1693 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 850) (r := 847) (by norm_num) (by norm_num)
      (by rw [show 850 - 847 = 3 by norm_num, show 850 + 847 = 1697 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 851) (r := 848) (by norm_num) (by norm_num)
      (by rw [show 851 - 848 = 3 by norm_num, show 851 + 848 = 1699 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 852) (r := 847) (by norm_num) (by norm_num)
      (by rw [show 852 - 847 = 5 by norm_num, show 852 + 847 = 1699 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 853) (r := 846) (by norm_num) (by norm_num)
      (by rw [show 853 - 846 = 7 by norm_num, show 853 + 846 = 1699 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 854) (r := 843) (by norm_num) (by norm_num)
      (by rw [show 854 - 843 = 11 by norm_num, show 854 + 843 = 1697 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 855) (r := 844) (by norm_num) (by norm_num)
      (by rw [show 855 - 844 = 11 by norm_num, show 855 + 844 = 1699 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 856) (r := 853) (by norm_num) (by norm_num)
      (by rw [show 856 - 853 = 3 by norm_num, show 856 + 853 = 1709 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 857) (r := 852) (by norm_num) (by norm_num)
      (by rw [show 857 - 852 = 5 by norm_num, show 857 + 852 = 1709 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 858) (r := 851) (by norm_num) (by norm_num)
      (by rw [show 858 - 851 = 7 by norm_num, show 858 + 851 = 1709 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 859) (r := 840) (by norm_num) (by norm_num)
      (by rw [show 859 - 840 = 19 by norm_num, show 859 + 840 = 1699 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 860) (r := 849) (by norm_num) (by norm_num)
      (by rw [show 860 - 849 = 11 by norm_num, show 860 + 849 = 1709 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 861) (r := 848) (by norm_num) (by norm_num)
      (by rw [show 861 - 848 = 13 by norm_num, show 861 + 848 = 1709 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 862) (r := 859) (by norm_num) (by norm_num)
      (by rw [show 862 - 859 = 3 by norm_num, show 862 + 859 = 1721 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 863) (r := 860) (by norm_num) (by norm_num)
      (by rw [show 863 - 860 = 3 by norm_num, show 863 + 860 = 1723 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 864) (r := 859) (by norm_num) (by norm_num)
      (by rw [show 864 - 859 = 5 by norm_num, show 864 + 859 = 1723 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 865) (r := 858) (by norm_num) (by norm_num)
      (by rw [show 865 - 858 = 7 by norm_num, show 865 + 858 = 1723 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 866) (r := 855) (by norm_num) (by norm_num)
      (by rw [show 866 - 855 = 11 by norm_num, show 866 + 855 = 1721 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 867) (r := 856) (by norm_num) (by norm_num)
      (by rw [show 867 - 856 = 11 by norm_num, show 867 + 856 = 1723 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 868) (r := 865) (by norm_num) (by norm_num)
      (by rw [show 868 - 865 = 3 by norm_num, show 868 + 865 = 1733 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 869) (r := 864) (by norm_num) (by norm_num)
      (by rw [show 869 - 864 = 5 by norm_num, show 869 + 864 = 1733 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 870) (r := 863) (by norm_num) (by norm_num)
      (by rw [show 870 - 863 = 7 by norm_num, show 870 + 863 = 1733 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 871) (r := 852) (by norm_num) (by norm_num)
      (by rw [show 871 - 852 = 19 by norm_num, show 871 + 852 = 1723 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 872) (r := 869) (by norm_num) (by norm_num)
      (by rw [show 872 - 869 = 3 by norm_num, show 872 + 869 = 1741 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 873) (r := 868) (by norm_num) (by norm_num)
      (by rw [show 873 - 868 = 5 by norm_num, show 873 + 868 = 1741 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 874) (r := 867) (by norm_num) (by norm_num)
      (by rw [show 874 - 867 = 7 by norm_num, show 874 + 867 = 1741 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 875) (r := 872) (by norm_num) (by norm_num)
      (by rw [show 875 - 872 = 3 by norm_num, show 875 + 872 = 1747 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 876) (r := 871) (by norm_num) (by norm_num)
      (by rw [show 876 - 871 = 5 by norm_num, show 876 + 871 = 1747 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 877) (r := 870) (by norm_num) (by norm_num)
      (by rw [show 877 - 870 = 7 by norm_num, show 877 + 870 = 1747 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 878) (r := 875) (by norm_num) (by norm_num)
      (by rw [show 878 - 875 = 3 by norm_num, show 878 + 875 = 1753 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 879) (r := 874) (by norm_num) (by norm_num)
      (by rw [show 879 - 874 = 5 by norm_num, show 879 + 874 = 1753 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 880) (r := 873) (by norm_num) (by norm_num)
      (by rw [show 880 - 873 = 7 by norm_num, show 880 + 873 = 1753 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 881) (r := 878) (by norm_num) (by norm_num)
      (by rw [show 881 - 878 = 3 by norm_num, show 881 + 878 = 1759 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 882) (r := 877) (by norm_num) (by norm_num)
      (by rw [show 882 - 877 = 5 by norm_num, show 882 + 877 = 1759 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 883) (r := 876) (by norm_num) (by norm_num)
      (by rw [show 883 - 876 = 7 by norm_num, show 883 + 876 = 1759 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 884) (r := 837) (by norm_num) (by norm_num)
      (by rw [show 884 - 837 = 47 by norm_num, show 884 + 837 = 1721 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 885) (r := 874) (by norm_num) (by norm_num)
      (by rw [show 885 - 874 = 11 by norm_num, show 885 + 874 = 1759 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 886) (r := 873) (by norm_num) (by norm_num)
      (by rw [show 886 - 873 = 13 by norm_num, show 886 + 873 = 1759 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 887) (r := 846) (by norm_num) (by norm_num)
      (by rw [show 887 - 846 = 41 by norm_num, show 887 + 846 = 1733 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 888) (r := 871) (by norm_num) (by norm_num)
      (by rw [show 888 - 871 = 17 by norm_num, show 888 + 871 = 1759 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 889) (r := 870) (by norm_num) (by norm_num)
      (by rw [show 889 - 870 = 19 by norm_num, show 889 + 870 = 1759 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 890) (r := 887) (by norm_num) (by norm_num)
      (by rw [show 890 - 887 = 3 by norm_num, show 890 + 887 = 1777 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 891) (r := 886) (by norm_num) (by norm_num)
      (by rw [show 891 - 886 = 5 by norm_num, show 891 + 886 = 1777 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 892) (r := 885) (by norm_num) (by norm_num)
      (by rw [show 892 - 885 = 7 by norm_num, show 892 + 885 = 1777 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 893) (r := 890) (by norm_num) (by norm_num)
      (by rw [show 893 - 890 = 3 by norm_num, show 893 + 890 = 1783 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 894) (r := 889) (by norm_num) (by norm_num)
      (by rw [show 894 - 889 = 5 by norm_num, show 894 + 889 = 1783 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 895) (r := 892) (by norm_num) (by norm_num)
      (by rw [show 895 - 892 = 3 by norm_num, show 895 + 892 = 1787 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 896) (r := 893) (by norm_num) (by norm_num)
      (by rw [show 896 - 893 = 3 by norm_num, show 896 + 893 = 1789 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 897) (r := 892) (by norm_num) (by norm_num)
      (by rw [show 897 - 892 = 5 by norm_num, show 897 + 892 = 1789 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 898) (r := 891) (by norm_num) (by norm_num)
      (by rw [show 898 - 891 = 7 by norm_num, show 898 + 891 = 1789 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 899) (r := 888) (by norm_num) (by norm_num)
      (by rw [show 899 - 888 = 11 by norm_num, show 899 + 888 = 1787 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 900) (r := 889) (by norm_num) (by norm_num)
      (by rw [show 900 - 889 = 11 by norm_num, show 900 + 889 = 1789 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 901) (r := 888) (by norm_num) (by norm_num)
      (by rw [show 901 - 888 = 13 by norm_num, show 901 + 888 = 1789 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 902) (r := 899) (by norm_num) (by norm_num)
      (by rw [show 902 - 899 = 3 by norm_num, show 902 + 899 = 1801 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 903) (r := 898) (by norm_num) (by norm_num)
      (by rw [show 903 - 898 = 5 by norm_num, show 903 + 898 = 1801 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])

lemma base_10 : ∀ n : ℕ, 903 < n → n ≤ 1000 → OMA.S_oeis_a093489.a n ≠ 0 := by
  intro n hn hN
  interval_cases n
  · exact Aux.a_ne_zero_of_witness (n := 904) (r := 897) (by norm_num) (by norm_num)
      (by rw [show 904 - 897 = 7 by norm_num, show 904 + 897 = 1801 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 905) (r := 882) (by norm_num) (by norm_num)
      (by rw [show 905 - 882 = 23 by norm_num, show 905 + 882 = 1787 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 906) (r := 895) (by norm_num) (by norm_num)
      (by rw [show 906 - 895 = 11 by norm_num, show 906 + 895 = 1801 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 907) (r := 904) (by norm_num) (by norm_num)
      (by rw [show 907 - 904 = 3 by norm_num, show 907 + 904 = 1811 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 908) (r := 903) (by norm_num) (by norm_num)
      (by rw [show 908 - 903 = 5 by norm_num, show 908 + 903 = 1811 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 909) (r := 902) (by norm_num) (by norm_num)
      (by rw [show 909 - 902 = 7 by norm_num, show 909 + 902 = 1811 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 910) (r := 891) (by norm_num) (by norm_num)
      (by rw [show 910 - 891 = 19 by norm_num, show 910 + 891 = 1801 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 911) (r := 900) (by norm_num) (by norm_num)
      (by rw [show 911 - 900 = 11 by norm_num, show 911 + 900 = 1811 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 912) (r := 899) (by norm_num) (by norm_num)
      (by rw [show 912 - 899 = 13 by norm_num, show 912 + 899 = 1811 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 913) (r := 910) (by norm_num) (by norm_num)
      (by rw [show 913 - 910 = 3 by norm_num, show 913 + 910 = 1823 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 914) (r := 909) (by norm_num) (by norm_num)
      (by rw [show 914 - 909 = 5 by norm_num, show 914 + 909 = 1823 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 915) (r := 908) (by norm_num) (by norm_num)
      (by rw [show 915 - 908 = 7 by norm_num, show 915 + 908 = 1823 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 916) (r := 885) (by norm_num) (by norm_num)
      (by rw [show 916 - 885 = 31 by norm_num, show 916 + 885 = 1801 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 917) (r := 914) (by norm_num) (by norm_num)
      (by rw [show 917 - 914 = 3 by norm_num, show 917 + 914 = 1831 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 918) (r := 913) (by norm_num) (by norm_num)
      (by rw [show 918 - 913 = 5 by norm_num, show 918 + 913 = 1831 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 919) (r := 912) (by norm_num) (by norm_num)
      (by rw [show 919 - 912 = 7 by norm_num, show 919 + 912 = 1831 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 920) (r := 903) (by norm_num) (by norm_num)
      (by rw [show 920 - 903 = 17 by norm_num, show 920 + 903 = 1823 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 921) (r := 910) (by norm_num) (by norm_num)
      (by rw [show 921 - 910 = 11 by norm_num, show 921 + 910 = 1831 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 922) (r := 909) (by norm_num) (by norm_num)
      (by rw [show 922 - 909 = 13 by norm_num, show 922 + 909 = 1831 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 923) (r := 900) (by norm_num) (by norm_num)
      (by rw [show 923 - 900 = 23 by norm_num, show 923 + 900 = 1823 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 924) (r := 907) (by norm_num) (by norm_num)
      (by rw [show 924 - 907 = 17 by norm_num, show 924 + 907 = 1831 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 925) (r := 922) (by norm_num) (by norm_num)
      (by rw [show 925 - 922 = 3 by norm_num, show 925 + 922 = 1847 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 926) (r := 921) (by norm_num) (by norm_num)
      (by rw [show 926 - 921 = 5 by norm_num, show 926 + 921 = 1847 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 927) (r := 920) (by norm_num) (by norm_num)
      (by rw [show 927 - 920 = 7 by norm_num, show 927 + 920 = 1847 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 928) (r := 861) (by norm_num) (by norm_num)
      (by rw [show 928 - 861 = 67 by norm_num, show 928 + 861 = 1789 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 929) (r := 918) (by norm_num) (by norm_num)
      (by rw [show 929 - 918 = 11 by norm_num, show 929 + 918 = 1847 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 930) (r := 917) (by norm_num) (by norm_num)
      (by rw [show 930 - 917 = 13 by norm_num, show 930 + 917 = 1847 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 931) (r := 900) (by norm_num) (by norm_num)
      (by rw [show 931 - 900 = 31 by norm_num, show 931 + 900 = 1831 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 932) (r := 929) (by norm_num) (by norm_num)
      (by rw [show 932 - 929 = 3 by norm_num, show 932 + 929 = 1861 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 933) (r := 928) (by norm_num) (by norm_num)
      (by rw [show 933 - 928 = 5 by norm_num, show 933 + 928 = 1861 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 934) (r := 927) (by norm_num) (by norm_num)
      (by rw [show 934 - 927 = 7 by norm_num, show 934 + 927 = 1861 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 935) (r := 932) (by norm_num) (by norm_num)
      (by rw [show 935 - 932 = 3 by norm_num, show 935 + 932 = 1867 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 936) (r := 931) (by norm_num) (by norm_num)
      (by rw [show 936 - 931 = 5 by norm_num, show 936 + 931 = 1867 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 937) (r := 934) (by norm_num) (by norm_num)
      (by rw [show 937 - 934 = 3 by norm_num, show 937 + 934 = 1871 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 938) (r := 935) (by norm_num) (by norm_num)
      (by rw [show 938 - 935 = 3 by norm_num, show 938 + 935 = 1873 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 939) (r := 934) (by norm_num) (by norm_num)
      (by rw [show 939 - 934 = 5 by norm_num, show 939 + 934 = 1873 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 940) (r := 937) (by norm_num) (by norm_num)
      (by rw [show 940 - 937 = 3 by norm_num, show 940 + 937 = 1877 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 941) (r := 938) (by norm_num) (by norm_num)
      (by rw [show 941 - 938 = 3 by norm_num, show 941 + 938 = 1879 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 942) (r := 937) (by norm_num) (by norm_num)
      (by rw [show 942 - 937 = 5 by norm_num, show 942 + 937 = 1879 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 943) (r := 936) (by norm_num) (by norm_num)
      (by rw [show 943 - 936 = 7 by norm_num, show 943 + 936 = 1879 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 944) (r := 933) (by norm_num) (by norm_num)
      (by rw [show 944 - 933 = 11 by norm_num, show 944 + 933 = 1877 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 945) (r := 934) (by norm_num) (by norm_num)
      (by rw [show 945 - 934 = 11 by norm_num, show 945 + 934 = 1879 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 946) (r := 943) (by norm_num) (by norm_num)
      (by rw [show 946 - 943 = 3 by norm_num, show 946 + 943 = 1889 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 947) (r := 942) (by norm_num) (by norm_num)
      (by rw [show 947 - 942 = 5 by norm_num, show 947 + 942 = 1889 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 948) (r := 941) (by norm_num) (by norm_num)
      (by rw [show 948 - 941 = 7 by norm_num, show 948 + 941 = 1889 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 949) (r := 930) (by norm_num) (by norm_num)
      (by rw [show 949 - 930 = 19 by norm_num, show 949 + 930 = 1879 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 950) (r := 939) (by norm_num) (by norm_num)
      (by rw [show 950 - 939 = 11 by norm_num, show 950 + 939 = 1889 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 951) (r := 938) (by norm_num) (by norm_num)
      (by rw [show 951 - 938 = 13 by norm_num, show 951 + 938 = 1889 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 952) (r := 949) (by norm_num) (by norm_num)
      (by rw [show 952 - 949 = 3 by norm_num, show 952 + 949 = 1901 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 953) (r := 948) (by norm_num) (by norm_num)
      (by rw [show 953 - 948 = 5 by norm_num, show 953 + 948 = 1901 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 954) (r := 947) (by norm_num) (by norm_num)
      (by rw [show 954 - 947 = 7 by norm_num, show 954 + 947 = 1901 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 955) (r := 952) (by norm_num) (by norm_num)
      (by rw [show 955 - 952 = 3 by norm_num, show 955 + 952 = 1907 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 956) (r := 951) (by norm_num) (by norm_num)
      (by rw [show 956 - 951 = 5 by norm_num, show 956 + 951 = 1907 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 957) (r := 950) (by norm_num) (by norm_num)
      (by rw [show 957 - 950 = 7 by norm_num, show 957 + 950 = 1907 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 958) (r := 955) (by norm_num) (by norm_num)
      (by rw [show 958 - 955 = 3 by norm_num, show 958 + 955 = 1913 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 959) (r := 954) (by norm_num) (by norm_num)
      (by rw [show 959 - 954 = 5 by norm_num, show 959 + 954 = 1913 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 960) (r := 953) (by norm_num) (by norm_num)
      (by rw [show 960 - 953 = 7 by norm_num, show 960 + 953 = 1913 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 961) (r := 918) (by norm_num) (by norm_num)
      (by rw [show 961 - 918 = 43 by norm_num, show 961 + 918 = 1879 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 962) (r := 951) (by norm_num) (by norm_num)
      (by rw [show 962 - 951 = 11 by norm_num, show 962 + 951 = 1913 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 963) (r := 950) (by norm_num) (by norm_num)
      (by rw [show 963 - 950 = 13 by norm_num, show 963 + 950 = 1913 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 964) (r := 903) (by norm_num) (by norm_num)
      (by rw [show 964 - 903 = 61 by norm_num, show 964 + 903 = 1867 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 965) (r := 948) (by norm_num) (by norm_num)
      (by rw [show 965 - 948 = 17 by norm_num, show 965 + 948 = 1913 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 966) (r := 947) (by norm_num) (by norm_num)
      (by rw [show 966 - 947 = 19 by norm_num, show 966 + 947 = 1913 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 967) (r := 964) (by norm_num) (by norm_num)
      (by rw [show 967 - 964 = 3 by norm_num, show 967 + 964 = 1931 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 968) (r := 965) (by norm_num) (by norm_num)
      (by rw [show 968 - 965 = 3 by norm_num, show 968 + 965 = 1933 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 969) (r := 964) (by norm_num) (by norm_num)
      (by rw [show 969 - 964 = 5 by norm_num, show 969 + 964 = 1933 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 970) (r := 963) (by norm_num) (by norm_num)
      (by rw [show 970 - 963 = 7 by norm_num, show 970 + 963 = 1933 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 971) (r := 960) (by norm_num) (by norm_num)
      (by rw [show 971 - 960 = 11 by norm_num, show 971 + 960 = 1931 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 972) (r := 961) (by norm_num) (by norm_num)
      (by rw [show 972 - 961 = 11 by norm_num, show 972 + 961 = 1933 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 973) (r := 960) (by norm_num) (by norm_num)
      (by rw [show 973 - 960 = 13 by norm_num, show 973 + 960 = 1933 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 974) (r := 957) (by norm_num) (by norm_num)
      (by rw [show 974 - 957 = 17 by norm_num, show 974 + 957 = 1931 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 975) (r := 958) (by norm_num) (by norm_num)
      (by rw [show 975 - 958 = 17 by norm_num, show 975 + 958 = 1933 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 976) (r := 973) (by norm_num) (by norm_num)
      (by rw [show 976 - 973 = 3 by norm_num, show 976 + 973 = 1949 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 977) (r := 974) (by norm_num) (by norm_num)
      (by rw [show 977 - 974 = 3 by norm_num, show 977 + 974 = 1951 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 978) (r := 973) (by norm_num) (by norm_num)
      (by rw [show 978 - 973 = 5 by norm_num, show 978 + 973 = 1951 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 979) (r := 972) (by norm_num) (by norm_num)
      (by rw [show 979 - 972 = 7 by norm_num, show 979 + 972 = 1951 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 980) (r := 969) (by norm_num) (by norm_num)
      (by rw [show 980 - 969 = 11 by norm_num, show 980 + 969 = 1949 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 981) (r := 970) (by norm_num) (by norm_num)
      (by rw [show 981 - 970 = 11 by norm_num, show 981 + 970 = 1951 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 982) (r := 969) (by norm_num) (by norm_num)
      (by rw [show 982 - 969 = 13 by norm_num, show 982 + 969 = 1951 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 983) (r := 966) (by norm_num) (by norm_num)
      (by rw [show 983 - 966 = 17 by norm_num, show 983 + 966 = 1949 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 984) (r := 967) (by norm_num) (by norm_num)
      (by rw [show 984 - 967 = 17 by norm_num, show 984 + 967 = 1951 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 985) (r := 966) (by norm_num) (by norm_num)
      (by rw [show 985 - 966 = 19 by norm_num, show 985 + 966 = 1951 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 986) (r := 963) (by norm_num) (by norm_num)
      (by rw [show 986 - 963 = 23 by norm_num, show 986 + 963 = 1949 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 987) (r := 964) (by norm_num) (by norm_num)
      (by rw [show 987 - 964 = 23 by norm_num, show 987 + 964 = 1951 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 988) (r := 985) (by norm_num) (by norm_num)
      (by rw [show 988 - 985 = 3 by norm_num, show 988 + 985 = 1973 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 989) (r := 984) (by norm_num) (by norm_num)
      (by rw [show 989 - 984 = 5 by norm_num, show 989 + 984 = 1973 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 990) (r := 983) (by norm_num) (by norm_num)
      (by rw [show 990 - 983 = 7 by norm_num, show 990 + 983 = 1973 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 991) (r := 988) (by norm_num) (by norm_num)
      (by rw [show 991 - 988 = 3 by norm_num, show 991 + 988 = 1979 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 992) (r := 987) (by norm_num) (by norm_num)
      (by rw [show 992 - 987 = 5 by norm_num, show 992 + 987 = 1979 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 993) (r := 986) (by norm_num) (by norm_num)
      (by rw [show 993 - 986 = 7 by norm_num, show 993 + 986 = 1979 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 994) (r := 957) (by norm_num) (by norm_num)
      (by rw [show 994 - 957 = 37 by norm_num, show 994 + 957 = 1951 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 995) (r := 992) (by norm_num) (by norm_num)
      (by rw [show 995 - 992 = 3 by norm_num, show 995 + 992 = 1987 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 996) (r := 991) (by norm_num) (by norm_num)
      (by rw [show 996 - 991 = 5 by norm_num, show 996 + 991 = 1987 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 997) (r := 990) (by norm_num) (by norm_num)
      (by rw [show 997 - 990 = 7 by norm_num, show 997 + 990 = 1987 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 998) (r := 995) (by norm_num) (by norm_num)
      (by rw [show 998 - 995 = 3 by norm_num, show 998 + 995 = 1993 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 999) (r := 994) (by norm_num) (by norm_num)
      (by rw [show 999 - 994 = 5 by norm_num, show 999 + 994 = 1993 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])
  · exact Aux.a_ne_zero_of_witness (n := 1000) (r := 997) (by norm_num) (by norm_num)
      (by rw [show 1000 - 997 = 3 by norm_num, show 1000 + 997 = 1997 by norm_num,
              Aux.sig_prime (by norm_num), Aux.sig_prime (by norm_num)])


lemma base : ∀ n : ℕ, 3 < n → n ≤ 1000 → OMA.S_oeis_a093489.a n ≠ 0 := by
  intro n hn hN
  rcases Nat.lt_or_ge n 104 with h1 | h1
  · exact base_1 n (by omega) (by omega)
  rcases Nat.lt_or_ge n 204 with h2 | h2
  · exact base_2 n (by omega) (by omega)
  rcases Nat.lt_or_ge n 304 with h3 | h3
  · exact base_3 n (by omega) (by omega)
  rcases Nat.lt_or_ge n 404 with h4 | h4
  · exact base_4 n (by omega) (by omega)
  rcases Nat.lt_or_ge n 504 with h5 | h5
  · exact base_5 n (by omega) (by omega)
  rcases Nat.lt_or_ge n 604 with h6 | h6
  · exact base_6 n (by omega) (by omega)
  rcases Nat.lt_or_ge n 704 with h7 | h7
  · exact base_7 n (by omega) (by omega)
  rcases Nat.lt_or_ge n 804 with h8 | h8
  · exact base_8 n (by omega) (by omega)
  rcases Nat.lt_or_ge n 904 with h9 | h9
  · exact base_9 n (by omega) (by omega)
  · exact base_10 n (by omega) hN

/-- The zero case of part (2): `H1` confines vanishing terms to `n ≤ 1000`. -/
lemma zero_set_finite (h1 : H1) : {n : ℕ | OMA.S_oeis_a093489.a n = 0}.Finite := by
  refine Set.Finite.subset (Set.finite_Iio 1001) ?_
  intro n hn
  simp only [Set.mem_setOf_eq] at hn
  simp only [Set.mem_Iio]
  by_contra h
  exact h1 n (by omega) hn

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a093489.main := by
  intro h1 h2
  refine ⟨?_, ?_⟩
  · intro n hn
    by_cases hN : n ≤ 1000
    · exact base n hn hN
    · exact h1 n (by omega)
  · intro k
    rcases Nat.eq_zero_or_pos k with hk | hk
    · subst hk
      exact zero_set_finite h1
    · exact h2 k hk

end OMA.R_oeis_a093489_R1
