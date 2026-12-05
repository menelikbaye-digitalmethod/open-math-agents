import OMAStatements.S_oeis_a387760
import Mathlib

/-!
# Reduction of the OEIS A387760 conjecture

The conjecture is the statement that the only `k` for which both
`64 * 3 ^ k - 1` and `64 * 3 ^ k + 1` are prime are `k = 1` (giving the pair
191, 193) and `k = 7` (giving 139967, 139969).

The conjecture is split at the horizon `k = 256`.  The finite half, hypothesis
`H1`, is proved outright below: for every `k <= 256` other than 1 and 7 an explicit
prime divisor of `64 * 3 ^ k - 1` or of `64 * 3 ^ k + 1` is exhibited, and the
divisibility is decided by the kernel.  The unbounded half, hypothesis `H2`, is
left open.  A covering-congruence argument cannot settle it: for any finite set of
primes, roughly fifteen to twenty percent of the residues modulo the resulting
period are never covered, so no finite covering of all `k` exists.
-/

namespace OMA.R_oeis_a387760_R1

def H1 : Prop := ∀ k : Nat, k ≤ 256 →
  (((64 * 3 ^ k - 1).Prime ∧ (64 * 3 ^ k + 1).Prime) ↔ k ∈ ({1, 7} : Set Nat))

def H2 : Prop := ∀ k : Nat, 256 < k →
  ¬ ((64 * 3 ^ k - 1).Prime ∧ (64 * 3 ^ k + 1).Prime)

lemma fail_minus (k p : Nat) (hp : 2 ≤ p) (hpk : p < 64 * 3 ^ k - 1)
    (hd : p ∣ 64 * 3 ^ k - 1) :
    ¬ ((64 * 3 ^ k - 1).Prime ∧ (64 * 3 ^ k + 1).Prime) :=
  fun h => Nat.not_prime_of_dvd_of_lt hd hp hpk h.1

lemma fail_plus (k p : Nat) (hp : 2 ≤ p) (hpk : p < 64 * 3 ^ k + 1)
    (hd : p ∣ 64 * 3 ^ k + 1) :
    ¬ ((64 * 3 ^ k - 1).Prime ∧ (64 * 3 ^ k + 1).Prime) :=
  fun h => Nat.not_prime_of_dvd_of_lt hd hp hpk h.2

lemma ck0 : ¬ ((64 * 3 ^ 0 - 1).Prime ∧ (64 * 3 ^ 0 + 1).Prime) :=
  fail_minus 0 3 (by norm_num) (by decide) (by decide)
lemma ck2 : ¬ ((64 * 3 ^ 2 - 1).Prime ∧ (64 * 3 ^ 2 + 1).Prime) :=
  fail_minus 2 5 (by norm_num) (by decide) (by decide)
lemma ck3 : ¬ ((64 * 3 ^ 3 - 1).Prime ∧ (64 * 3 ^ 3 + 1).Prime) :=
  fail_plus 3 7 (by norm_num) (by decide) (by decide)
lemma ck4 : ¬ ((64 * 3 ^ 4 - 1).Prime ∧ (64 * 3 ^ 4 + 1).Prime) :=
  fail_plus 4 5 (by norm_num) (by decide) (by decide)
lemma ck5 : ¬ ((64 * 3 ^ 5 - 1).Prime ∧ (64 * 3 ^ 5 + 1).Prime) :=
  fail_plus 5 103 (by norm_num) (by decide) (by decide)
lemma ck6 : ¬ ((64 * 3 ^ 6 - 1).Prime ∧ (64 * 3 ^ 6 + 1).Prime) :=
  fail_minus 6 5 (by norm_num) (by decide) (by decide)
lemma ck8 : ¬ ((64 * 3 ^ 8 - 1).Prime ∧ (64 * 3 ^ 8 + 1).Prime) :=
  fail_plus 8 5 (by norm_num) (by decide) (by decide)
lemma ck9 : ¬ ((64 * 3 ^ 9 - 1).Prime ∧ (64 * 3 ^ 9 + 1).Prime) :=
  fail_plus 9 7 (by norm_num) (by decide) (by decide)
lemma ck10 : ¬ ((64 * 3 ^ 10 - 1).Prime ∧ (64 * 3 ^ 10 + 1).Prime) :=
  fail_minus 10 5 (by norm_num) (by decide) (by decide)
lemma ck11 : ¬ ((64 * 3 ^ 11 - 1).Prime ∧ (64 * 3 ^ 11 + 1).Prime) :=
  fail_minus 11 839 (by norm_num) (by decide) (by decide)
lemma ck12 : ¬ ((64 * 3 ^ 12 - 1).Prime ∧ (64 * 3 ^ 12 + 1).Prime) :=
  fail_plus 12 5 (by norm_num) (by decide) (by decide)
lemma ck13 : ¬ ((64 * 3 ^ 13 - 1).Prime ∧ (64 * 3 ^ 13 + 1).Prime) :=
  fail_minus 13 11 (by norm_num) (by decide) (by decide)
lemma ck14 : ¬ ((64 * 3 ^ 14 - 1).Prime ∧ (64 * 3 ^ 14 + 1).Prime) :=
  fail_minus 14 5 (by norm_num) (by decide) (by decide)
lemma ck15 : ¬ ((64 * 3 ^ 15 - 1).Prime ∧ (64 * 3 ^ 15 + 1).Prime) :=
  fail_plus 15 7 (by norm_num) (by decide) (by decide)
lemma ck16 : ¬ ((64 * 3 ^ 16 - 1).Prime ∧ (64 * 3 ^ 16 + 1).Prime) :=
  fail_plus 16 5 (by norm_num) (by decide) (by decide)
lemma ck17 : ¬ ((64 * 3 ^ 17 - 1).Prime ∧ (64 * 3 ^ 17 + 1).Prime) :=
  fail_minus 17 83 (by norm_num) (by decide) (by decide)
lemma ck18 : ¬ ((64 * 3 ^ 18 - 1).Prime ∧ (64 * 3 ^ 18 + 1).Prime) :=
  fail_minus 18 5 (by norm_num) (by decide) (by decide)
lemma ck19 : ¬ ((64 * 3 ^ 19 - 1).Prime ∧ (64 * 3 ^ 19 + 1).Prime) :=
  fail_minus 19 61 (by norm_num) (by decide) (by decide)
lemma ck20 : ¬ ((64 * 3 ^ 20 - 1).Prime ∧ (64 * 3 ^ 20 + 1).Prime) :=
  fail_plus 20 5 (by norm_num) (by decide) (by decide)
lemma ck21 : ¬ ((64 * 3 ^ 21 - 1).Prime ∧ (64 * 3 ^ 21 + 1).Prime) :=
  fail_plus 21 7 (by norm_num) (by decide) (by decide)
lemma ck22 : ¬ ((64 * 3 ^ 22 - 1).Prime ∧ (64 * 3 ^ 22 + 1).Prime) :=
  fail_minus 22 5 (by norm_num) (by decide) (by decide)
lemma ck23 : ¬ ((64 * 3 ^ 23 - 1).Prime ∧ (64 * 3 ^ 23 + 1).Prime) :=
  fail_minus 23 11 (by norm_num) (by decide) (by decide)
lemma ck24 : ¬ ((64 * 3 ^ 24 - 1).Prime ∧ (64 * 3 ^ 24 + 1).Prime) :=
  fail_plus 24 5 (by norm_num) (by decide) (by decide)
lemma ck25 : ¬ ((64 * 3 ^ 25 - 1).Prime ∧ (64 * 3 ^ 25 + 1).Prime) :=
  fail_minus 25 193 (by norm_num) (by decide) (by decide)
lemma ck26 : ¬ ((64 * 3 ^ 26 - 1).Prime ∧ (64 * 3 ^ 26 + 1).Prime) :=
  fail_minus 26 5 (by norm_num) (by decide) (by decide)
lemma ck27 : ¬ ((64 * 3 ^ 27 - 1).Prime ∧ (64 * 3 ^ 27 + 1).Prime) :=
  fail_plus 27 7 (by norm_num) (by decide) (by decide)
lemma ck28 : ¬ ((64 * 3 ^ 28 - 1).Prime ∧ (64 * 3 ^ 28 + 1).Prime) :=
  fail_plus 28 5 (by norm_num) (by decide) (by decide)
lemma ck29 : ¬ ((64 * 3 ^ 29 - 1).Prime ∧ (64 * 3 ^ 29 + 1).Prime) :=
  fail_minus 29 61 (by norm_num) (by decide) (by decide)
lemma ck30 : ¬ ((64 * 3 ^ 30 - 1).Prime ∧ (64 * 3 ^ 30 + 1).Prime) :=
  fail_minus 30 5 (by norm_num) (by decide) (by decide)
lemma ck31 : ¬ ((64 * 3 ^ 31 - 1).Prime ∧ (64 * 3 ^ 31 + 1).Prime) :=
  fail_minus 31 167 (by norm_num) (by decide) (by decide)
lemma ck32 : ¬ ((64 * 3 ^ 32 - 1).Prime ∧ (64 * 3 ^ 32 + 1).Prime) :=
  fail_plus 32 5 (by norm_num) (by decide) (by decide)
lemma ck33 : ¬ ((64 * 3 ^ 33 - 1).Prime ∧ (64 * 3 ^ 33 + 1).Prime) :=
  fail_plus 33 7 (by norm_num) (by decide) (by decide)
lemma ck34 : ¬ ((64 * 3 ^ 34 - 1).Prime ∧ (64 * 3 ^ 34 + 1).Prime) :=
  fail_minus 34 5 (by norm_num) (by decide) (by decide)
lemma ck35 : ¬ ((64 * 3 ^ 35 - 1).Prime ∧ (64 * 3 ^ 35 + 1).Prime) :=
  fail_minus 35 23 (by norm_num) (by decide) (by decide)
lemma ck36 : ¬ ((64 * 3 ^ 36 - 1).Prime ∧ (64 * 3 ^ 36 + 1).Prime) :=
  fail_plus 36 5 (by norm_num) (by decide) (by decide)
lemma ck37 : ¬ ((64 * 3 ^ 37 - 1).Prime ∧ (64 * 3 ^ 37 + 1).Prime) :=
  fail_minus 37 59 (by norm_num) (by decide) (by decide)
lemma ck38 : ¬ ((64 * 3 ^ 38 - 1).Prime ∧ (64 * 3 ^ 38 + 1).Prime) :=
  fail_minus 38 5 (by norm_num) (by decide) (by decide)
lemma ck39 : ¬ ((64 * 3 ^ 39 - 1).Prime ∧ (64 * 3 ^ 39 + 1).Prime) :=
  fail_plus 39 7 (by norm_num) (by decide) (by decide)
lemma ck40 : ¬ ((64 * 3 ^ 40 - 1).Prime ∧ (64 * 3 ^ 40 + 1).Prime) :=
  fail_plus 40 5 (by norm_num) (by decide) (by decide)
lemma ck41 : ¬ ((64 * 3 ^ 41 - 1).Prime ∧ (64 * 3 ^ 41 + 1).Prime) :=
  fail_minus 41 193 (by norm_num) (by decide) (by decide)
lemma ck42 : ¬ ((64 * 3 ^ 42 - 1).Prime ∧ (64 * 3 ^ 42 + 1).Prime) :=
  fail_minus 42 5 (by norm_num) (by decide) (by decide)
lemma ck43 : ¬ ((64 * 3 ^ 43 - 1).Prime ∧ (64 * 3 ^ 43 + 1).Prime) :=
  fail_minus 43 11 (by norm_num) (by decide) (by decide)
lemma ck44 : ¬ ((64 * 3 ^ 44 - 1).Prime ∧ (64 * 3 ^ 44 + 1).Prime) :=
  fail_plus 44 5 (by norm_num) (by decide) (by decide)
lemma ck45 : ¬ ((64 * 3 ^ 45 - 1).Prime ∧ (64 * 3 ^ 45 + 1).Prime) :=
  fail_plus 45 7 (by norm_num) (by decide) (by decide)
lemma ck46 : ¬ ((64 * 3 ^ 46 - 1).Prime ∧ (64 * 3 ^ 46 + 1).Prime) :=
  fail_minus 46 5 (by norm_num) (by decide) (by decide)
lemma ck47 : ¬ ((64 * 3 ^ 47 - 1).Prime ∧ (64 * 3 ^ 47 + 1).Prime) :=
  fail_plus 47 1117 (by norm_num) (by decide) (by decide)
lemma ck48 : ¬ ((64 * 3 ^ 48 - 1).Prime ∧ (64 * 3 ^ 48 + 1).Prime) :=
  fail_plus 48 5 (by norm_num) (by decide) (by decide)
lemma ck49 : ¬ ((64 * 3 ^ 49 - 1).Prime ∧ (64 * 3 ^ 49 + 1).Prime) :=
  fail_minus 49 61 (by norm_num) (by decide) (by decide)
lemma ck50 : ¬ ((64 * 3 ^ 50 - 1).Prime ∧ (64 * 3 ^ 50 + 1).Prime) :=
  fail_minus 50 5 (by norm_num) (by decide) (by decide)
lemma ck51 : ¬ ((64 * 3 ^ 51 - 1).Prime ∧ (64 * 3 ^ 51 + 1).Prime) :=
  fail_plus 51 7 (by norm_num) (by decide) (by decide)
lemma ck52 : ¬ ((64 * 3 ^ 52 - 1).Prime ∧ (64 * 3 ^ 52 + 1).Prime) :=
  fail_plus 52 5 (by norm_num) (by decide) (by decide)
lemma ck53 : ¬ ((64 * 3 ^ 53 - 1).Prime ∧ (64 * 3 ^ 53 + 1).Prime) :=
  fail_minus 53 11 (by norm_num) (by decide) (by decide)
lemma ck54 : ¬ ((64 * 3 ^ 54 - 1).Prime ∧ (64 * 3 ^ 54 + 1).Prime) :=
  fail_minus 54 5 (by norm_num) (by decide) (by decide)
lemma ck55 : ¬ ((64 * 3 ^ 55 - 1).Prime ∧ (64 * 3 ^ 55 + 1).Prime) :=
  fail_plus 55 151 (by norm_num) (by decide) (by decide)
lemma ck56 : ¬ ((64 * 3 ^ 56 - 1).Prime ∧ (64 * 3 ^ 56 + 1).Prime) :=
  fail_plus 56 5 (by norm_num) (by decide) (by decide)
lemma ck57 : ¬ ((64 * 3 ^ 57 - 1).Prime ∧ (64 * 3 ^ 57 + 1).Prime) :=
  fail_plus 57 7 (by norm_num) (by decide) (by decide)
lemma ck58 : ¬ ((64 * 3 ^ 58 - 1).Prime ∧ (64 * 3 ^ 58 + 1).Prime) :=
  fail_minus 58 5 (by norm_num) (by decide) (by decide)
lemma ck59 : ¬ ((64 * 3 ^ 59 - 1).Prime ∧ (64 * 3 ^ 59 + 1).Prime) :=
  fail_minus 59 47 (by norm_num) (by decide) (by decide)
lemma ck60 : ¬ ((64 * 3 ^ 60 - 1).Prime ∧ (64 * 3 ^ 60 + 1).Prime) :=
  fail_plus 60 5 (by norm_num) (by decide) (by decide)
lemma ck61 : ¬ ((64 * 3 ^ 61 - 1).Prime ∧ (64 * 3 ^ 61 + 1).Prime) :=
  fail_minus 61 7177 (by norm_num) (by decide) (by decide)
lemma ck62 : ¬ ((64 * 3 ^ 62 - 1).Prime ∧ (64 * 3 ^ 62 + 1).Prime) :=
  fail_minus 62 5 (by norm_num) (by decide) (by decide)
lemma ck63 : ¬ ((64 * 3 ^ 63 - 1).Prime ∧ (64 * 3 ^ 63 + 1).Prime) :=
  fail_plus 63 7 (by norm_num) (by decide) (by decide)
lemma ck64 : ¬ ((64 * 3 ^ 64 - 1).Prime ∧ (64 * 3 ^ 64 + 1).Prime) :=
  fail_plus 64 5 (by norm_num) (by decide) (by decide)
lemma ck65 : ¬ ((64 * 3 ^ 65 - 1).Prime ∧ (64 * 3 ^ 65 + 1).Prime) :=
  fail_plus 65 67 (by norm_num) (by decide) (by decide)
lemma ck66 : ¬ ((64 * 3 ^ 66 - 1).Prime ∧ (64 * 3 ^ 66 + 1).Prime) :=
  fail_minus 66 5 (by norm_num) (by decide) (by decide)
lemma ck67 : ¬ ((64 * 3 ^ 67 - 1).Prime ∧ (64 * 3 ^ 67 + 1).Prime) :=
  fail_plus 67 991 (by norm_num) (by decide) (by decide)
lemma ck68 : ¬ ((64 * 3 ^ 68 - 1).Prime ∧ (64 * 3 ^ 68 + 1).Prime) :=
  fail_plus 68 5 (by norm_num) (by decide) (by decide)
lemma ck69 : ¬ ((64 * 3 ^ 69 - 1).Prime ∧ (64 * 3 ^ 69 + 1).Prime) :=
  fail_plus 69 7 (by norm_num) (by decide) (by decide)
lemma ck70 : ¬ ((64 * 3 ^ 70 - 1).Prime ∧ (64 * 3 ^ 70 + 1).Prime) :=
  fail_minus 70 5 (by norm_num) (by decide) (by decide)
lemma ck71 : ¬ ((64 * 3 ^ 71 - 1).Prime ∧ (64 * 3 ^ 71 + 1).Prime) :=
  fail_minus 71 419 (by norm_num) (by decide) (by decide)
lemma ck72 : ¬ ((64 * 3 ^ 72 - 1).Prime ∧ (64 * 3 ^ 72 + 1).Prime) :=
  fail_plus 72 5 (by norm_num) (by decide) (by decide)
lemma ck73 : ¬ ((64 * 3 ^ 73 - 1).Prime ∧ (64 * 3 ^ 73 + 1).Prime) :=
  fail_minus 73 11 (by norm_num) (by decide) (by decide)
lemma ck74 : ¬ ((64 * 3 ^ 74 - 1).Prime ∧ (64 * 3 ^ 74 + 1).Prime) :=
  fail_minus 74 5 (by norm_num) (by decide) (by decide)
lemma ck75 : ¬ ((64 * 3 ^ 75 - 1).Prime ∧ (64 * 3 ^ 75 + 1).Prime) :=
  fail_plus 75 7 (by norm_num) (by decide) (by decide)
lemma ck76 : ¬ ((64 * 3 ^ 76 - 1).Prime ∧ (64 * 3 ^ 76 + 1).Prime) :=
  fail_plus 76 5 (by norm_num) (by decide) (by decide)
lemma ck77 : ¬ ((64 * 3 ^ 77 - 1).Prime ∧ (64 * 3 ^ 77 + 1).Prime) :=
  fail_plus 77 1321 (by norm_num) (by decide) (by decide)
lemma ck78 : ¬ ((64 * 3 ^ 78 - 1).Prime ∧ (64 * 3 ^ 78 + 1).Prime) :=
  fail_minus 78 5 (by norm_num) (by decide) (by decide)
lemma ck79 : ¬ ((64 * 3 ^ 79 - 1).Prime ∧ (64 * 3 ^ 79 + 1).Prime) :=
  fail_minus 79 23 (by norm_num) (by decide) (by decide)
lemma ck80 : ¬ ((64 * 3 ^ 80 - 1).Prime ∧ (64 * 3 ^ 80 + 1).Prime) :=
  fail_plus 80 5 (by norm_num) (by decide) (by decide)
lemma ck81 : ¬ ((64 * 3 ^ 81 - 1).Prime ∧ (64 * 3 ^ 81 + 1).Prime) :=
  fail_plus 81 7 (by norm_num) (by decide) (by decide)
lemma ck82 : ¬ ((64 * 3 ^ 82 - 1).Prime ∧ (64 * 3 ^ 82 + 1).Prime) :=
  fail_minus 82 5 (by norm_num) (by decide) (by decide)
lemma ck83 : ¬ ((64 * 3 ^ 83 - 1).Prime ∧ (64 * 3 ^ 83 + 1).Prime) :=
  fail_minus 83 11 (by norm_num) (by decide) (by decide)
lemma ck84 : ¬ ((64 * 3 ^ 84 - 1).Prime ∧ (64 * 3 ^ 84 + 1).Prime) :=
  fail_plus 84 5 (by norm_num) (by decide) (by decide)
lemma ck85 : ¬ ((64 * 3 ^ 85 - 1).Prime ∧ (64 * 3 ^ 85 + 1).Prime) :=
  fail_plus 85 727 (by norm_num) (by decide) (by decide)
lemma ck86 : ¬ ((64 * 3 ^ 86 - 1).Prime ∧ (64 * 3 ^ 86 + 1).Prime) :=
  fail_minus 86 5 (by norm_num) (by decide) (by decide)
lemma ck87 : ¬ ((64 * 3 ^ 87 - 1).Prime ∧ (64 * 3 ^ 87 + 1).Prime) :=
  fail_plus 87 7 (by norm_num) (by decide) (by decide)
lemma ck88 : ¬ ((64 * 3 ^ 88 - 1).Prime ∧ (64 * 3 ^ 88 + 1).Prime) :=
  fail_plus 88 5 (by norm_num) (by decide) (by decide)
lemma ck89 : ¬ ((64 * 3 ^ 89 - 1).Prime ∧ (64 * 3 ^ 89 + 1).Prime) :=
  fail_minus 89 61 (by norm_num) (by decide) (by decide)
lemma ck90 : ¬ ((64 * 3 ^ 90 - 1).Prime ∧ (64 * 3 ^ 90 + 1).Prime) :=
  fail_minus 90 5 (by norm_num) (by decide) (by decide)
lemma ck91 : ¬ ((64 * 3 ^ 91 - 1).Prime ∧ (64 * 3 ^ 91 + 1).Prime) :=
  fail_plus 91 245149 (by norm_num) (by decide) (by decide)
lemma ck92 : ¬ ((64 * 3 ^ 92 - 1).Prime ∧ (64 * 3 ^ 92 + 1).Prime) :=
  fail_plus 92 5 (by norm_num) (by decide) (by decide)
lemma ck93 : ¬ ((64 * 3 ^ 93 - 1).Prime ∧ (64 * 3 ^ 93 + 1).Prime) :=
  fail_plus 93 7 (by norm_num) (by decide) (by decide)
lemma ck94 : ¬ ((64 * 3 ^ 94 - 1).Prime ∧ (64 * 3 ^ 94 + 1).Prime) :=
  fail_minus 94 5 (by norm_num) (by decide) (by decide)
lemma ck95 : ¬ ((64 * 3 ^ 95 - 1).Prime ∧ (64 * 3 ^ 95 + 1).Prime) :=
  fail_minus 95 59 (by norm_num) (by decide) (by decide)
lemma ck96 : ¬ ((64 * 3 ^ 96 - 1).Prime ∧ (64 * 3 ^ 96 + 1).Prime) :=
  fail_plus 96 5 (by norm_num) (by decide) (by decide)
lemma ck97 : ¬ ((64 * 3 ^ 97 - 1).Prime ∧ (64 * 3 ^ 97 + 1).Prime) :=
  fail_plus 97 193 (by norm_num) (by decide) (by decide)
lemma ck98 : ¬ ((64 * 3 ^ 98 - 1).Prime ∧ (64 * 3 ^ 98 + 1).Prime) :=
  fail_minus 98 5 (by norm_num) (by decide) (by decide)
lemma ck99 : ¬ ((64 * 3 ^ 99 - 1).Prime ∧ (64 * 3 ^ 99 + 1).Prime) :=
  fail_plus 99 7 (by norm_num) (by decide) (by decide)
lemma ck100 : ¬ ((64 * 3 ^ 100 - 1).Prime ∧ (64 * 3 ^ 100 + 1).Prime) :=
  fail_plus 100 5 (by norm_num) (by decide) (by decide)
lemma ck101 : ¬ ((64 * 3 ^ 101 - 1).Prime ∧ (64 * 3 ^ 101 + 1).Prime) :=
  fail_minus 101 23 (by norm_num) (by decide) (by decide)
lemma ck102 : ¬ ((64 * 3 ^ 102 - 1).Prime ∧ (64 * 3 ^ 102 + 1).Prime) :=
  fail_minus 102 5 (by norm_num) (by decide) (by decide)
lemma ck103 : ¬ ((64 * 3 ^ 103 - 1).Prime ∧ (64 * 3 ^ 103 + 1).Prime) :=
  fail_minus 103 11 (by norm_num) (by decide) (by decide)
lemma ck104 : ¬ ((64 * 3 ^ 104 - 1).Prime ∧ (64 * 3 ^ 104 + 1).Prime) :=
  fail_plus 104 5 (by norm_num) (by decide) (by decide)
lemma ck105 : ¬ ((64 * 3 ^ 105 - 1).Prime ∧ (64 * 3 ^ 105 + 1).Prime) :=
  fail_plus 105 7 (by norm_num) (by decide) (by decide)
lemma ck106 : ¬ ((64 * 3 ^ 106 - 1).Prime ∧ (64 * 3 ^ 106 + 1).Prime) :=
  fail_minus 106 5 (by norm_num) (by decide) (by decide)
lemma ck107 : ¬ ((64 * 3 ^ 107 - 1).Prime ∧ (64 * 3 ^ 107 + 1).Prime) :=
  fail_plus 107 103 (by norm_num) (by decide) (by decide)
lemma ck108 : ¬ ((64 * 3 ^ 108 - 1).Prime ∧ (64 * 3 ^ 108 + 1).Prime) :=
  fail_plus 108 5 (by norm_num) (by decide) (by decide)
lemma ck109 : ¬ ((64 * 3 ^ 109 - 1).Prime ∧ (64 * 3 ^ 109 + 1).Prime) :=
  fail_minus 109 61 (by norm_num) (by decide) (by decide)
lemma ck110 : ¬ ((64 * 3 ^ 110 - 1).Prime ∧ (64 * 3 ^ 110 + 1).Prime) :=
  fail_minus 110 5 (by norm_num) (by decide) (by decide)
lemma ck111 : ¬ ((64 * 3 ^ 111 - 1).Prime ∧ (64 * 3 ^ 111 + 1).Prime) :=
  fail_plus 111 7 (by norm_num) (by decide) (by decide)
lemma ck112 : ¬ ((64 * 3 ^ 112 - 1).Prime ∧ (64 * 3 ^ 112 + 1).Prime) :=
  fail_plus 112 5 (by norm_num) (by decide) (by decide)
lemma ck113 : ¬ ((64 * 3 ^ 113 - 1).Prime ∧ (64 * 3 ^ 113 + 1).Prime) :=
  fail_minus 113 11 (by norm_num) (by decide) (by decide)
lemma ck114 : ¬ ((64 * 3 ^ 114 - 1).Prime ∧ (64 * 3 ^ 114 + 1).Prime) :=
  fail_minus 114 5 (by norm_num) (by decide) (by decide)
lemma ck115 : ¬ ((64 * 3 ^ 115 - 1).Prime ∧ (64 * 3 ^ 115 + 1).Prime) :=
  fail_minus 115 107 (by norm_num) (by decide) (by decide)
lemma ck116 : ¬ ((64 * 3 ^ 116 - 1).Prime ∧ (64 * 3 ^ 116 + 1).Prime) :=
  fail_plus 116 5 (by norm_num) (by decide) (by decide)
lemma ck117 : ¬ ((64 * 3 ^ 117 - 1).Prime ∧ (64 * 3 ^ 117 + 1).Prime) :=
  fail_plus 117 7 (by norm_num) (by decide) (by decide)
lemma ck118 : ¬ ((64 * 3 ^ 118 - 1).Prime ∧ (64 * 3 ^ 118 + 1).Prime) :=
  fail_minus 118 5 (by norm_num) (by decide) (by decide)
lemma ck119 : ¬ ((64 * 3 ^ 119 - 1).Prime ∧ (64 * 3 ^ 119 + 1).Prime) :=
  fail_minus 119 61 (by norm_num) (by decide) (by decide)
lemma ck120 : ¬ ((64 * 3 ^ 120 - 1).Prime ∧ (64 * 3 ^ 120 + 1).Prime) :=
  fail_plus 120 5 (by norm_num) (by decide) (by decide)
lemma ck121 : ¬ ((64 * 3 ^ 121 - 1).Prime ∧ (64 * 3 ^ 121 + 1).Prime) :=
  fail_minus 121 193 (by norm_num) (by decide) (by decide)
lemma ck122 : ¬ ((64 * 3 ^ 122 - 1).Prime ∧ (64 * 3 ^ 122 + 1).Prime) :=
  fail_minus 122 5 (by norm_num) (by decide) (by decide)
lemma ck123 : ¬ ((64 * 3 ^ 123 - 1).Prime ∧ (64 * 3 ^ 123 + 1).Prime) :=
  fail_plus 123 7 (by norm_num) (by decide) (by decide)
lemma ck124 : ¬ ((64 * 3 ^ 124 - 1).Prime ∧ (64 * 3 ^ 124 + 1).Prime) :=
  fail_plus 124 5 (by norm_num) (by decide) (by decide)
lemma ck125 : ¬ ((64 * 3 ^ 125 - 1).Prime ∧ (64 * 3 ^ 125 + 1).Prime) :=
  fail_plus 125 3373 (by norm_num) (by decide) (by decide)
lemma ck126 : ¬ ((64 * 3 ^ 126 - 1).Prime ∧ (64 * 3 ^ 126 + 1).Prime) :=
  fail_minus 126 5 (by norm_num) (by decide) (by decide)
lemma ck127 : ¬ ((64 * 3 ^ 127 - 1).Prime ∧ (64 * 3 ^ 127 + 1).Prime) :=
  fail_minus 127 1451 (by norm_num) (by decide) (by decide)
lemma ck128 : ¬ ((64 * 3 ^ 128 - 1).Prime ∧ (64 * 3 ^ 128 + 1).Prime) :=
  fail_plus 128 5 (by norm_num) (by decide) (by decide)
lemma ck129 : ¬ ((64 * 3 ^ 129 - 1).Prime ∧ (64 * 3 ^ 129 + 1).Prime) :=
  fail_plus 129 7 (by norm_num) (by decide) (by decide)
lemma ck130 : ¬ ((64 * 3 ^ 130 - 1).Prime ∧ (64 * 3 ^ 130 + 1).Prime) :=
  fail_minus 130 5 (by norm_num) (by decide) (by decide)
lemma ck131 : ¬ ((64 * 3 ^ 131 - 1).Prime ∧ (64 * 3 ^ 131 + 1).Prime) :=
  fail_plus 131 67 (by norm_num) (by decide) (by decide)
lemma ck132 : ¬ ((64 * 3 ^ 132 - 1).Prime ∧ (64 * 3 ^ 132 + 1).Prime) :=
  fail_plus 132 5 (by norm_num) (by decide) (by decide)
lemma ck133 : ¬ ((64 * 3 ^ 133 - 1).Prime ∧ (64 * 3 ^ 133 + 1).Prime) :=
  fail_minus 133 11 (by norm_num) (by decide) (by decide)
lemma ck134 : ¬ ((64 * 3 ^ 134 - 1).Prime ∧ (64 * 3 ^ 134 + 1).Prime) :=
  fail_minus 134 5 (by norm_num) (by decide) (by decide)
lemma ck135 : ¬ ((64 * 3 ^ 135 - 1).Prime ∧ (64 * 3 ^ 135 + 1).Prime) :=
  fail_plus 135 7 (by norm_num) (by decide) (by decide)
lemma ck136 : ¬ ((64 * 3 ^ 136 - 1).Prime ∧ (64 * 3 ^ 136 + 1).Prime) :=
  fail_plus 136 5 (by norm_num) (by decide) (by decide)
lemma ck137 : ¬ ((64 * 3 ^ 137 - 1).Prime ∧ (64 * 3 ^ 137 + 1).Prime) :=
  fail_minus 137 193 (by norm_num) (by decide) (by decide)
lemma ck138 : ¬ ((64 * 3 ^ 138 - 1).Prime ∧ (64 * 3 ^ 138 + 1).Prime) :=
  fail_minus 138 5 (by norm_num) (by decide) (by decide)
lemma ck139 : ¬ ((64 * 3 ^ 139 - 1).Prime ∧ (64 * 3 ^ 139 + 1).Prime) :=
  fail_minus 139 61 (by norm_num) (by decide) (by decide)
lemma ck140 : ¬ ((64 * 3 ^ 140 - 1).Prime ∧ (64 * 3 ^ 140 + 1).Prime) :=
  fail_plus 140 5 (by norm_num) (by decide) (by decide)
lemma ck141 : ¬ ((64 * 3 ^ 141 - 1).Prime ∧ (64 * 3 ^ 141 + 1).Prime) :=
  fail_plus 141 7 (by norm_num) (by decide) (by decide)
lemma ck142 : ¬ ((64 * 3 ^ 142 - 1).Prime ∧ (64 * 3 ^ 142 + 1).Prime) :=
  fail_minus 142 5 (by norm_num) (by decide) (by decide)
lemma ck143 : ¬ ((64 * 3 ^ 143 - 1).Prime ∧ (64 * 3 ^ 143 + 1).Prime) :=
  fail_minus 143 11 (by norm_num) (by decide) (by decide)
lemma ck144 : ¬ ((64 * 3 ^ 144 - 1).Prime ∧ (64 * 3 ^ 144 + 1).Prime) :=
  fail_plus 144 5 (by norm_num) (by decide) (by decide)
lemma ck145 : ¬ ((64 * 3 ^ 145 - 1).Prime ∧ (64 * 3 ^ 145 + 1).Prime) :=
  fail_minus 145 23 (by norm_num) (by decide) (by decide)
lemma ck146 : ¬ ((64 * 3 ^ 146 - 1).Prime ∧ (64 * 3 ^ 146 + 1).Prime) :=
  fail_minus 146 5 (by norm_num) (by decide) (by decide)
lemma ck147 : ¬ ((64 * 3 ^ 147 - 1).Prime ∧ (64 * 3 ^ 147 + 1).Prime) :=
  fail_plus 147 7 (by norm_num) (by decide) (by decide)
lemma ck148 : ¬ ((64 * 3 ^ 148 - 1).Prime ∧ (64 * 3 ^ 148 + 1).Prime) :=
  fail_plus 148 5 (by norm_num) (by decide) (by decide)
lemma ck149 : ¬ ((64 * 3 ^ 149 - 1).Prime ∧ (64 * 3 ^ 149 + 1).Prime) :=
  fail_minus 149 61 (by norm_num) (by decide) (by decide)
lemma ck150 : ¬ ((64 * 3 ^ 150 - 1).Prime ∧ (64 * 3 ^ 150 + 1).Prime) :=
  fail_minus 150 5 (by norm_num) (by decide) (by decide)
lemma ck151 : ¬ ((64 * 3 ^ 151 - 1).Prime ∧ (64 * 3 ^ 151 + 1).Prime) :=
  fail_minus 151 47 (by norm_num) (by decide) (by decide)
lemma ck152 : ¬ ((64 * 3 ^ 152 - 1).Prime ∧ (64 * 3 ^ 152 + 1).Prime) :=
  fail_plus 152 5 (by norm_num) (by decide) (by decide)
lemma ck153 : ¬ ((64 * 3 ^ 153 - 1).Prime ∧ (64 * 3 ^ 153 + 1).Prime) :=
  fail_plus 153 7 (by norm_num) (by decide) (by decide)
lemma ck154 : ¬ ((64 * 3 ^ 154 - 1).Prime ∧ (64 * 3 ^ 154 + 1).Prime) :=
  fail_minus 154 5 (by norm_num) (by decide) (by decide)
lemma ck155 : ¬ ((64 * 3 ^ 155 - 1).Prime ∧ (64 * 3 ^ 155 + 1).Prime) :=
  fail_plus 155 151 (by norm_num) (by decide) (by decide)
lemma ck156 : ¬ ((64 * 3 ^ 156 - 1).Prime ∧ (64 * 3 ^ 156 + 1).Prime) :=
  fail_plus 156 5 (by norm_num) (by decide) (by decide)
lemma ck157 : ¬ ((64 * 3 ^ 157 - 1).Prime ∧ (64 * 3 ^ 157 + 1).Prime) :=
  fail_minus 157 131 (by norm_num) (by decide) (by decide)
lemma ck158 : ¬ ((64 * 3 ^ 158 - 1).Prime ∧ (64 * 3 ^ 158 + 1).Prime) :=
  fail_minus 158 5 (by norm_num) (by decide) (by decide)
lemma ck159 : ¬ ((64 * 3 ^ 159 - 1).Prime ∧ (64 * 3 ^ 159 + 1).Prime) :=
  fail_plus 159 7 (by norm_num) (by decide) (by decide)
lemma ck160 : ¬ ((64 * 3 ^ 160 - 1).Prime ∧ (64 * 3 ^ 160 + 1).Prime) :=
  fail_plus 160 5 (by norm_num) (by decide) (by decide)
lemma ck161 : ¬ ((64 * 3 ^ 161 - 1).Prime ∧ (64 * 3 ^ 161 + 1).Prime) :=
  fail_plus 161 193 (by norm_num) (by decide) (by decide)
lemma ck162 : ¬ ((64 * 3 ^ 162 - 1).Prime ∧ (64 * 3 ^ 162 + 1).Prime) :=
  fail_minus 162 5 (by norm_num) (by decide) (by decide)
lemma ck163 : ¬ ((64 * 3 ^ 163 - 1).Prime ∧ (64 * 3 ^ 163 + 1).Prime) :=
  fail_minus 163 11 (by norm_num) (by decide) (by decide)
lemma ck164 : ¬ ((64 * 3 ^ 164 - 1).Prime ∧ (64 * 3 ^ 164 + 1).Prime) :=
  fail_plus 164 5 (by norm_num) (by decide) (by decide)
lemma ck165 : ¬ ((64 * 3 ^ 165 - 1).Prime ∧ (64 * 3 ^ 165 + 1).Prime) :=
  fail_plus 165 7 (by norm_num) (by decide) (by decide)
lemma ck166 : ¬ ((64 * 3 ^ 166 - 1).Prime ∧ (64 * 3 ^ 166 + 1).Prime) :=
  fail_minus 166 5 (by norm_num) (by decide) (by decide)
lemma ck167 : ¬ ((64 * 3 ^ 167 - 1).Prime ∧ (64 * 3 ^ 167 + 1).Prime) :=
  fail_minus 167 23 (by norm_num) (by decide) (by decide)
lemma ck168 : ¬ ((64 * 3 ^ 168 - 1).Prime ∧ (64 * 3 ^ 168 + 1).Prime) :=
  fail_plus 168 5 (by norm_num) (by decide) (by decide)
lemma ck169 : ¬ ((64 * 3 ^ 169 - 1).Prime ∧ (64 * 3 ^ 169 + 1).Prime) :=
  fail_minus 169 61 (by norm_num) (by decide) (by decide)
lemma ck170 : ¬ ((64 * 3 ^ 170 - 1).Prime ∧ (64 * 3 ^ 170 + 1).Prime) :=
  fail_minus 170 5 (by norm_num) (by decide) (by decide)
lemma ck171 : ¬ ((64 * 3 ^ 171 - 1).Prime ∧ (64 * 3 ^ 171 + 1).Prime) :=
  fail_plus 171 7 (by norm_num) (by decide) (by decide)
lemma ck172 : ¬ ((64 * 3 ^ 172 - 1).Prime ∧ (64 * 3 ^ 172 + 1).Prime) :=
  fail_plus 172 5 (by norm_num) (by decide) (by decide)
lemma ck173 : ¬ ((64 * 3 ^ 173 - 1).Prime ∧ (64 * 3 ^ 173 + 1).Prime) :=
  fail_minus 173 11 (by norm_num) (by decide) (by decide)
lemma ck174 : ¬ ((64 * 3 ^ 174 - 1).Prime ∧ (64 * 3 ^ 174 + 1).Prime) :=
  fail_minus 174 5 (by norm_num) (by decide) (by decide)
lemma ck175 : ¬ ((64 * 3 ^ 175 - 1).Prime ∧ (64 * 3 ^ 175 + 1).Prime) :=
  fail_plus 175 67 (by norm_num) (by decide) (by decide)
lemma ck176 : ¬ ((64 * 3 ^ 176 - 1).Prime ∧ (64 * 3 ^ 176 + 1).Prime) :=
  fail_plus 176 5 (by norm_num) (by decide) (by decide)
lemma ck177 : ¬ ((64 * 3 ^ 177 - 1).Prime ∧ (64 * 3 ^ 177 + 1).Prime) :=
  fail_plus 177 7 (by norm_num) (by decide) (by decide)
lemma ck178 : ¬ ((64 * 3 ^ 178 - 1).Prime ∧ (64 * 3 ^ 178 + 1).Prime) :=
  fail_minus 178 5 (by norm_num) (by decide) (by decide)
lemma ck179 : ¬ ((64 * 3 ^ 179 - 1).Prime ∧ (64 * 3 ^ 179 + 1).Prime) :=
  fail_minus 179 61 (by norm_num) (by decide) (by decide)
lemma ck180 : ¬ ((64 * 3 ^ 180 - 1).Prime ∧ (64 * 3 ^ 180 + 1).Prime) :=
  fail_plus 180 5 (by norm_num) (by decide) (by decide)
lemma ck181 : ¬ ((64 * 3 ^ 181 - 1).Prime ∧ (64 * 3 ^ 181 + 1).Prime) :=
  fail_minus 181 83 (by norm_num) (by decide) (by decide)
lemma ck182 : ¬ ((64 * 3 ^ 182 - 1).Prime ∧ (64 * 3 ^ 182 + 1).Prime) :=
  fail_minus 182 5 (by norm_num) (by decide) (by decide)
lemma ck183 : ¬ ((64 * 3 ^ 183 - 1).Prime ∧ (64 * 3 ^ 183 + 1).Prime) :=
  fail_plus 183 7 (by norm_num) (by decide) (by decide)
lemma ck184 : ¬ ((64 * 3 ^ 184 - 1).Prime ∧ (64 * 3 ^ 184 + 1).Prime) :=
  fail_plus 184 5 (by norm_num) (by decide) (by decide)
lemma ck185 : ¬ ((64 * 3 ^ 185 - 1).Prime ∧ (64 * 3 ^ 185 + 1).Prime) :=
  fail_minus 185 193 (by norm_num) (by decide) (by decide)
lemma ck186 : ¬ ((64 * 3 ^ 186 - 1).Prime ∧ (64 * 3 ^ 186 + 1).Prime) :=
  fail_minus 186 5 (by norm_num) (by decide) (by decide)
lemma ck187 : ¬ ((64 * 3 ^ 187 - 1).Prime ∧ (64 * 3 ^ 187 + 1).Prime) :=
  fail_plus 187 1321 (by norm_num) (by decide) (by decide)
lemma ck188 : ¬ ((64 * 3 ^ 188 - 1).Prime ∧ (64 * 3 ^ 188 + 1).Prime) :=
  fail_plus 188 5 (by norm_num) (by decide) (by decide)
lemma ck189 : ¬ ((64 * 3 ^ 189 - 1).Prime ∧ (64 * 3 ^ 189 + 1).Prime) :=
  fail_plus 189 7 (by norm_num) (by decide) (by decide)
lemma ck190 : ¬ ((64 * 3 ^ 190 - 1).Prime ∧ (64 * 3 ^ 190 + 1).Prime) :=
  fail_minus 190 5 (by norm_num) (by decide) (by decide)
lemma ck191 : ¬ ((64 * 3 ^ 191 - 1).Prime ∧ (64 * 3 ^ 191 + 1).Prime) :=
  fail_minus 191 191 (by norm_num) (by decide) (by decide)
lemma ck192 : ¬ ((64 * 3 ^ 192 - 1).Prime ∧ (64 * 3 ^ 192 + 1).Prime) :=
  fail_plus 192 5 (by norm_num) (by decide) (by decide)
lemma ck193 : ¬ ((64 * 3 ^ 193 - 1).Prime ∧ (64 * 3 ^ 193 + 1).Prime) :=
  fail_minus 193 11 (by norm_num) (by decide) (by decide)
lemma ck194 : ¬ ((64 * 3 ^ 194 - 1).Prime ∧ (64 * 3 ^ 194 + 1).Prime) :=
  fail_minus 194 5 (by norm_num) (by decide) (by decide)
lemma ck195 : ¬ ((64 * 3 ^ 195 - 1).Prime ∧ (64 * 3 ^ 195 + 1).Prime) :=
  fail_plus 195 7 (by norm_num) (by decide) (by decide)
lemma ck196 : ¬ ((64 * 3 ^ 196 - 1).Prime ∧ (64 * 3 ^ 196 + 1).Prime) :=
  fail_plus 196 5 (by norm_num) (by decide) (by decide)
lemma ck197 : ¬ ((64 * 3 ^ 197 - 1).Prime ∧ (64 * 3 ^ 197 + 1).Prime) :=
  fail_minus 197 47 (by norm_num) (by decide) (by decide)
lemma ck198 : ¬ ((64 * 3 ^ 198 - 1).Prime ∧ (64 * 3 ^ 198 + 1).Prime) :=
  fail_minus 198 5 (by norm_num) (by decide) (by decide)
lemma ck199 : ¬ ((64 * 3 ^ 199 - 1).Prime ∧ (64 * 3 ^ 199 + 1).Prime) :=
  fail_minus 199 61 (by norm_num) (by decide) (by decide)
lemma ck200 : ¬ ((64 * 3 ^ 200 - 1).Prime ∧ (64 * 3 ^ 200 + 1).Prime) :=
  fail_plus 200 5 (by norm_num) (by decide) (by decide)
lemma ck201 : ¬ ((64 * 3 ^ 201 - 1).Prime ∧ (64 * 3 ^ 201 + 1).Prime) :=
  fail_plus 201 7 (by norm_num) (by decide) (by decide)
lemma ck202 : ¬ ((64 * 3 ^ 202 - 1).Prime ∧ (64 * 3 ^ 202 + 1).Prime) :=
  fail_minus 202 5 (by norm_num) (by decide) (by decide)
lemma ck203 : ¬ ((64 * 3 ^ 203 - 1).Prime ∧ (64 * 3 ^ 203 + 1).Prime) :=
  fail_minus 203 11 (by norm_num) (by decide) (by decide)
lemma ck204 : ¬ ((64 * 3 ^ 204 - 1).Prime ∧ (64 * 3 ^ 204 + 1).Prime) :=
  fail_plus 204 5 (by norm_num) (by decide) (by decide)
lemma ck205 : ¬ ((64 * 3 ^ 205 - 1).Prime ∧ (64 * 3 ^ 205 + 1).Prime) :=
  fail_plus 205 151 (by norm_num) (by decide) (by decide)
lemma ck206 : ¬ ((64 * 3 ^ 206 - 1).Prime ∧ (64 * 3 ^ 206 + 1).Prime) :=
  fail_minus 206 5 (by norm_num) (by decide) (by decide)
lemma ck207 : ¬ ((64 * 3 ^ 207 - 1).Prime ∧ (64 * 3 ^ 207 + 1).Prime) :=
  fail_plus 207 7 (by norm_num) (by decide) (by decide)
lemma ck208 : ¬ ((64 * 3 ^ 208 - 1).Prime ∧ (64 * 3 ^ 208 + 1).Prime) :=
  fail_plus 208 5 (by norm_num) (by decide) (by decide)
lemma ck209 : ¬ ((64 * 3 ^ 209 - 1).Prime ∧ (64 * 3 ^ 209 + 1).Prime) :=
  fail_minus 209 61 (by norm_num) (by decide) (by decide)
lemma ck210 : ¬ ((64 * 3 ^ 210 - 1).Prime ∧ (64 * 3 ^ 210 + 1).Prime) :=
  fail_minus 210 5 (by norm_num) (by decide) (by decide)
lemma ck211 : ¬ ((64 * 3 ^ 211 - 1).Prime ∧ (64 * 3 ^ 211 + 1).Prime) :=
  fail_minus 211 23 (by norm_num) (by decide) (by decide)
lemma ck212 : ¬ ((64 * 3 ^ 212 - 1).Prime ∧ (64 * 3 ^ 212 + 1).Prime) :=
  fail_plus 212 5 (by norm_num) (by decide) (by decide)
lemma ck213 : ¬ ((64 * 3 ^ 213 - 1).Prime ∧ (64 * 3 ^ 213 + 1).Prime) :=
  fail_plus 213 7 (by norm_num) (by decide) (by decide)
lemma ck214 : ¬ ((64 * 3 ^ 214 - 1).Prime ∧ (64 * 3 ^ 214 + 1).Prime) :=
  fail_minus 214 5 (by norm_num) (by decide) (by decide)
lemma ck215 : ¬ ((64 * 3 ^ 215 - 1).Prime ∧ (64 * 3 ^ 215 + 1).Prime) :=
  fail_minus 215 5471 (by norm_num) (by decide) (by decide)
lemma ck216 : ¬ ((64 * 3 ^ 216 - 1).Prime ∧ (64 * 3 ^ 216 + 1).Prime) :=
  fail_plus 216 5 (by norm_num) (by decide) (by decide)
lemma ck217 : ¬ ((64 * 3 ^ 217 - 1).Prime ∧ (64 * 3 ^ 217 + 1).Prime) :=
  fail_minus 217 193 (by norm_num) (by decide) (by decide)
lemma ck218 : ¬ ((64 * 3 ^ 218 - 1).Prime ∧ (64 * 3 ^ 218 + 1).Prime) :=
  fail_minus 218 5 (by norm_num) (by decide) (by decide)
lemma ck219 : ¬ ((64 * 3 ^ 219 - 1).Prime ∧ (64 * 3 ^ 219 + 1).Prime) :=
  fail_plus 219 7 (by norm_num) (by decide) (by decide)
lemma ck220 : ¬ ((64 * 3 ^ 220 - 1).Prime ∧ (64 * 3 ^ 220 + 1).Prime) :=
  fail_plus 220 5 (by norm_num) (by decide) (by decide)
lemma ck221 : ¬ ((64 * 3 ^ 221 - 1).Prime ∧ (64 * 3 ^ 221 + 1).Prime) :=
  fail_minus 221 107 (by norm_num) (by decide) (by decide)
lemma ck222 : ¬ ((64 * 3 ^ 222 - 1).Prime ∧ (64 * 3 ^ 222 + 1).Prime) :=
  fail_minus 222 5 (by norm_num) (by decide) (by decide)
lemma ck223 : ¬ ((64 * 3 ^ 223 - 1).Prime ∧ (64 * 3 ^ 223 + 1).Prime) :=
  fail_minus 223 11 (by norm_num) (by decide) (by decide)
lemma ck224 : ¬ ((64 * 3 ^ 224 - 1).Prime ∧ (64 * 3 ^ 224 + 1).Prime) :=
  fail_plus 224 5 (by norm_num) (by decide) (by decide)
lemma ck225 : ¬ ((64 * 3 ^ 225 - 1).Prime ∧ (64 * 3 ^ 225 + 1).Prime) :=
  fail_plus 225 7 (by norm_num) (by decide) (by decide)
lemma ck226 : ¬ ((64 * 3 ^ 226 - 1).Prime ∧ (64 * 3 ^ 226 + 1).Prime) :=
  fail_minus 226 5 (by norm_num) (by decide) (by decide)
lemma ck227 : ¬ ((64 * 3 ^ 227 - 1).Prime ∧ (64 * 3 ^ 227 + 1).Prime) :=
  fail_minus 227 4325434942931 (by norm_num) (by decide) (by decide)
lemma ck228 : ¬ ((64 * 3 ^ 228 - 1).Prime ∧ (64 * 3 ^ 228 + 1).Prime) :=
  fail_plus 228 5 (by norm_num) (by decide) (by decide)
lemma ck229 : ¬ ((64 * 3 ^ 229 - 1).Prime ∧ (64 * 3 ^ 229 + 1).Prime) :=
  fail_minus 229 61 (by norm_num) (by decide) (by decide)
lemma ck230 : ¬ ((64 * 3 ^ 230 - 1).Prime ∧ (64 * 3 ^ 230 + 1).Prime) :=
  fail_minus 230 5 (by norm_num) (by decide) (by decide)
lemma ck231 : ¬ ((64 * 3 ^ 231 - 1).Prime ∧ (64 * 3 ^ 231 + 1).Prime) :=
  fail_plus 231 7 (by norm_num) (by decide) (by decide)
lemma ck232 : ¬ ((64 * 3 ^ 232 - 1).Prime ∧ (64 * 3 ^ 232 + 1).Prime) :=
  fail_plus 232 5 (by norm_num) (by decide) (by decide)
lemma ck233 : ¬ ((64 * 3 ^ 233 - 1).Prime ∧ (64 * 3 ^ 233 + 1).Prime) :=
  fail_minus 233 11 (by norm_num) (by decide) (by decide)
lemma ck234 : ¬ ((64 * 3 ^ 234 - 1).Prime ∧ (64 * 3 ^ 234 + 1).Prime) :=
  fail_minus 234 5 (by norm_num) (by decide) (by decide)
lemma ck235 : ¬ ((64 * 3 ^ 235 - 1).Prime ∧ (64 * 3 ^ 235 + 1).Prime) :=
  fail_minus 235 10079 (by norm_num) (by decide) (by decide)
lemma ck236 : ¬ ((64 * 3 ^ 236 - 1).Prime ∧ (64 * 3 ^ 236 + 1).Prime) :=
  fail_plus 236 5 (by norm_num) (by decide) (by decide)
lemma ck237 : ¬ ((64 * 3 ^ 237 - 1).Prime ∧ (64 * 3 ^ 237 + 1).Prime) :=
  fail_plus 237 7 (by norm_num) (by decide) (by decide)
lemma ck238 : ¬ ((64 * 3 ^ 238 - 1).Prime ∧ (64 * 3 ^ 238 + 1).Prime) :=
  fail_minus 238 5 (by norm_num) (by decide) (by decide)
lemma ck239 : ¬ ((64 * 3 ^ 239 - 1).Prime ∧ (64 * 3 ^ 239 + 1).Prime) :=
  fail_minus 239 61 (by norm_num) (by decide) (by decide)
lemma ck240 : ¬ ((64 * 3 ^ 240 - 1).Prime ∧ (64 * 3 ^ 240 + 1).Prime) :=
  fail_plus 240 5 (by norm_num) (by decide) (by decide)
lemma ck241 : ¬ ((64 * 3 ^ 241 - 1).Prime ∧ (64 * 3 ^ 241 + 1).Prime) :=
  fail_plus 241 67 (by norm_num) (by decide) (by decide)
lemma ck242 : ¬ ((64 * 3 ^ 242 - 1).Prime ∧ (64 * 3 ^ 242 + 1).Prime) :=
  fail_minus 242 5 (by norm_num) (by decide) (by decide)
lemma ck243 : ¬ ((64 * 3 ^ 243 - 1).Prime ∧ (64 * 3 ^ 243 + 1).Prime) :=
  fail_plus 243 7 (by norm_num) (by decide) (by decide)
lemma ck244 : ¬ ((64 * 3 ^ 244 - 1).Prime ∧ (64 * 3 ^ 244 + 1).Prime) :=
  fail_plus 244 5 (by norm_num) (by decide) (by decide)
lemma ck245 : ¬ ((64 * 3 ^ 245 - 1).Prime ∧ (64 * 3 ^ 245 + 1).Prime) :=
  fail_plus 245 752083 (by norm_num) (by decide) (by decide)
lemma ck246 : ¬ ((64 * 3 ^ 246 - 1).Prime ∧ (64 * 3 ^ 246 + 1).Prime) :=
  fail_minus 246 5 (by norm_num) (by decide) (by decide)
lemma ck247 : ¬ ((64 * 3 ^ 247 - 1).Prime ∧ (64 * 3 ^ 247 + 1).Prime) :=
  fail_plus 247 13477 (by norm_num) (by decide) (by decide)
lemma ck248 : ¬ ((64 * 3 ^ 248 - 1).Prime ∧ (64 * 3 ^ 248 + 1).Prime) :=
  fail_plus 248 5 (by norm_num) (by decide) (by decide)
lemma ck249 : ¬ ((64 * 3 ^ 249 - 1).Prime ∧ (64 * 3 ^ 249 + 1).Prime) :=
  fail_plus 249 7 (by norm_num) (by decide) (by decide)
lemma ck250 : ¬ ((64 * 3 ^ 250 - 1).Prime ∧ (64 * 3 ^ 250 + 1).Prime) :=
  fail_minus 250 5 (by norm_num) (by decide) (by decide)
lemma ck251 : ¬ ((64 * 3 ^ 251 - 1).Prime ∧ (64 * 3 ^ 251 + 1).Prime) :=
  fail_minus 251 18119 (by norm_num) (by decide) (by decide)
lemma ck252 : ¬ ((64 * 3 ^ 252 - 1).Prime ∧ (64 * 3 ^ 252 + 1).Prime) :=
  fail_plus 252 5 (by norm_num) (by decide) (by decide)
lemma ck253 : ¬ ((64 * 3 ^ 253 - 1).Prime ∧ (64 * 3 ^ 253 + 1).Prime) :=
  fail_minus 253 11 (by norm_num) (by decide) (by decide)
lemma ck254 : ¬ ((64 * 3 ^ 254 - 1).Prime ∧ (64 * 3 ^ 254 + 1).Prime) :=
  fail_minus 254 5 (by norm_num) (by decide) (by decide)
lemma ck255 : ¬ ((64 * 3 ^ 255 - 1).Prime ∧ (64 * 3 ^ 255 + 1).Prime) :=
  fail_plus 255 7 (by norm_num) (by decide) (by decide)
lemma ck256 : ¬ ((64 * 3 ^ 256 - 1).Prime ∧ (64 * 3 ^ 256 + 1).Prime) :=
  fail_plus 256 5 (by norm_num) (by decide) (by decide)

theorem h1_proof : H1 := by
  intro k hk
  interval_cases k
  · exact ⟨fun h => absurd h ck0, fun h => absurd h (by simp)⟩
  · exact ⟨fun _ => by simp, fun _ => ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨fun h => absurd h ck2, fun h => absurd h (by simp)⟩
  · exact ⟨fun h => absurd h ck3, fun h => absurd h (by simp)⟩
  · exact ⟨fun h => absurd h ck4, fun h => absurd h (by simp)⟩
  · exact ⟨fun h => absurd h ck5, fun h => absurd h (by simp)⟩
  · exact ⟨fun h => absurd h ck6, fun h => absurd h (by simp)⟩
  · exact ⟨fun _ => by simp, fun _ => ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨fun h => absurd h ck8, fun h => absurd h (by simp)⟩
  · exact ⟨fun h => absurd h ck9, fun h => absurd h (by simp)⟩
  · exact ⟨fun h => absurd h ck10, fun h => absurd h (by simp)⟩
  · exact ⟨fun h => absurd h ck11, fun h => absurd h (by simp)⟩
  · exact ⟨fun h => absurd h ck12, fun h => absurd h (by simp)⟩
  · exact ⟨fun h => absurd h ck13, fun h => absurd h (by simp)⟩
  · exact ⟨fun h => absurd h ck14, fun h => absurd h (by simp)⟩
  · exact ⟨fun h => absurd h ck15, fun h => absurd h (by simp)⟩
  · exact ⟨fun h => absurd h ck16, fun h => absurd h (by simp)⟩
  · exact ⟨fun h => absurd h ck17, fun h => absurd h (by simp)⟩
  · exact ⟨fun h => absurd h ck18, fun h => absurd h (by simp)⟩
  · exact ⟨fun h => absurd h ck19, fun h => absurd h (by simp)⟩
  · exact ⟨fun h => absurd h ck20, fun h => absurd h (by simp)⟩
  · exact ⟨fun h => absurd h ck21, fun h => absurd h (by simp)⟩
  · exact ⟨fun h => absurd h ck22, fun h => absurd h (by simp)⟩
  · exact ⟨fun h => absurd h ck23, fun h => absurd h (by simp)⟩
  · exact ⟨fun h => absurd h ck24, fun h => absurd h (by simp)⟩
  · exact ⟨fun h => absurd h ck25, fun h => absurd h (by simp)⟩
  · exact ⟨fun h => absurd h ck26, fun h => absurd h (by simp)⟩
  · exact ⟨fun h => absurd h ck27, fun h => absurd h (by simp)⟩
  · exact ⟨fun h => absurd h ck28, fun h => absurd h (by simp)⟩
  · exact ⟨fun h => absurd h ck29, fun h => absurd h (by simp)⟩
  · exact ⟨fun h => absurd h ck30, fun h => absurd h (by simp)⟩
  · exact ⟨fun h => absurd h ck31, fun h => absurd h (by simp)⟩
  · exact ⟨fun h => absurd h ck32, fun h => absurd h (by simp)⟩
  · exact ⟨fun h => absurd h ck33, fun h => absurd h (by simp)⟩
  · exact ⟨fun h => absurd h ck34, fun h => absurd h (by simp)⟩
  · exact ⟨fun h => absurd h ck35, fun h => absurd h (by simp)⟩
  · exact ⟨fun h => absurd h ck36, fun h => absurd h (by simp)⟩
  · exact ⟨fun h => absurd h ck37, fun h => absurd h (by simp)⟩
  · exact ⟨fun h => absurd h ck38, fun h => absurd h (by simp)⟩
  · exact ⟨fun h => absurd h ck39, fun h => absurd h (by simp)⟩
  · exact ⟨fun h => absurd h ck40, fun h => absurd h (by simp)⟩
  · exact ⟨fun h => absurd h ck41, fun h => absurd h (by simp)⟩
  · exact ⟨fun h => absurd h ck42, fun h => absurd h (by simp)⟩
  · exact ⟨fun h => absurd h ck43, fun h => absurd h (by simp)⟩
  · exact ⟨fun h => absurd h ck44, fun h => absurd h (by simp)⟩
  · exact ⟨fun h => absurd h ck45, fun h => absurd h (by simp)⟩
  · exact ⟨fun h => absurd h ck46, fun h => absurd h (by simp)⟩
  · exact ⟨fun h => absurd h ck47, fun h => absurd h (by simp)⟩
  · exact ⟨fun h => absurd h ck48, fun h => absurd h (by simp)⟩
  · exact ⟨fun h => absurd h ck49, fun h => absurd h (by simp)⟩
  · exact ⟨fun h => absurd h ck50, fun h => absurd h (by simp)⟩
  · exact ⟨fun h => absurd h ck51, fun h => absurd h (by simp)⟩
  · exact ⟨fun h => absurd h ck52, fun h => absurd h (by simp)⟩
  · exact ⟨fun h => absurd h ck53, fun h => absurd h (by simp)⟩
  · exact ⟨fun h => absurd h ck54, fun h => absurd h (by simp)⟩
  · exact ⟨fun h => absurd h ck55, fun h => absurd h (by simp)⟩
  · exact ⟨fun h => absurd h ck56, fun h => absurd h (by simp)⟩
  · exact ⟨fun h => absurd h ck57, fun h => absurd h (by simp)⟩
  · exact ⟨fun h => absurd h ck58, fun h => absurd h (by simp)⟩
  · exact ⟨fun h => absurd h ck59, fun h => absurd h (by simp)⟩
  · exact ⟨fun h => absurd h ck60, fun h => absurd h (by simp)⟩
  · exact ⟨fun h => absurd h ck61, fun h => absurd h (by simp)⟩
  · exact ⟨fun h => absurd h ck62, fun h => absurd h (by simp)⟩
  · exact ⟨fun h => absurd h ck63, fun h => absurd h (by simp)⟩
  · exact ⟨fun h => absurd h ck64, fun h => absurd h (by simp)⟩
  · exact ⟨fun h => absurd h ck65, fun h => absurd h (by simp)⟩
  · exact ⟨fun h => absurd h ck66, fun h => absurd h (by simp)⟩
  · exact ⟨fun h => absurd h ck67, fun h => absurd h (by simp)⟩
  · exact ⟨fun h => absurd h ck68, fun h => absurd h (by simp)⟩
  · exact ⟨fun h => absurd h ck69, fun h => absurd h (by simp)⟩
  · exact ⟨fun h => absurd h ck70, fun h => absurd h (by simp)⟩
  · exact ⟨fun h => absurd h ck71, fun h => absurd h (by simp)⟩
  · exact ⟨fun h => absurd h ck72, fun h => absurd h (by simp)⟩
  · exact ⟨fun h => absurd h ck73, fun h => absurd h (by simp)⟩
  · exact ⟨fun h => absurd h ck74, fun h => absurd h (by simp)⟩
  · exact ⟨fun h => absurd h ck75, fun h => absurd h (by simp)⟩
  · exact ⟨fun h => absurd h ck76, fun h => absurd h (by simp)⟩
  · exact ⟨fun h => absurd h ck77, fun h => absurd h (by simp)⟩
  · exact ⟨fun h => absurd h ck78, fun h => absurd h (by simp)⟩
  · exact ⟨fun h => absurd h ck79, fun h => absurd h (by simp)⟩
  · exact ⟨fun h => absurd h ck80, fun h => absurd h (by simp)⟩
  · exact ⟨fun h => absurd h ck81, fun h => absurd h (by simp)⟩
  · exact ⟨fun h => absurd h ck82, fun h => absurd h (by simp)⟩
  · exact ⟨fun h => absurd h ck83, fun h => absurd h (by simp)⟩
  · exact ⟨fun h => absurd h ck84, fun h => absurd h (by simp)⟩
  · exact ⟨fun h => absurd h ck85, fun h => absurd h (by simp)⟩
  · exact ⟨fun h => absurd h ck86, fun h => absurd h (by simp)⟩
  · exact ⟨fun h => absurd h ck87, fun h => absurd h (by simp)⟩
  · exact ⟨fun h => absurd h ck88, fun h => absurd h (by simp)⟩
  · exact ⟨fun h => absurd h ck89, fun h => absurd h (by simp)⟩
  · exact ⟨fun h => absurd h ck90, fun h => absurd h (by simp)⟩
  · exact ⟨fun h => absurd h ck91, fun h => absurd h (by simp)⟩
  · exact ⟨fun h => absurd h ck92, fun h => absurd h (by simp)⟩
  · exact ⟨fun h => absurd h ck93, fun h => absurd h (by simp)⟩
  · exact ⟨fun h => absurd h ck94, fun h => absurd h (by simp)⟩
  · exact ⟨fun h => absurd h ck95, fun h => absurd h (by simp)⟩
  · exact ⟨fun h => absurd h ck96, fun h => absurd h (by simp)⟩
  · exact ⟨fun h => absurd h ck97, fun h => absurd h (by simp)⟩
  · exact ⟨fun h => absurd h ck98, fun h => absurd h (by simp)⟩
  · exact ⟨fun h => absurd h ck99, fun h => absurd h (by simp)⟩
  · exact ⟨fun h => absurd h ck100, fun h => absurd h (by simp)⟩
  · exact ⟨fun h => absurd h ck101, fun h => absurd h (by simp)⟩
  · exact ⟨fun h => absurd h ck102, fun h => absurd h (by simp)⟩
  · exact ⟨fun h => absurd h ck103, fun h => absurd h (by simp)⟩
  · exact ⟨fun h => absurd h ck104, fun h => absurd h (by simp)⟩
  · exact ⟨fun h => absurd h ck105, fun h => absurd h (by simp)⟩
  · exact ⟨fun h => absurd h ck106, fun h => absurd h (by simp)⟩
  · exact ⟨fun h => absurd h ck107, fun h => absurd h (by simp)⟩
  · exact ⟨fun h => absurd h ck108, fun h => absurd h (by simp)⟩
  · exact ⟨fun h => absurd h ck109, fun h => absurd h (by simp)⟩
  · exact ⟨fun h => absurd h ck110, fun h => absurd h (by simp)⟩
  · exact ⟨fun h => absurd h ck111, fun h => absurd h (by simp)⟩
  · exact ⟨fun h => absurd h ck112, fun h => absurd h (by simp)⟩
  · exact ⟨fun h => absurd h ck113, fun h => absurd h (by simp)⟩
  · exact ⟨fun h => absurd h ck114, fun h => absurd h (by simp)⟩
  · exact ⟨fun h => absurd h ck115, fun h => absurd h (by simp)⟩
  · exact ⟨fun h => absurd h ck116, fun h => absurd h (by simp)⟩
  · exact ⟨fun h => absurd h ck117, fun h => absurd h (by simp)⟩
  · exact ⟨fun h => absurd h ck118, fun h => absurd h (by simp)⟩
  · exact ⟨fun h => absurd h ck119, fun h => absurd h (by simp)⟩
  · exact ⟨fun h => absurd h ck120, fun h => absurd h (by simp)⟩
  · exact ⟨fun h => absurd h ck121, fun h => absurd h (by simp)⟩
  · exact ⟨fun h => absurd h ck122, fun h => absurd h (by simp)⟩
  · exact ⟨fun h => absurd h ck123, fun h => absurd h (by simp)⟩
  · exact ⟨fun h => absurd h ck124, fun h => absurd h (by simp)⟩
  · exact ⟨fun h => absurd h ck125, fun h => absurd h (by simp)⟩
  · exact ⟨fun h => absurd h ck126, fun h => absurd h (by simp)⟩
  · exact ⟨fun h => absurd h ck127, fun h => absurd h (by simp)⟩
  · exact ⟨fun h => absurd h ck128, fun h => absurd h (by simp)⟩
  · exact ⟨fun h => absurd h ck129, fun h => absurd h (by simp)⟩
  · exact ⟨fun h => absurd h ck130, fun h => absurd h (by simp)⟩
  · exact ⟨fun h => absurd h ck131, fun h => absurd h (by simp)⟩
  · exact ⟨fun h => absurd h ck132, fun h => absurd h (by simp)⟩
  · exact ⟨fun h => absurd h ck133, fun h => absurd h (by simp)⟩
  · exact ⟨fun h => absurd h ck134, fun h => absurd h (by simp)⟩
  · exact ⟨fun h => absurd h ck135, fun h => absurd h (by simp)⟩
  · exact ⟨fun h => absurd h ck136, fun h => absurd h (by simp)⟩
  · exact ⟨fun h => absurd h ck137, fun h => absurd h (by simp)⟩
  · exact ⟨fun h => absurd h ck138, fun h => absurd h (by simp)⟩
  · exact ⟨fun h => absurd h ck139, fun h => absurd h (by simp)⟩
  · exact ⟨fun h => absurd h ck140, fun h => absurd h (by simp)⟩
  · exact ⟨fun h => absurd h ck141, fun h => absurd h (by simp)⟩
  · exact ⟨fun h => absurd h ck142, fun h => absurd h (by simp)⟩
  · exact ⟨fun h => absurd h ck143, fun h => absurd h (by simp)⟩
  · exact ⟨fun h => absurd h ck144, fun h => absurd h (by simp)⟩
  · exact ⟨fun h => absurd h ck145, fun h => absurd h (by simp)⟩
  · exact ⟨fun h => absurd h ck146, fun h => absurd h (by simp)⟩
  · exact ⟨fun h => absurd h ck147, fun h => absurd h (by simp)⟩
  · exact ⟨fun h => absurd h ck148, fun h => absurd h (by simp)⟩
  · exact ⟨fun h => absurd h ck149, fun h => absurd h (by simp)⟩
  · exact ⟨fun h => absurd h ck150, fun h => absurd h (by simp)⟩
  · exact ⟨fun h => absurd h ck151, fun h => absurd h (by simp)⟩
  · exact ⟨fun h => absurd h ck152, fun h => absurd h (by simp)⟩
  · exact ⟨fun h => absurd h ck153, fun h => absurd h (by simp)⟩
  · exact ⟨fun h => absurd h ck154, fun h => absurd h (by simp)⟩
  · exact ⟨fun h => absurd h ck155, fun h => absurd h (by simp)⟩
  · exact ⟨fun h => absurd h ck156, fun h => absurd h (by simp)⟩
  · exact ⟨fun h => absurd h ck157, fun h => absurd h (by simp)⟩
  · exact ⟨fun h => absurd h ck158, fun h => absurd h (by simp)⟩
  · exact ⟨fun h => absurd h ck159, fun h => absurd h (by simp)⟩
  · exact ⟨fun h => absurd h ck160, fun h => absurd h (by simp)⟩
  · exact ⟨fun h => absurd h ck161, fun h => absurd h (by simp)⟩
  · exact ⟨fun h => absurd h ck162, fun h => absurd h (by simp)⟩
  · exact ⟨fun h => absurd h ck163, fun h => absurd h (by simp)⟩
  · exact ⟨fun h => absurd h ck164, fun h => absurd h (by simp)⟩
  · exact ⟨fun h => absurd h ck165, fun h => absurd h (by simp)⟩
  · exact ⟨fun h => absurd h ck166, fun h => absurd h (by simp)⟩
  · exact ⟨fun h => absurd h ck167, fun h => absurd h (by simp)⟩
  · exact ⟨fun h => absurd h ck168, fun h => absurd h (by simp)⟩
  · exact ⟨fun h => absurd h ck169, fun h => absurd h (by simp)⟩
  · exact ⟨fun h => absurd h ck170, fun h => absurd h (by simp)⟩
  · exact ⟨fun h => absurd h ck171, fun h => absurd h (by simp)⟩
  · exact ⟨fun h => absurd h ck172, fun h => absurd h (by simp)⟩
  · exact ⟨fun h => absurd h ck173, fun h => absurd h (by simp)⟩
  · exact ⟨fun h => absurd h ck174, fun h => absurd h (by simp)⟩
  · exact ⟨fun h => absurd h ck175, fun h => absurd h (by simp)⟩
  · exact ⟨fun h => absurd h ck176, fun h => absurd h (by simp)⟩
  · exact ⟨fun h => absurd h ck177, fun h => absurd h (by simp)⟩
  · exact ⟨fun h => absurd h ck178, fun h => absurd h (by simp)⟩
  · exact ⟨fun h => absurd h ck179, fun h => absurd h (by simp)⟩
  · exact ⟨fun h => absurd h ck180, fun h => absurd h (by simp)⟩
  · exact ⟨fun h => absurd h ck181, fun h => absurd h (by simp)⟩
  · exact ⟨fun h => absurd h ck182, fun h => absurd h (by simp)⟩
  · exact ⟨fun h => absurd h ck183, fun h => absurd h (by simp)⟩
  · exact ⟨fun h => absurd h ck184, fun h => absurd h (by simp)⟩
  · exact ⟨fun h => absurd h ck185, fun h => absurd h (by simp)⟩
  · exact ⟨fun h => absurd h ck186, fun h => absurd h (by simp)⟩
  · exact ⟨fun h => absurd h ck187, fun h => absurd h (by simp)⟩
  · exact ⟨fun h => absurd h ck188, fun h => absurd h (by simp)⟩
  · exact ⟨fun h => absurd h ck189, fun h => absurd h (by simp)⟩
  · exact ⟨fun h => absurd h ck190, fun h => absurd h (by simp)⟩
  · exact ⟨fun h => absurd h ck191, fun h => absurd h (by simp)⟩
  · exact ⟨fun h => absurd h ck192, fun h => absurd h (by simp)⟩
  · exact ⟨fun h => absurd h ck193, fun h => absurd h (by simp)⟩
  · exact ⟨fun h => absurd h ck194, fun h => absurd h (by simp)⟩
  · exact ⟨fun h => absurd h ck195, fun h => absurd h (by simp)⟩
  · exact ⟨fun h => absurd h ck196, fun h => absurd h (by simp)⟩
  · exact ⟨fun h => absurd h ck197, fun h => absurd h (by simp)⟩
  · exact ⟨fun h => absurd h ck198, fun h => absurd h (by simp)⟩
  · exact ⟨fun h => absurd h ck199, fun h => absurd h (by simp)⟩
  · exact ⟨fun h => absurd h ck200, fun h => absurd h (by simp)⟩
  · exact ⟨fun h => absurd h ck201, fun h => absurd h (by simp)⟩
  · exact ⟨fun h => absurd h ck202, fun h => absurd h (by simp)⟩
  · exact ⟨fun h => absurd h ck203, fun h => absurd h (by simp)⟩
  · exact ⟨fun h => absurd h ck204, fun h => absurd h (by simp)⟩
  · exact ⟨fun h => absurd h ck205, fun h => absurd h (by simp)⟩
  · exact ⟨fun h => absurd h ck206, fun h => absurd h (by simp)⟩
  · exact ⟨fun h => absurd h ck207, fun h => absurd h (by simp)⟩
  · exact ⟨fun h => absurd h ck208, fun h => absurd h (by simp)⟩
  · exact ⟨fun h => absurd h ck209, fun h => absurd h (by simp)⟩
  · exact ⟨fun h => absurd h ck210, fun h => absurd h (by simp)⟩
  · exact ⟨fun h => absurd h ck211, fun h => absurd h (by simp)⟩
  · exact ⟨fun h => absurd h ck212, fun h => absurd h (by simp)⟩
  · exact ⟨fun h => absurd h ck213, fun h => absurd h (by simp)⟩
  · exact ⟨fun h => absurd h ck214, fun h => absurd h (by simp)⟩
  · exact ⟨fun h => absurd h ck215, fun h => absurd h (by simp)⟩
  · exact ⟨fun h => absurd h ck216, fun h => absurd h (by simp)⟩
  · exact ⟨fun h => absurd h ck217, fun h => absurd h (by simp)⟩
  · exact ⟨fun h => absurd h ck218, fun h => absurd h (by simp)⟩
  · exact ⟨fun h => absurd h ck219, fun h => absurd h (by simp)⟩
  · exact ⟨fun h => absurd h ck220, fun h => absurd h (by simp)⟩
  · exact ⟨fun h => absurd h ck221, fun h => absurd h (by simp)⟩
  · exact ⟨fun h => absurd h ck222, fun h => absurd h (by simp)⟩
  · exact ⟨fun h => absurd h ck223, fun h => absurd h (by simp)⟩
  · exact ⟨fun h => absurd h ck224, fun h => absurd h (by simp)⟩
  · exact ⟨fun h => absurd h ck225, fun h => absurd h (by simp)⟩
  · exact ⟨fun h => absurd h ck226, fun h => absurd h (by simp)⟩
  · exact ⟨fun h => absurd h ck227, fun h => absurd h (by simp)⟩
  · exact ⟨fun h => absurd h ck228, fun h => absurd h (by simp)⟩
  · exact ⟨fun h => absurd h ck229, fun h => absurd h (by simp)⟩
  · exact ⟨fun h => absurd h ck230, fun h => absurd h (by simp)⟩
  · exact ⟨fun h => absurd h ck231, fun h => absurd h (by simp)⟩
  · exact ⟨fun h => absurd h ck232, fun h => absurd h (by simp)⟩
  · exact ⟨fun h => absurd h ck233, fun h => absurd h (by simp)⟩
  · exact ⟨fun h => absurd h ck234, fun h => absurd h (by simp)⟩
  · exact ⟨fun h => absurd h ck235, fun h => absurd h (by simp)⟩
  · exact ⟨fun h => absurd h ck236, fun h => absurd h (by simp)⟩
  · exact ⟨fun h => absurd h ck237, fun h => absurd h (by simp)⟩
  · exact ⟨fun h => absurd h ck238, fun h => absurd h (by simp)⟩
  · exact ⟨fun h => absurd h ck239, fun h => absurd h (by simp)⟩
  · exact ⟨fun h => absurd h ck240, fun h => absurd h (by simp)⟩
  · exact ⟨fun h => absurd h ck241, fun h => absurd h (by simp)⟩
  · exact ⟨fun h => absurd h ck242, fun h => absurd h (by simp)⟩
  · exact ⟨fun h => absurd h ck243, fun h => absurd h (by simp)⟩
  · exact ⟨fun h => absurd h ck244, fun h => absurd h (by simp)⟩
  · exact ⟨fun h => absurd h ck245, fun h => absurd h (by simp)⟩
  · exact ⟨fun h => absurd h ck246, fun h => absurd h (by simp)⟩
  · exact ⟨fun h => absurd h ck247, fun h => absurd h (by simp)⟩
  · exact ⟨fun h => absurd h ck248, fun h => absurd h (by simp)⟩
  · exact ⟨fun h => absurd h ck249, fun h => absurd h (by simp)⟩
  · exact ⟨fun h => absurd h ck250, fun h => absurd h (by simp)⟩
  · exact ⟨fun h => absurd h ck251, fun h => absurd h (by simp)⟩
  · exact ⟨fun h => absurd h ck252, fun h => absurd h (by simp)⟩
  · exact ⟨fun h => absurd h ck253, fun h => absurd h (by simp)⟩
  · exact ⟨fun h => absurd h ck254, fun h => absurd h (by simp)⟩
  · exact ⟨fun h => absurd h ck255, fun h => absurd h (by simp)⟩
  · exact ⟨fun h => absurd h ck256, fun h => absurd h (by simp)⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a387760.main := by
  intro h1 h2
  ext k
  constructor
  · intro hb
    by_cases h : k ≤ 256
    · exact (h1 k h).1 hb
    · exact absurd hb (h2 k (by omega))
  · intro hm
    by_cases h : k ≤ 256
    · exact (h1 k h).2 hm
    · exfalso
      have hk : k = 1 ∨ k = 7 := by simpa using hm
      omega

end OMA.R_oeis_a387760_R1
