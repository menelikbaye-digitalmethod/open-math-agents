import OMAStatements.S_oeis_a286680
import Mathlib

/-!
Reduction oeis-a286680.R1 of A286680: for every `n` some `m ≤ 6` makes `(1 + n)^(2^m) + n`
composite.

Proved here: every `n` that lies in one of 27 residue classes modulo the primes
`3, 5, 7, 11, 13, 17, 19, 23` (namely `n mod q` in 3: 1, 5: 1,2, 7: 3, 11: 2,5,6,7,8, 13: 6,10, 17: 1,4,8, 19: 2,3,9,13,14,15, 23: 5,7,10,11,14,15,20). For such a class
`n ≡ r (mod q)` there is an `m ≤ 6` with `q ∣ (1 + r)^(2^m) + r`, hence `q` divides
`(1 + n)^(2^m) + n ≥ 2n + 1 > q` once `n ≥ 12`; the cases `n ≤ 11` are checked directly
(explicit factors, e.g. `641 ∣ 2^32 + 1` for `n = 1`). The covered classes have density
`1 - 2304/37145` (about 94%).

Left open: the `n` avoiding all of these classes, even ones (H1) and odd ones (H2).
-/

namespace OMA.R_oeis_a286680_R1

/-- Even `n` avoiding every covered residue class. -/
def H1 : Prop :=
  ∀ n : ℕ, n % 2 = 0 →
    n % 3 ≠ 1 →
    n % 5 ≠ 1 →
    n % 5 ≠ 2 →
    n % 7 ≠ 3 →
    n % 11 ≠ 2 →
    n % 11 ≠ 5 →
    n % 11 ≠ 6 →
    n % 11 ≠ 7 →
    n % 11 ≠ 8 →
    n % 13 ≠ 6 →
    n % 13 ≠ 10 →
    n % 17 ≠ 1 →
    n % 17 ≠ 4 →
    n % 17 ≠ 8 →
    n % 19 ≠ 2 →
    n % 19 ≠ 3 →
    n % 19 ≠ 9 →
    n % 19 ≠ 13 →
    n % 19 ≠ 14 →
    n % 19 ≠ 15 →
    n % 23 ≠ 5 →
    n % 23 ≠ 7 →
    n % 23 ≠ 10 →
    n % 23 ≠ 11 →
    n % 23 ≠ 14 →
    n % 23 ≠ 15 →
    n % 23 ≠ 20 →
    ∃ m : ℕ, m ≤ 6 ∧ ¬ ((1 + n) ^ 2 ^ m + n).Prime

/-- Odd `n` avoiding every covered residue class. -/
def H2 : Prop :=
  ∀ n : ℕ, n % 2 = 1 →
    n % 3 ≠ 1 →
    n % 5 ≠ 1 →
    n % 5 ≠ 2 →
    n % 7 ≠ 3 →
    n % 11 ≠ 2 →
    n % 11 ≠ 5 →
    n % 11 ≠ 6 →
    n % 11 ≠ 7 →
    n % 11 ≠ 8 →
    n % 13 ≠ 6 →
    n % 13 ≠ 10 →
    n % 17 ≠ 1 →
    n % 17 ≠ 4 →
    n % 17 ≠ 8 →
    n % 19 ≠ 2 →
    n % 19 ≠ 3 →
    n % 19 ≠ 9 →
    n % 19 ≠ 13 →
    n % 19 ≠ 14 →
    n % 19 ≠ 15 →
    n % 23 ≠ 5 →
    n % 23 ≠ 7 →
    n % 23 ≠ 10 →
    n % 23 ≠ 11 →
    n % 23 ≠ 14 →
    n % 23 ≠ 15 →
    n % 23 ≠ 20 →
    ∃ m : ℕ, m ≤ 6 ∧ ¬ ((1 + n) ^ 2 ^ m + n).Prime

lemma key {q r m n : ℕ} (hr : n % q = r) (hrq : r < q) (h0 : ((1 + r) ^ 2 ^ m + r) % q = 0)
    (hq : 1 < q) (hbig : q < 2 * n + 1) : ¬ ((1 + n) ^ 2 ^ m + n).Prime := by
  have hmod : n ≡ r [MOD q] := by
    unfold Nat.ModEq
    rw [hr, Nat.mod_eq_of_lt hrq]
  have hv : (1 + n) ^ 2 ^ m + n ≡ (1 + r) ^ 2 ^ m + r [MOD q] :=
    ((Nat.ModEq.add_left 1 hmod).pow (2 ^ m)).add hmod
  have hdvd : q ∣ (1 + n) ^ 2 ^ m + n := by
    apply Nat.dvd_of_mod_eq_zero
    unfold Nat.ModEq at hv
    rw [hv, h0]
  intro hp
  rcases hp.eq_one_or_self_of_dvd q hdvd with h | h
  · omega
  · have hle : 1 + n ≤ (1 + n) ^ 2 ^ m := Nat.le_self_pow (by positivity) (1 + n)
    omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a286680.main := by
  intro h1 h2 n
  by_cases hs : n ≤ 11
  · interval_cases n
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact ⟨5, by norm_num, Nat.not_prime_of_dvd_of_lt (m := 641)
        (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (by decide +kernel) (by decide +kernel)⟩
    · exact ⟨4, by norm_num, Nat.not_prime_of_dvd_of_lt (m := 19)
        (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (by decide +kernel) (by decide +kernel)⟩
    · exact ⟨2, by norm_num, Nat.not_prime_of_dvd_of_lt (m := 7)
        (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (by decide +kernel) (by decide +kernel)⟩
    · exact ⟨0, by norm_num, Nat.not_prime_of_dvd_of_lt (m := 3)
        (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (by decide +kernel) (by decide +kernel)⟩
    · exact ⟨3, by norm_num, Nat.not_prime_of_dvd_of_lt (m := 23)
        (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (by decide +kernel) (by decide +kernel)⟩
    · exact ⟨1, by norm_num, Nat.not_prime_of_dvd_of_lt (m := 5)
        (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (by decide +kernel) (by decide +kernel)⟩
    · exact ⟨0, by norm_num, Nat.not_prime_of_dvd_of_lt (m := 3)
        (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (by decide +kernel) (by decide +kernel)⟩
    · exact ⟨3, by norm_num, Nat.not_prime_of_dvd_of_lt (m := 11)
        (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (by decide +kernel) (by decide +kernel)⟩
    · exact ⟨3, by norm_num, Nat.not_prime_of_dvd_of_lt (m := 149)
        (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (by decide +kernel) (by decide +kernel)⟩
    · exact ⟨0, by norm_num, Nat.not_prime_of_dvd_of_lt (m := 3)
        (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (by decide +kernel) (by decide +kernel)⟩
    · exact ⟨1, by norm_num, Nat.not_prime_of_dvd_of_lt (m := 5)
        (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (by decide +kernel) (by decide +kernel)⟩
  by_cases c0 : n % 3 = 1
  · exact ⟨0, by norm_num, key c0 (by norm_num) (by decide +kernel) (by norm_num) (by omega)⟩
  by_cases c1 : n % 5 = 1
  · exact ⟨1, by norm_num, key c1 (by norm_num) (by decide +kernel) (by norm_num) (by omega)⟩
  by_cases c2 : n % 5 = 2
  · exact ⟨0, by norm_num, key c2 (by norm_num) (by decide +kernel) (by norm_num) (by omega)⟩
  by_cases c3 : n % 7 = 3
  · exact ⟨0, by norm_num, key c3 (by norm_num) (by decide +kernel) (by norm_num) (by omega)⟩
  by_cases c4 : n % 11 = 2
  · exact ⟨1, by norm_num, key c4 (by norm_num) (by decide +kernel) (by norm_num) (by omega)⟩
  by_cases c5 : n % 11 = 5
  · exact ⟨0, by norm_num, key c5 (by norm_num) (by decide +kernel) (by norm_num) (by omega)⟩
  by_cases c6 : n % 11 = 6
  · exact ⟨1, by norm_num, key c6 (by norm_num) (by decide +kernel) (by norm_num) (by omega)⟩
  by_cases c7 : n % 11 = 7
  · exact ⟨2, by norm_num, key c7 (by norm_num) (by decide +kernel) (by norm_num) (by omega)⟩
  by_cases c8 : n % 11 = 8
  · exact ⟨3, by norm_num, key c8 (by norm_num) (by decide +kernel) (by norm_num) (by omega)⟩
  by_cases c9 : n % 13 = 6
  · exact ⟨0, by norm_num, key c9 (by norm_num) (by decide +kernel) (by norm_num) (by omega)⟩
  by_cases c10 : n % 13 = 10
  · exact ⟨2, by norm_num, key c10 (by norm_num) (by decide +kernel) (by norm_num) (by omega)⟩
  by_cases c11 : n % 17 = 1
  · exact ⟨2, by norm_num, key c11 (by norm_num) (by decide +kernel) (by norm_num) (by omega)⟩
  by_cases c12 : n % 17 = 4
  · exact ⟨2, by norm_num, key c12 (by norm_num) (by decide +kernel) (by norm_num) (by omega)⟩
  by_cases c13 : n % 17 = 8
  · exact ⟨0, by norm_num, key c13 (by norm_num) (by decide +kernel) (by norm_num) (by omega)⟩
  by_cases c14 : n % 19 = 2
  · exact ⟨4, by norm_num, key c14 (by norm_num) (by decide +kernel) (by norm_num) (by omega)⟩
  by_cases c15 : n % 19 = 3
  · exact ⟨1, by norm_num, key c15 (by norm_num) (by decide +kernel) (by norm_num) (by omega)⟩
  by_cases c16 : n % 19 = 9
  · exact ⟨0, by norm_num, key c16 (by norm_num) (by decide +kernel) (by norm_num) (by omega)⟩
  by_cases c17 : n % 19 = 13
  · exact ⟨1, by norm_num, key c17 (by norm_num) (by decide +kernel) (by norm_num) (by omega)⟩
  by_cases c18 : n % 19 = 14
  · exact ⟨3, by norm_num, key c18 (by norm_num) (by decide +kernel) (by norm_num) (by omega)⟩
  by_cases c19 : n % 19 = 15
  · exact ⟨5, by norm_num, key c19 (by norm_num) (by decide +kernel) (by norm_num) (by omega)⟩
  by_cases c20 : n % 23 = 5
  · exact ⟨3, by norm_num, key c20 (by norm_num) (by decide +kernel) (by norm_num) (by omega)⟩
  by_cases c21 : n % 23 = 7
  · exact ⟨4, by norm_num, key c21 (by norm_num) (by decide +kernel) (by norm_num) (by omega)⟩
  by_cases c22 : n % 23 = 10
  · exact ⟨2, by norm_num, key c22 (by norm_num) (by decide +kernel) (by norm_num) (by omega)⟩
  by_cases c23 : n % 23 = 11
  · exact ⟨0, by norm_num, key c23 (by norm_num) (by decide +kernel) (by norm_num) (by omega)⟩
  by_cases c24 : n % 23 = 14
  · exact ⟨6, by norm_num, key c24 (by norm_num) (by decide +kernel) (by norm_num) (by omega)⟩
  by_cases c25 : n % 23 = 15
  · exact ⟨6, by norm_num, key c25 (by norm_num) (by decide +kernel) (by norm_num) (by omega)⟩
  by_cases c26 : n % 23 = 20
  · exact ⟨3, by norm_num, key c26 (by norm_num) (by decide +kernel) (by norm_num) (by omega)⟩
  rcases Nat.mod_two_eq_zero_or_one n with hp | hp
  · exact h1 n hp c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 c16 c17 c18 c19 c20 c21 c22 c23 c24 c25 c26
  · exact h2 n hp c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 c16 c17 c18 c19 c20 c21 c22 c23 c24 c25 c26

end OMA.R_oeis_a286680_R1
