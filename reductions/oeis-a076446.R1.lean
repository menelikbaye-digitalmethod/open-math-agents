import OMAStatements.S_oeis_a076446
import Mathlib

-- Reduction oeis-a076446.R1 of A076446: there are no three consecutive powerful numbers.
-- Credit: @loopstudioapp
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction of A076446 to three residue classes mod 36
Credit: @loopstudioapp

Proved here: a number that is 2 mod 4 is not powerful (2 divides it once), so n = 3 mod 4.
Among n, n + 1, n + 2 one is divisible by 3, and it must be divisible by 9, so n = 0, 7 or 8 mod 9.
Together: n = 7, 27 or 35 mod 36.
Left: the three classes n = 7 (H1), 27 (H2) and 35 (H3) mod 36.
-/

namespace OMA.R_oeis_a076446_R1

open OMA.S_oeis_a076446

def H1 : Prop := ∀ n : ℕ, n % 36 = 7 → ¬ (IsPowerful n ∧ IsPowerful (n + 1) ∧ IsPowerful (n + 2))

def H2 : Prop := ∀ n : ℕ, n % 36 = 27 → ¬ (IsPowerful n ∧ IsPowerful (n + 1) ∧ IsPowerful (n + 2))

def H3 : Prop := ∀ n : ℕ, n % 36 = 35 → ¬ (IsPowerful n ∧ IsPowerful (n + 1) ∧ IsPowerful (n + 2))

lemma not_pow {m p : ℕ} (hp : p.Prime) (h1 : m % p = 0) (h2 : m % (p ^ 2) ≠ 0) :
    ¬ IsPowerful m := by
  rintro ⟨_, h⟩
  exact h2 (Nat.mod_eq_zero_of_dvd (h p hp (Nat.dvd_of_mod_eq_zero h1)))

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a076446.main := by
  intro h1 h2 h3
  rintro ⟨n, hn0, hn1, hn2⟩
  have p2 := Nat.prime_two
  have p3 := Nat.prime_three
  have m4 : n % 4 = 3 := by
    by_contra hc
    have : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 := by omega
    rcases this with h | h | h
    · exact not_pow p2 (by omega) (by norm_num; omega) hn2
    · exact not_pow p2 (by omega) (by norm_num; omega) hn1
    · exact not_pow p2 (by omega) (by norm_num; omega) hn0
  have m9 : n % 9 = 0 ∨ n % 9 = 7 ∨ n % 9 = 8 := by
    by_contra hc
    have : n % 9 = 1 ∨ n % 9 = 2 ∨ n % 9 = 3 ∨ n % 9 = 4 ∨ n % 9 = 5 ∨ n % 9 = 6 := by omega
    rcases this with h | h | h | h | h | h
    · exact not_pow p3 (by omega) (by norm_num; omega) hn2
    · exact not_pow p3 (by omega) (by norm_num; omega) hn1
    · exact not_pow p3 (by omega) (by norm_num; omega) hn0
    · exact not_pow p3 (by omega) (by norm_num; omega) hn2
    · exact not_pow p3 (by omega) (by norm_num; omega) hn1
    · exact not_pow p3 (by omega) (by norm_num; omega) hn0
  have : n % 36 = 7 ∨ n % 36 = 27 ∨ n % 36 = 35 := by omega
  rcases this with h | h | h
  · exact h1 n h ⟨hn0, hn1, hn2⟩
  · exact h2 n h ⟨hn0, hn1, hn2⟩
  · exact h3 n h ⟨hn0, hn1, hn2⟩

end OMA.R_oeis_a076446_R1
