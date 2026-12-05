import OMAStatements.S_oeis_a241604
import Mathlib

-- Reduction oeis-a241604.R1 of A241604: for n > 2 some Fibonacci number F(k) with 2 F(k) < prime(n)
-- is a quadratic non-residue mod prime(n).
-- Credit: @loopstudioapp
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction of A241604 to p = 1 or 23 mod 24 and p = 1 or 4 mod 5
Credit: @loopstudioapp

Let p = prime(n) >= 5. Use F(3) = 2, F(4) = 3, F(5) = 5:
* 2 is a non-square mod p for p = 3 or 5 mod 8 (and 4 < p);
* by quadratic reciprocity 3 is a non-square mod p for p = 5 or 7 mod 12 (and 6 < p, since p = 5
  was already covered);
* by reciprocity 5 is a non-square mod p for p = 2 or 3 mod 5 (and 10 < p, since the remaining p
  are 1 or 23 mod 24).
What is left is p = 1 mod 24 (H1) or p = 23 mod 24 (H2), with p = 1 or 4 mod 5.
-/

namespace OMA.R_oeis_a241604_R1

open OMA.S_oeis_a241604

def H1 : Prop :=
  ∀ n : ℕ, 2 < n → pr n % 24 = 1 → (pr n % 5 = 1 ∨ pr n % 5 = 4) →
    ∃ k : ℕ, 2 * Nat.fib k < pr n ∧ ¬ IsSquare ((Nat.fib k : ℕ) : ZMod (pr n))

def H2 : Prop :=
  ∀ n : ℕ, 2 < n → pr n % 24 = 23 → (pr n % 5 = 1 ∨ pr n % 5 = 4) →
    ∃ k : ℕ, 2 * Nat.fib k < pr n ∧ ¬ IsSquare ((Nat.fib k : ℕ) : ZMod (pr n))

lemma not_sq_two_z3 : ¬ IsSquare (2 : ZMod 3) := by
  rintro ⟨r, hr⟩
  fin_cases r <;> revert hr <;> decide

lemma sq_one_z3 : IsSquare (1 : ZMod 3) := ⟨1, by decide⟩

lemma not_sq_two_z5 : ¬ IsSquare (2 : ZMod 5) := by
  rintro ⟨r, hr⟩
  fin_cases r <;> revert hr <;> decide

lemma not_sq_three_z5 : ¬ IsSquare (3 : ZMod 5) := by
  rintro ⟨r, hr⟩
  fin_cases r <;> revert hr <;> decide

lemma two_case {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (h : p % 8 = 3 ∨ p % 8 = 5) :
    ¬ IsSquare (((Nat.fib 3 : ℕ) : ℕ) : ZMod p) := by
  rw [show Nat.fib 3 = 2 by decide, Nat.cast_ofNat, ZMod.exists_sq_eq_two_iff hp2]
  omega

lemma three_case {p : ℕ} [hp : Fact p.Prime] (hp3 : p ≠ 3) (h : p % 12 = 5 ∨ p % 12 = 7) :
    ¬ IsSquare (((Nat.fib 4 : ℕ) : ℕ) : ZMod p) := by
  haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  rw [show Nat.fib 4 = 3 by decide]
  rcases h with h | h
  · rw [ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one (p := p) (q := 3) (by omega) (by norm_num),
      ← ZMod.natCast_mod p 3, show p % 3 = 2 by omega]
    exact_mod_cast not_sq_two_z3
  · rw [ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_three (p := p) (q := 3) (by omega) (by norm_num)
      hp3, ← ZMod.natCast_mod p 3, show p % 3 = 1 by omega]
    push_neg
    exact_mod_cast sq_one_z3

lemma five_case {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) (h : p % 5 = 2 ∨ p % 5 = 3) :
    ¬ IsSquare (((Nat.fib 5 : ℕ) : ℕ) : ZMod p) := by
  haveI : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  rw [show Nat.fib 5 = 5 by decide,
    ← ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one (p := 5) (q := p) (by norm_num) hp2,
    ← ZMod.natCast_mod p 5]
  rcases h with h | h
  · rw [h]
    exact_mod_cast not_sq_two_z5
  · rw [h]
    exact_mod_cast not_sq_three_z5

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a241604.main := by
  intro h1 h2 n hn
  have hp : (pr n).Prime := Nat.prime_nth_prime _
  have hp5 : 5 ≤ pr n := by
    have := Nat.nth_monotone Nat.infinite_setOf_prime (show 2 ≤ n - 1 by omega)
    rw [Nat.nth_prime_two_eq_five] at this
    exact this
  haveI := Fact.mk hp
  have hp2 : pr n ≠ 2 := by omega
  have hp3 : pr n ≠ 3 := by omega
  have hodd : pr n % 2 = 1 := by
    rcases hp.eq_two_or_odd with h | h
    · omega
    · exact h
  have h3 : pr n % 3 ≠ 0 := by
    intro h0
    rcases hp.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h0) with h | h <;> omega
  by_cases c8 : pr n % 8 = 3 ∨ pr n % 8 = 5
  · exact ⟨3, by rw [show Nat.fib 3 = 2 by decide]; omega, two_case hp2 c8⟩
  by_cases c12 : pr n % 12 = 5 ∨ pr n % 12 = 7
  · exact ⟨4, by rw [show Nat.fib 4 = 3 by decide]; omega, three_case hp3 c12⟩
  have h24 : pr n % 24 = 1 ∨ pr n % 24 = 23 := by omega
  have h5 : pr n % 5 ≠ 0 := by
    intro h0
    rcases hp.eq_one_or_self_of_dvd 5 (Nat.dvd_of_mod_eq_zero h0) with h | h <;> omega
  by_cases c5 : pr n % 5 = 2 ∨ pr n % 5 = 3
  · exact ⟨5, by rw [show Nat.fib 5 = 5 by decide]; omega, five_case hp2 c5⟩
  have h14 : pr n % 5 = 1 ∨ pr n % 5 = 4 := by omega
  rcases h24 with h | h
  · exact h1 n hn h h14
  · exact h2 n hn h h14

end OMA.R_oeis_a241604_R1
