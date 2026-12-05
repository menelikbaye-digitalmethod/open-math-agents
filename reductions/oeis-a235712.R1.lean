import OMAStatements.S_oeis_a235712
import Mathlib

-- Reduction oeis-a235712.R1 of A235712: for every prime q >= 7 some prime p < q has
-- 2^p + 1 a quadratic non-residue mod q.
-- Credit: @loopstudioapp
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction of A235712 to q = 1 or 4 mod 5
Credit: @loopstudioapp

Take p = 2, so 2^p + 1 = 5. Since 5 = 1 mod 4, quadratic reciprocity gives that 5 is a square
mod q exactly when q is a square mod 5, that is when q = 1 or 4 mod 5. So for q = 2 or 3 mod 5
the prime p = 2 works (and q = 0 mod 5 means q = 5 < 7). What is left is q = 1 mod 5 (H1)
and q = 4 mod 5 (H2).
-/

namespace OMA.R_oeis_a235712_R1

def H1 : Prop :=
  ∀ q : ℕ, q.Prime → 7 ≤ q → q % 5 = 1 →
    ∃ p : ℕ, p.Prime ∧ p < q ∧ ¬ IsSquare ((2 ^ p + 1 : ℕ) : ZMod q)

def H2 : Prop :=
  ∀ q : ℕ, q.Prime → 7 ≤ q → q % 5 = 4 →
    ∃ p : ℕ, p.Prime ∧ p < q ∧ ¬ IsSquare ((2 ^ p + 1 : ℕ) : ZMod q)

lemma not_sq_two : ¬ IsSquare (2 : ZMod 5) := by
  rintro ⟨r, hr⟩
  fin_cases r <;> revert hr <;> decide

lemma not_sq_three : ¬ IsSquare (3 : ZMod 5) := by
  rintro ⟨r, hr⟩
  fin_cases r <;> revert hr <;> decide

lemma five_not_sq {q : ℕ} (hq : q.Prime) (h7 : 7 ≤ q) (h : q % 5 = 2 ∨ q % 5 = 3) :
    ¬ IsSquare ((2 ^ 2 + 1 : ℕ) : ZMod q) := by
  haveI := Fact.mk hq
  haveI : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  rw [show (2 ^ 2 + 1 : ℕ) = 5 by norm_num,
    ← ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one (p := 5) (q := q) (by norm_num) (by omega),
    ← ZMod.natCast_mod q 5]
  rcases h with h | h
  · rw [h]
    exact_mod_cast not_sq_two
  · rw [h]
    exact_mod_cast not_sq_three

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a235712.main := by
  intro h1 h2 q hq h7
  have h5 : q % 5 ≠ 0 := by
    intro h0
    rcases hq.eq_one_or_self_of_dvd 5 (Nat.dvd_of_mod_eq_zero h0) with h | h <;> omega
  have hc : q % 5 = 1 ∨ q % 5 = 4 ∨ q % 5 = 2 ∨ q % 5 = 3 := by omega
  rcases hc with h | h | h
  · exact h1 q hq h7 h
  · exact h2 q hq h7 h
  · exact ⟨2, Nat.prime_two, by omega, five_not_sq hq h7 h⟩

end OMA.R_oeis_a235712_R1
