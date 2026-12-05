import OMAStatements.S_oeis_a047222
import Mathlib

-- Reduction oeis-a047222.R1 of A047222: infinitely many primes p with p^2 - 6m and p^2 + 6m prime
-- exactly when m = 0, 2 or 3 mod 5.
-- Credit: @loopstudioapp
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction of A047222 to the existence direction
Credit: @loopstudioapp

Proved here: if m = 1 or 4 mod 5 the set is finite. For a prime p other than 5, p^2 = 1 or 4
mod 5, and 6m = m mod 5 is 1 or 4, so 5 divides p^2 - 6m or p^2 + 6m. Being prime, that number
is 5; p^2 + 6m >= 10, so p^2 = 6m + 5, and every p in the set is at most 6m + 5.
What is left is that the set is infinite for m = 0 mod 5 (H1) and for m = 2 or 3 mod 5 (H2).
-/

namespace OMA.R_oeis_a047222_R1

def H1 : Prop :=
  ∀ m : ℕ, 0 < m → ¬ IsSquare (6 * m) → m % 5 = 0 →
    Set.Infinite {p : ℕ | Nat.Prime p ∧ 6 * m < p ^ 2 ∧
      Nat.Prime (p ^ 2 - 6 * m) ∧ Nat.Prime (p ^ 2 + 6 * m)}

def H2 : Prop :=
  ∀ m : ℕ, 0 < m → ¬ IsSquare (6 * m) → (m % 5 = 2 ∨ m % 5 = 3) →
    Set.Infinite {p : ℕ | Nat.Prime p ∧ 6 * m < p ^ 2 ∧
      Nat.Prime (p ^ 2 - 6 * m) ∧ Nat.Prime (p ^ 2 + 6 * m)}

lemma sq_mod_five {p : ℕ} (h : p % 5 ≠ 0) : p ^ 2 % 5 = 1 ∨ p ^ 2 % 5 = 4 := by
  rw [Nat.pow_mod]
  have : p % 5 < 5 := Nat.mod_lt _ (by norm_num)
  interval_cases hr : p % 5 <;> simp_all

lemma finite_case {m : ℕ} (hm : 0 < m) (h14 : m % 5 = 1 ∨ m % 5 = 4) :
    Set.Finite {p : ℕ | Nat.Prime p ∧ 6 * m < p ^ 2 ∧
      Nat.Prime (p ^ 2 - 6 * m) ∧ Nat.Prime (p ^ 2 + 6 * m)} := by
  apply (Set.finite_Iic (6 * m + 5)).subset
  rintro p ⟨hp, hlt, h1, h2⟩
  simp only [Set.mem_Iic]
  by_contra hbig
  push_neg at hbig
  have hp5 : p % 5 ≠ 0 := by
    intro h0
    rcases hp.eq_one_or_self_of_dvd 5 (Nat.dvd_of_mod_eq_zero h0) with h | h <;> omega
  have hsq := sq_mod_five hp5
  have hle : p ≤ p ^ 2 := Nat.le_self_pow (by norm_num) p
  generalize p ^ 2 = X at hsq hle hlt h1 h2
  have hcase : (X - 6 * m) % 5 = 0 ∨ (X + 6 * m) % 5 = 0 := by omega
  rcases hcase with h | h
  · rcases h1.eq_one_or_self_of_dvd 5 (Nat.dvd_of_mod_eq_zero h) with h' | h' <;> omega
  · rcases h2.eq_one_or_self_of_dvd 5 (Nat.dvd_of_mod_eq_zero h) with h' | h' <;> omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a047222.main := by
  intro h1 h2 m hm hsq
  constructor
  · intro hinf
    by_contra hc
    exact hinf (finite_case hm (by omega))
  · rintro (h | h | h)
    · exact h1 m hm hsq h
    · exact h2 m hm hsq (Or.inl h)
    · exact h2 m hm hsq (Or.inr h)

end OMA.R_oeis_a047222_R1
