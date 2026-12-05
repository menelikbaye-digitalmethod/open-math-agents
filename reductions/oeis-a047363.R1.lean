import OMAStatements.S_oeis_a047363
import Mathlib

-- Reduction oeis-a047363.R1 of A047363: infinitely many primes p with p^3 - 6m and p^3 + 6m prime
-- exactly when m = 0, 2, 3, 4 or 5 mod 7.
-- Credit: @loopstudioapp
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction of A047363 to the existence direction
Credit: @loopstudioapp

Proved here: if m = 1 or 6 mod 7 the set is finite. For a prime p other than 7, p^3 = 1 or 6
mod 7, and 6m is 6 or 1 mod 7, so 7 divides p^3 - 6m or p^3 + 6m. Being prime, that number
is 7; p^3 + 6m >= 13, so p^3 = 6m + 7, and every p in the set is at most 6m + 7.
What is left is that the set is infinite for m = 0 mod 7 (H1) and for m = 2, 3, 4 or 5 mod 7 (H2).
-/

namespace OMA.R_oeis_a047363_R1

def H1 : Prop :=
  ∀ m : ℕ, 0 < m → (∀ k : ℕ, 6 * m ≠ k ^ 3) → m % 7 = 0 →
    Set.Infinite {p : ℕ | Nat.Prime p ∧ 6 * m < p ^ 3 ∧
      Nat.Prime (p ^ 3 - 6 * m) ∧ Nat.Prime (p ^ 3 + 6 * m)}

def H2 : Prop :=
  ∀ m : ℕ, 0 < m → (∀ k : ℕ, 6 * m ≠ k ^ 3) →
    (m % 7 = 2 ∨ m % 7 = 3 ∨ m % 7 = 4 ∨ m % 7 = 5) →
    Set.Infinite {p : ℕ | Nat.Prime p ∧ 6 * m < p ^ 3 ∧
      Nat.Prime (p ^ 3 - 6 * m) ∧ Nat.Prime (p ^ 3 + 6 * m)}

lemma cube_mod_seven {p : ℕ} (h : p % 7 ≠ 0) : p ^ 3 % 7 = 1 ∨ p ^ 3 % 7 = 6 := by
  rw [Nat.pow_mod]
  have : p % 7 < 7 := Nat.mod_lt _ (by norm_num)
  interval_cases hr : p % 7 <;> simp_all

lemma finite_case {m : ℕ} (hm : 0 < m) (h16 : m % 7 = 1 ∨ m % 7 = 6) :
    Set.Finite {p : ℕ | Nat.Prime p ∧ 6 * m < p ^ 3 ∧
      Nat.Prime (p ^ 3 - 6 * m) ∧ Nat.Prime (p ^ 3 + 6 * m)} := by
  apply (Set.finite_Iic (6 * m + 7)).subset
  rintro p ⟨hp, hlt, h1, h2⟩
  simp only [Set.mem_Iic]
  by_contra hbig
  push_neg at hbig
  have hp7 : p % 7 ≠ 0 := by
    intro h0
    rcases hp.eq_one_or_self_of_dvd 7 (Nat.dvd_of_mod_eq_zero h0) with h | h <;> omega
  have hcu := cube_mod_seven hp7
  have hle : p ≤ p ^ 3 := Nat.le_self_pow (by norm_num) p
  generalize p ^ 3 = X at hcu hle hlt h1 h2
  have hcase : (X - 6 * m) % 7 = 0 ∨ (X + 6 * m) % 7 = 0 := by omega
  rcases hcase with h | h
  · rcases h1.eq_one_or_self_of_dvd 7 (Nat.dvd_of_mod_eq_zero h) with h' | h' <;> omega
  · rcases h2.eq_one_or_self_of_dvd 7 (Nat.dvd_of_mod_eq_zero h) with h' | h' <;> omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a047363.main := by
  intro h1 h2 m hm hcube
  constructor
  · intro hinf
    by_contra hc
    exact hinf (finite_case hm (by omega))
  · rintro (h | h | h | h | h)
    · exact h1 m hm hcube h
    · exact h2 m hm hcube (Or.inl h)
    · exact h2 m hm hcube (Or.inr (Or.inl h))
    · exact h2 m hm hcube (Or.inr (Or.inr (Or.inl h)))
    · exact h2 m hm hcube (Or.inr (Or.inr (Or.inr h)))

end OMA.R_oeis_a047363_R1
