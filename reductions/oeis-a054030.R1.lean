import OMAStatements.S_oeis_a054030
import Mathlib

-- Reduction oeis-a054030.R1 of A054030: each abundancy k != 2 has finitely many k-perfect numbers.
-- Credit: @loopstudioapp
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction of A054030 to k >= 3
Credit: @loopstudioapp

For n > 0 we have sigma(n) >= n, with sigma(n) >= n + 1 once n >= 2 (1 is a proper divisor).
So sigma(n) = 0 never holds and sigma(n) = n only for n = 1: the cases k = 0 and k = 1 give
finite sets. What is left is the case k = 3 (triperfect numbers, H1) and k >= 4 (H2).
-/

namespace OMA.R_oeis_a054030_R1

open ArithmeticFunction

/-- There are finitely many triperfect numbers. -/
def H1 : Prop := {n : ℕ | 0 < n ∧ sigma 1 n = 3 * n}.Finite

/-- For each k >= 4 there are finitely many k-perfect numbers. -/
def H2 : Prop := ∀ k : ℕ, 4 ≤ k → {n : ℕ | 0 < n ∧ sigma 1 n = k * n}.Finite

lemma sigma_ge {n : ℕ} (hn : 2 ≤ n) : n + 1 ≤ sigma 1 n := by
  have h1 : 1 ∈ n.properDivisors := Nat.one_mem_properDivisors_iff_one_lt.2 hn
  rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
  have := Finset.single_le_sum (f := fun i : ℕ => i) (fun i _ => Nat.zero_le i) h1
  omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a054030.main := by
  intro h1 h2 k hk
  rcases Nat.lt_or_ge k 3 with hk3 | hk3
  · apply (Set.finite_singleton 1).subset
    rintro n ⟨hn, hs⟩
    rw [Set.mem_singleton_iff]
    by_contra hn1
    have := sigma_ge (show 2 ≤ n by omega)
    have hk' : k = 0 ∨ k = 1 := by omega
    rcases hk' with rfl | rfl <;> omega
  · rcases Nat.lt_or_ge k 4 with hk4 | hk4
    · have : k = 3 := by omega
      subst this
      exact h1
    · exact h2 k hk4

end OMA.R_oeis_a054030_R1
