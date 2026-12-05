import OMAStatements.S_oeis_a177900
import Mathlib
/-!
The distinct-prime Goldbach implication is credited to T. D. Noe in OEIS A177900.
The formalization uses the bounded inverse test for arbitrary nontrivial aliquot sums.
-/
namespace OMA.R_oeis_a177900_R1
open OMA.S_oeis_a177900

/-- The remaining possible exceptions have no distinct-prime Goldbach representation of p-1. -/
def H1 : Prop := ∀ p : ℕ, p.Prime → 11≤p →
    ¬(∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q≠r ∧ 1+q+r=p) →
    ∃ k : ℕ, 0<k ∧ k≤(p-1)^2 ∧ properDivSum k=p

/-- Exact bounded test for vanishing, including the two untouchable primes. -/
def H2 : Prop := ∀ n : ℕ, let p := Nat.nth Nat.Prime n
    a n=0 ↔ p=2 ∨ p=5 ∨
    (11≤p ∧ ¬(∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q≠r ∧ 1+q+r=p) ∧
      ∀ k : ℕ, 0<k → k≤(p-1)^2 → properDivSum k≠p)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a177900.main := by
  intro residual test n
  have inj := Nat.nth_injective Nat.infinite_setOfPred_prime
  constructor
  · intro h
    rcases (test n).mp h with h | h | ⟨big,miss,none⟩
    · exact Or.inl (inj (h.trans Nat.nth_prime_zero_eq_two.symm))
    · exact Or.inr (inj (h.trans Nat.nth_prime_two_eq_five.symm))
    · obtain ⟨k,hk,hsize,he⟩ := residual _ (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _) big miss
      exact False.elim (none k hk hsize he)
  · rintro (rfl|rfl)
    · exact (test _).mpr (Or.inl Nat.nth_prime_zero_eq_two)
    · exact (test _).mpr (Or.inr (Or.inl Nat.nth_prime_two_eq_five))
end OMA.R_oeis_a177900_R1
