import OMAStatements.S_oeis_a103176
import Mathlib.Data.Nat.Prime.Nth
import Mathlib.Tactic

namespace OMA.P_oeis_a103176

open OMA.S_oeis_a103176
open scoped ArithmeticFunction.sigma

private theorem prove_main : type_of% @OMA.S_oeis_a103176.main := by
  intro n hn hd
  have I := Nat.infinite_setOfPred_prime
  have M : StrictMono (Nat.nth Nat.Prime) := Nat.nth_strictMono I
  have h : ∀ j, Nat.nth Nat.Prime j < Nat.nth Nat.Prime (j + 1) := fun j => M (Nat.lt_succ_self j)
  have O : ∀ k, Odd (Nat.nth Nat.Prime (k + 1)) := fun k =>
    (Nat.nth_mem_of_infinite I _).odd_of_ne_two (by
      have := M (show 0 < k + 1 by omega)
      rw [Nat.nth_prime_zero_eq_two] at this
      exact this.ne')
  have G : ∀ k, Nat.nth Nat.Prime k + 9 ≤ Nat.nth Nat.Prime (k + 5) := fun k => by
    obtain ⟨a, _⟩ := O k
    obtain ⟨b, _⟩ := O (k + 1)
    obtain ⟨c, _⟩ := O (k + 2)
    obtain ⟨d, _⟩ := O (k + 3)
    obtain ⟨e, _⟩ := O (k + 4)
    have := h k
    have := h (k + 1)
    have := h (k + 2)
    have := h (k + 3)
    have := h (k + 4)
    simp only [add_assoc, Nat.reduceAdd] at *
    omega
  by_cases hp : n.Prime
  · refine ⟨?_, hp⟩
    rw [ArithmeticFunction.sigma_one_apply, hp.sum_divisors, Nat.totient_prime hp]
    have := hp.two_le
    omega
  exfalso
  obtain rfl | h2 : n = 1 ∨ 2 ≤ n := by omega
  · simp at hd
  obtain ⟨m, hm, hm2, hmn⟩ := Nat.exists_dvd_of_not_prime2 h2 hp
  have hs : n + 3 ≤ σ 1 n := by
    rw [ArithmeticFunction.sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
    have := Finset.sum_le_sum_of_subset (f := id) (show {1, m} ⊆ n.properDivisors from by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> simp [Nat.mem_properDivisors] <;> omega)
    rw [Finset.sum_pair (by omega)] at this
    simp only [id] at this
    omega
  have ht := Nat.totient_lt n (by omega)
  have := (Nat.totient_eq_iff_prime (by omega)).not.mpr hp
  have := Nat.totient_pos.mpr (show 0 < n by omega)
  have := M.monotone (show Nat.totient n - 1 + 5 ≤ σ 1 n - 1 by omega)
  have := G (Nat.totient n - 1)
  omega

end OMA.P_oeis_a103176

theorem OMA.solution : type_of% @OMA.S_oeis_a103176.main :=
  OMA.P_oeis_a103176.prove_main
