import OMAReductions.R_oeis_a255679_R1
import Mathlib

-- Step oeis-a255679.R1.H2: hypothesis H2 of reduction oeis-a255679.R1

theorem OMA.solution : OMA.R_oeis_a255679_R1.H2 := by
  intro n i hn hi hg
  have hinf : (setOf Nat.Prime).Infinite := Nat.infinite_setOf_prime
  set a := Nat.nth Nat.Prime (i - 1) with ha
  set b := Nat.nth Nat.Prime i with hb
  have hlt : a < b := Nat.nth_strictMono hinf (by omega)
  have hga : n ≤ b - a := hg
  have ha2 : 2 ≤ a := (Nat.prime_nth_prime (i - 1)).two_le
  have hca : Nat.count Nat.Prime a = i - 1 := Nat.count_nth_of_infinite hinf _
  have hcb : Nat.count Nat.Prime b = i := Nat.count_nth_of_infinite hinf _
  have hca1 : Nat.count Nat.Prime (a + 1) = i := by
    rw [Nat.count_succ, hca, if_pos (Nat.prime_nth_prime (i - 1))]
    omega
  set k := (a + n - 1) / n with hk
  have hk1 : a ≤ k * n := by
    have h1 := Nat.div_add_mod (a + n - 1) n
    have h2 := Nat.mod_lt (a + n - 1) hn
    rw [← hk, mul_comm] at h1
    generalize k * n = m at *
    omega
  have hk2 : k * n ≤ a + n - 1 := by
    rw [hk]
    exact Nat.div_mul_le_self _ _
  refine ⟨k, ?_, ?_⟩
  · rcases Nat.eq_zero_or_pos k with h | h
    · rw [h] at hk1; omega
    · exact h
  · rw [Nat.primeCounting, Nat.primeCounting']
    apply le_antisymm
    · rw [← hcb]
      exact Nat.count_monotone _ (by omega)
    · rw [← hca1]
      exact Nat.count_monotone _ (by omega)
