import OMAStatements.S_oeis_a111093
import Mathlib

open OMA.S_oeis_a111093 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a111093.main := by
  have T (n : ℕ) : position (n+5) % 10 = (position n + 5*n + 5) % 10 := by
    have : position (n+5) = position n + 5*n^2 + 30*n + 55 := by
      simp [position]
      ring
    have e : n^2 % 2 = n % 2 := by
      rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩ <;> ring_nf <;> omega
    omega
  have st (m : ℕ) : a (m+1) = a m + ((position (m+1) % 10 : ℕ) : ℤ) := rfl
  have h (n : ℕ) : a (n+16) = a (n+15) + a (n+11) - a (n+10) - a (n+6) + a (n+5) + a (n+1) - a n := by
    have s0 := st n
    have s1 := st (n+5)
    have s2 := st (n+10)
    have s3 := st (n+15)
    have t0 := T (n+1)
    have t1 := T (n+6)
    have t2 := T (n+11)
    simp only [add_assoc, Nat.reduceAdd] at s0 s1 s2 s3 t0 t1 t2
    omega
  constructor
  · intro n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    exact h k
  · intro x
    rw [mul_comm]
    ext (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | n) <;>
    simp [x, pow_succ, mul_sub, mul_add, ← mul_assoc, coeff_succ_mul_X, coeff_X, coeff_mul_C,
      ← map_ofNat (C : ℤ →+* _), -eq_intCast] <;>
    first | linarith [h n] | simp [a, position]
