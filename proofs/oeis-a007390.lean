import OMAStatements.S_oeis_a007390
import Mathlib

open OMA.S_oeis_a007390 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a007390.main := by
  have h (n : ℕ) : a (n+8) = a (n+7) + 3*a (n+6) - 2*a (n+5) - 3*a (n+4) + a (n+3) + a (n+2) := by
    obtain ⟨i, rfl | rfl⟩ := Nat.even_or_odd' n <;>
    simp only [a, lucas, b, add_assoc, Nat.reduceAdd, show ∀ c, (2*i+c)%2 = c%2 by omega,
      show ∀ c, ¬ 2*i+(c+2) = 0 by omega, show ∀ c, ¬ 2*i+(c+2) = 1 by omega,
      Nat.reduceMod, Nat.fib_add_two, ↓reduceIte, Nat.reduceEqDiff] <;>
    push_cast <;> ring
  constructor
  · rw [mul_comm, show ((1-X)^2*(1+X)^2*(1-X-X^2) : ℤ⟦X⟧) = 1 - X - 3*X^2 + 2*X^3 + 3*X^4 - X^5 - X^6
      by ring]
    ext (_ | _ | _ | _ | _ | _ | _ | _ | n) <;>
    simp [pow_succ, mul_sub, mul_add, ← mul_assoc, coeff_succ_mul_X, coeff_X, coeff_mul_C,
      ← map_ofNat (C : ℤ →+* _), -eq_intCast] <;>
    first | linarith [h n] | norm_num [a, lucas, b, Nat.fib_add_two]
  · intro n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    exact h k
