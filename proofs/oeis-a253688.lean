import OMAStatements.S_oeis_a253688
import Mathlib

open OMA.S_oeis_a253688 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a253688.main := by
  have sb (m : ℕ) : b (m+2) = b (m+1) + d (m+2) := rfl
  have sa (m : ℕ) : a (m+1) = a m + b (m+1) := rfl
  have D (m : ℕ) : d (m+8) = 5 + 2*(m % 2) := by
    unfold d
    split_ifs <;> omega
  have K (j : ℕ) : b (2*j+7) = 30+12*j ∧ b (2*j+8) = 35+12*j ∧ a (2*j+7) = 12*j^2+65*j+94 ∧
      a (2*j+8) = 12*j^2+77*j+129 := by
    induction j with
    | zero => decide
    | succ j ih =>
      have e1 : d (2*j+9) = 7 := by unfold d; split_ifs <;> omega
      have e2 : d (2*j+10) = 5 := by unfold d; split_ifs <;> omega
      have s1 := sb (2*j+7)
      have s2 := sb (2*j+8)
      have t1 := sa (2*j+8)
      have t2 := sa (2*j+9)
      obtain ⟨h1, h2, h3, h4⟩ := ih
      show b (2*j+9) = 30+12*(j+1) ∧ b (2*j+10) = 35+12*(j+1) ∧
        a (2*j+9) = 12*(j+1)^2+65*(j+1)+94 ∧ a (2*j+10) = 12*(j+1)^2+77*(j+1)+129
      refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
  have h (k : ℕ) : (a (k+10) : ℤ) = 2 * a (k+9) - 2 * a (k+7) + a (k+6) := by
    have e1 : d (k+10) = 5 + 2*((k+2) % 2) := D (k+2)
    have e2 := D k
    have := sa (k+9)
    have := sa (k+8)
    have := sa (k+7)
    have := sa (k+6)
    have := sb (k+8)
    have := sb (k+6)
    simp only [add_assoc, Nat.reduceAdd] at *
    omega
  refine ⟨fun n hn => ?_, fun n hn => ?_, ?_⟩
  · obtain rfl | ⟨j, rfl | rfl⟩ : n = 6 ∨ ∃ j, n = 2*j+7 ∨ n = 2*j+8 := by
      rcases Nat.even_or_odd' n with ⟨j, rfl | rfl⟩
      · rcases (show j = 3 ∨ 4 ≤ j by omega) with rfl | hj
        · exact Or.inl rfl
        · exact Or.inr ⟨j-4, Or.inr (by omega)⟩
      · exact Or.inr ⟨j-3, Or.inl (by omega)⟩
    · norm_num [show a 6 = 64 by decide]
    · rw [(K j).2.2.1, pow_add, pow_mul]
      push_cast
      ring
    · rw [(K j).2.2.2, pow_add, pow_mul]
      push_cast
      ring
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    exact h k
  · rw [show ((X - 1) ^ 3 * (X + 1) : ℤ⟦X⟧) = X^4 - 2*X^3 + 2*X - 1 by ring]
    ext (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | n) <;>
    simp [pow_succ, mul_sub, mul_add, ← mul_assoc, coeff_succ_mul_X, coeff_X, coeff_mul_C,
      ← map_ofNat (C : ℤ →+* _), -eq_intCast] <;>
    first | linarith [h n] | simp [a, b, d]
