import OMAStatements.S_oeis_a253895
import Mathlib

set_option maxHeartbeats 1000000 in
open OMA.S_oeis_a253895 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a253895.main := by
  have sb (m : ℕ) : b (m+2) = b (m+1) + d (m+2) := rfl
  have sa (m : ℕ) : a (m+1) = a m + b (m+1) := rfl
  have E (m : ℕ) : (m % 4 = 0 → d (m+11) = 4) ∧ (m % 4 = 1 → d (m+11) = 3) ∧
      (m % 4 = 2 → d (m+11) = 4) ∧ (m % 4 = 3 → d (m+11) = 5) := by
    unfold d
    split_ifs <;> omega
  have K (j : ℕ) : b (4*j+11) = 38+16*j ∧ b (4*j+12) = 41+16*j ∧ b (4*j+13) = 45+16*j ∧
      b (4*j+14) = 50+16*j ∧ a (4*j+11) = 32*j^2+158*j+192 ∧ a (4*j+12) = 32*j^2+174*j+233 ∧
      a (4*j+13) = 32*j^2+190*j+278 ∧ a (4*j+14) = 32*j^2+206*j+328 := by
    induction j with
    | zero => decide
    | succ j ih =>
      have e1 := (E (4*j+4)).1 (by omega)
      have e2 := (E (4*j+5)).2.1 (by omega)
      have e3 := (E (4*j+6)).2.2.1 (by omega)
      have e4 := (E (4*j+7)).2.2.2 (by omega)
      have s1 := sb (4*j+13)
      have s2 := sb (4*j+14)
      have s3 := sb (4*j+15)
      have s4 := sb (4*j+16)
      have t1 := sa (4*j+14)
      have t2 := sa (4*j+15)
      have t3 := sa (4*j+16)
      have t4 := sa (4*j+17)
      obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := ih
      show b (4*j+15) = 38+16*(j+1) ∧ b (4*j+16) = 41+16*(j+1) ∧ b (4*j+17) = 45+16*(j+1) ∧
        b (4*j+18) = 50+16*(j+1) ∧ a (4*j+15) = 32*(j+1)^2+158*(j+1)+192 ∧
        a (4*j+16) = 32*(j+1)^2+174*(j+1)+233 ∧ a (4*j+17) = 32*(j+1)^2+190*(j+1)+278 ∧
        a (4*j+18) = 32*(j+1)^2+206*(j+1)+328
      simp only [add_assoc, Nat.reduceAdd] at s1 s2 s3 s4 t1 t2 t3 t4 e1 e2 e3 e4
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  have h (n : ℕ) : (a (n+14) : ℤ) = 3 * a (n+13) - 4 * a (n+12) + 4 * a (n+11) - 3 * a (n+10) +
      a (n+9) := by
    have e0 := E n
    have e1 := E (n+1)
    have e2 := E (n+2)
    have e3 := E (n+3)
    have t0 := sa (n+13)
    have t1 := sa (n+12)
    have t2 := sa (n+11)
    have t3 := sa (n+10)
    have t4 := sa (n+9)
    have s0 := sb (n+12)
    have s1 := sb (n+11)
    have s2 := sb (n+10)
    have s3 := sb (n+9)
    simp only [add_assoc, Nat.reduceAdd] at e0 e1 e2 e3 t0 t1 t2 t3 t4 s0 s1 s2 s3
    omega
  have hI (j : ℕ) : (Complex.I)^(4*j) = 1 := by rw [pow_mul, Complex.I_pow_four, one_pow]
  have hN (j : ℕ) : (-Complex.I)^(4*j) = 1 := by
    rw [pow_mul, neg_pow, Complex.I_pow_four]
    norm_num
  refine ⟨fun n hn => ?_, ?_⟩
  · obtain ⟨j, rfl | rfl | rfl | rfl | rfl | rfl⟩ : ∃ j, n = 9 ∨ n = 10 ∨ n = 4*j+11 ∨
        n = 4*j+12 ∨ n = 4*j+13 ∨ n = 4*j+14 := ⟨(n-11)/4, by omega⟩
    · norm_num [show a 9 = 120 by decide, pow_succ, Complex.ext_iff]
    · norm_num [show a 10 = 154 by decide, pow_succ, Complex.ext_iff]
    · rw [(K j).2.2.2.2.1, pow_add, pow_add, hI, hN]
      simp [pow_succ, Complex.ext_iff]
      ring
    · rw [(K j).2.2.2.2.2.1, pow_add, pow_add, hI, hN]
      simp [pow_succ, Complex.ext_iff]
      ring
    · rw [(K j).2.2.2.2.2.2.1, pow_add, pow_add, hI, hN]
      simp [pow_succ, Complex.ext_iff]
      ring
    · rw [(K j).2.2.2.2.2.2.2, pow_add, pow_add, hI, hN]
      simp [pow_succ, Complex.ext_iff]
      ring
  · rw [show ((X - 1) ^ 3 * (X ^ 2 + 1) : ℤ⟦X⟧) = X^5 - 3*X^4 + 4*X^3 - 4*X^2 + 3*X - 1 by ring]
    ext (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | n) <;>
    simp [pow_succ, mul_sub, mul_add, ← mul_assoc, coeff_succ_mul_X, coeff_X, coeff_mul_C,
      ← map_ofNat (C : ℤ →+* _), -eq_intCast] <;>
    first | linarith [h n] | simp [a, b, d]
