import OMAStatements.S_oeis_a195572

-- Credit: ＠zanperko (Žan Perko), shorter proof

namespace OMA.S_oeis_a195572

theorem r (n : ℕ) : P (n + 6) = 10 * P (n + 3) + P n ∧ Q (n + 6) = 10 * Q (n + 3) + Q n := by
  grind [P, Q, c]

theorem T : ∀ k : ℕ, ((P (k + 1) * Q k : ℤ) - P k * Q (k + 1)) ^ 2 = 1
  | 0 => rfl
  | k + 1 => by rw [P, Q]; push_cast; linear_combination T k

theorem A (k : ℕ) : (0 < P (k + 1) ∧ 0 < Q (k + 1)) ∧
    (P k + Q k) % 2 = (if k % 3 = 1 then 0 else 1) ∧
    (P (k + 1) + Q (k + 1)) % 2 = if k % 3 = 0 then 0 else 1 := by
  induction k <;> grind [P, Q, c]

theorem N {p q u v : ℕ} (hp : 0 < p ∧ 0 < q) (h : ((p * v : ℤ) - u * q) ^ 2 = 1) :
    (((p : ℚ) ^ 2 - (q : ℚ) ^ 2) / (2 * p * q)).num * Nat.gcd 2 ((p + q) ^ 2) = (p : ℤ) ^ 2 - q ^ 2 := by
  have f : Int.gcd 2 (p ^ 2 - q ^ 2) = Nat.gcd 2 ((p + q) ^ 2) := by
    rw [show (p : ℤ) ^ 2 - q ^ 2 = ((p + q) ^ 2 : ℕ) - 2 * (q * (p + q)) by push_cast; ring,
      Int.gcd_sub_mul_left_right]
    rfl
  have := Rat.num_divInt (p ^ 2 - q ^ 2) (2 * (p * q))
  push_cast [Rat.divInt_eq_div] at this
  rw [mul_assoc, this, Int.gcd_mul_left_left_of_gcd_eq_one (Int.isCoprime_iff_gcd_eq_one.1
    ⟨p*q*(v^4+u^4+6*v^2*u^2)-4*v*u*(v^2*p^2+u^2*q^2), v^4*p^2-u^4*q^2,
      by linear_combination ((p*v-u*q)^2+1)*h⟩),
    ← f]
  simp [Int.sign_eq_one_of_pos, hp, Int.ediv_mul_cancel, Int.gcd_dvd_right]

end OMA.S_oeis_a195572

open OMA.S_oeis_a195572 in
theorem OMA.solution : type_of% @OMA.S_oeis_a195572.main := by
  intro n hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have a j := N (A j).1 (T j)
  simp [Nat.gcd_rec 2, Nat.pow_mod, A] at a
  have := (⟨a k, a (k + 3), a (k + 6), a (k + 9)⟩ : _ ∧ _ ∧ _ ∧ _)
  simp [b, r] at *
  split_ifs at * <;> grind
