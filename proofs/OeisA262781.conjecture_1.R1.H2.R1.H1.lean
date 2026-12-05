import OMAReductions.R_OeisA262781_conjecture_1_R1_H2_R1

/-! `φ (m ^ 2) = m * φ m`, and every `n` in the range is `x ^ 2 + p * (p - 1) + z * φ z` with `p` a small prime:
one kernel computation ORs the bits of all such values. -/

open Nat

theorem key (n x y z : ℕ) (h : 0 < y) (k : y ≤ z) (p : y.Prime ∨ z.Prime)
    (e : x ^ 2 + y * φ y + z * φ z = n) : 0 < OeisA262781.a n := by
  have s m (hm : 0 < m) : φ (m ^ 2) = m * φ m := by
    have := totient_gcd_mul_totient_mul m m
    rw [Nat.gcd_self, mul_assoc] at this
    rw [sq, mul_comm m (φ m)]
    exact Nat.eq_of_mul_eq_mul_left (totient_pos.2 hm) this
  have := Nat.le_mul_of_pos_right y (totient_pos.2 h)
  have := Nat.le_mul_of_pos_right z (totient_pos.2 (h.trans_le k))
  have : x ≤ x ^ 2 := Nat.le_self_pow two_ne_zero x
  refine Finset.sum_pos' (fun _ _ => zero_le _) ⟨x, by simp; omega, ?_⟩
  refine Finset.sum_pos' (fun _ _ => zero_le _) ⟨y, by simp; omega, ?_⟩
  refine Finset.sum_pos' (fun _ _ => zero_le _) ⟨z, by simp; omega, ?_⟩
  simp [s y h, s z (h.trans_le k), p, e]

def s (l : List ℕ) (f : ℕ → ℕ) := l.foldr (fun a m => f a ||| m) 0

theorem t {l f n} (h : (s l f).testBit n = true) : ∃ a ∈ l, (f a).testBit n = true := by
  induction l with
  | nil => simp [s] at h
  | cons a l i =>
    simp only [s, List.foldr_cons, testBit_or, Bool.or_eq_true] at h
    rcases h with h | h
    · exact ⟨a, by simp, h⟩
    · obtain ⟨b, m, k⟩ := i h
      exact ⟨b, by simp [m], k⟩

def M := s (.range 32) fun x => s [2, 3, 5, 7, 11, 13, 17] fun p => s (.range 60) fun z =>
  2 ^ (x ^ 2 + p * (p - 1) + (z + 1) * φ (z + 1))

theorem full : M / 2 ^ 151 % 2 ^ 850 = 2 ^ 850 - 1 := by decide +kernel

theorem OMA.solution : OMA.R_OeisA262781_conjecture_1_R1_H2_R1.H1 := by
  intro n a b
  have h := congrArg (·.testBit (n - 151)) full
  simp only [testBit_mod_two_pow, testBit_div_two_pow, testBit_two_pow_sub_one, show n - 151 < 850 by omega,
    decide_true, Bool.true_and, show 151 + (n - 151) = n by omega, show n - 151 + 151 = n by omega] at h
  obtain ⟨x, -, h⟩ := t h
  obtain ⟨p, q, h⟩ := t h
  obtain ⟨z, -, h⟩ := t h
  have e : x ^ 2 + p * (p - 1) + (z + 1) * φ (z + 1) = n := by simpa [testBit_two_pow] using h
  have P : p.Prime := by simp at q; rcases q with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  rw [← totient_prime P] at e
  rcases le_total p (z + 1) with h | h
  · exact key n x p _ P.pos h (.inl P) e
  · exact key n x _ p (by omega) h (.inr P) (by omega)
