import OMAStatements.S_oeis_a267271

namespace OMA.A267271Proof
open OMA.S_oeis_a267271 PowerSeries

def P (t : ℕ) (x : ℤ) : Bool :=
  if t = 0 then (if x = 0 then true else false) else if t % 2 = 1 then (if 2 * x = 1 - t then false else true) else (if 2 * x = -t ∨ 2 * x = 2 - t then true else false)

theorem S (t : ℕ) : ∀ x, state t x = P t x := by
  induction t with
  | zero => intro x; simp [state, P]
  | succ t ih =>
    intro x
    simp only [state, eca, ih, P]
    push_cast
    split_ifs <;> first | rfl | (exfalso; omega)

theorem T (N : ℕ) : ∑ k ∈ Finset.range (N + 1), (2 : ℚ) ^ (N - k) = 2 ^ (N + 1) - 1 := by
  have := Finset.sum_range_reflect (fun k => (2 : ℚ) ^ k) (N + 1)
  simp only [Nat.add_sub_cancel] at this
  rw [this, geom_sum_eq (by norm_num)]
  norm_num

theorem V (n : ℕ) : (a n : ℚ) = ∑ k ∈ Finset.range (2 * n + 1), if P n ((k : ℤ) - n) then (2 : ℚ) ^ (2 * n - k) else 0 := by
  simp only [a, S]
  push_cast
  rfl

theorem E (n : ℕ) (h : n % 2 = 0) (hn : 0 < n) : (a n : ℚ) = 2 ^ (n + n / 2) + 2 ^ (n + n / 2 - 1) := by
  rw [V, Finset.sum_eq_add (n - n / 2) (n - n / 2 + 1) (by omega)]
  · simp only [P, h]
    split_ifs <;> first | (exfalso; omega) | contradiction | rw [show 2 * n - (n - n / 2) = n + n / 2 by omega, show 2 * n - (n - n / 2 + 1) = n + n / 2 - 1 by omega]
  · intro k _ hk
    simp only [P, h]
    split_ifs <;> first | (exfalso; omega) | rfl
  · intro hk; simp at hk; omega
  · intro hk; simp at hk; omega
theorem O (n : ℕ) (h : n % 2 = 1) : (a n : ℚ) = 2 ^ (2 * n + 1) - 1 - 2 ^ (n + (n - 1) / 2) := by
  rw [V, Finset.sum_congr rfl (g := fun k => (2 : ℚ) ^ (2 * n - k) - if k = n - (n - 1) / 2 then 2 ^ (2 * n - k) else 0),
    Finset.sum_sub_distrib, Finset.sum_ite_eq', if_pos (by simp; omega), T, show 2 * n - (n - (n - 1) / 2) = n + (n - 1) / 2 by omega]
  intro k _
  simp only [P, h, ↓reduceIte]
  split_ifs <;> first | (exfalso; omega) | contradiction | simp

theorem R (n : ℕ) (hn : 6 < n) : (a n : ℤ) = 25 * a (n - 2) - 152 * a (n - 4) + 128 * a (n - 6) := by
  obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 7 ≤ n)
  have h : (a (p + 7) : ℚ) = 25 * a (p + 5) - 152 * a (p + 3) + 128 * a (p + 1) := by
    rcases Nat.even_or_odd p with ⟨q, hq⟩ | ⟨q, hq⟩ <;> subst hq
    · rw [O _ (by omega), O _ (by omega), O _ (by omega), O _ (by omega), show (q + q + 7) + ((q + q + 7) - 1) / 2 = 3 * q + 10 by omega, show (q + q + 5) + ((q + q + 5) - 1) / 2 = 3 * q + 7 by omega, show (q + q + 3) + ((q + q + 3) - 1) / 2 = 3 * q + 4 by omega, show (q + q + 1) + ((q + q + 1) - 1) / 2 = 3 * q + 1 by omega]
      ring
    · rw [E _ (by omega) (by omega), E _ (by omega) (by omega), E _ (by omega) (by omega), E _ (by omega) (by omega), show (2 * q + 1 + 7) + (2 * q + 1 + 7) / 2 - 1 = 3 * q + 11 by omega, show (2 * q + 1 + 5) + (2 * q + 1 + 5) / 2 - 1 = 3 * q + 8 by omega, show (2 * q + 1 + 3) + (2 * q + 1 + 3) / 2 - 1 = 3 * q + 5 by omega, show (2 * q + 1 + 1) + (2 * q + 1 + 1) / 2 - 1 = 3 * q + 2 by omega, show (2 * q + 1 + 7) + (2 * q + 1 + 7) / 2 = 3 * q + 12 by omega, show (2 * q + 1 + 5) + (2 * q + 1 + 5) / 2 = 3 * q + 9 by omega, show (2 * q + 1 + 3) + (2 * q + 1 + 3) / 2 = 3 * q + 6 by omega, show (2 * q + 1 + 1) + (2 * q + 1 + 1) / 2 = 3 * q + 3 by omega]
      ring
  rw [show p + 7 - 2 = p + 5 by omega, show p + 7 - 4 = p + 3 by omega, show p + 7 - 6 = p + 1 by omega]
  exact_mod_cast h
theorem G : (mk (fun n => (a n : ℤ))) * ((1 - X) * (1 + X) * (1 - 4 * X) * (1 + 4 * X) * (1 - 8 * X ^ 2)) = 1 + 5 * X - 13 * X ^ 2 - 14 * X ^ 3 - 52 * X ^ 4 - 96 * X ^ 5 + 64 * X ^ 6 := by
  rw [show (mk (fun n => (a n : ℤ))) * ((1 - X) * (1 + X) * (1 - 4 * X) * (1 + 4 * X) * (1 - 8 * X ^ 2)) = C (1 : ℤ) * (mk (fun n => (a n : ℤ))) + C (-25 : ℤ) * ((mk (fun n => (a n : ℤ))) * X ^ 2) + C (152 : ℤ) * ((mk (fun n => (a n : ℤ))) * X ^ 4) + C (-128 : ℤ) * ((mk (fun n => (a n : ℤ))) * X ^ 6) by simp only [map_neg, map_ofNat, map_one]; ring,
    show (1 + 5 * X - 13 * X ^ 2 - 14 * X ^ 3 - 52 * X ^ 4 - 96 * X ^ 5 + 64 * X ^ 6 : ℤ⟦X⟧) = C (1 : ℤ) + C (5 : ℤ) * X ^ 1 + C (-13 : ℤ) * X ^ 2 + C (-14 : ℤ) * X ^ 3 + C (-52 : ℤ) * X ^ 4 + C (-96 : ℤ) * X ^ 5 + C (64 : ℤ) * X ^ 6 by simp only [map_neg, map_ofNat, map_one]; ring]
  ext n
  simp only [map_add, coeff_C_mul, coeff_mul_X_pow', coeff_mk, coeff_C]
  rcases Nat.lt_or_ge n 7 with hn | hn
  · interval_cases n <;> decide
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 7 ≤ n)
    simp (disch := omega) only [show m + 7 - 2 = m + 5 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 6 = m + 1 by omega, ↓reduceIte, if_pos, if_neg]
    have h := (R (m + 7) (by omega))
    simp only [show m + 7 - 2 = m + 5 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 6 = m + 1 by omega] at h
    linear_combination h

end OMA.A267271Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a267271.main := ⟨OMA.A267271Proof.R, OMA.A267271Proof.G⟩
