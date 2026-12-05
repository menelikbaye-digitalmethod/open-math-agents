import OMAStatements.S_oeis_a230370

namespace OMA.P_oeis_a230370

open PowerSeries OMA.S_oeis_a230370

lemma d2_shift (k : ℕ) : d2 (k + 2) = d2 k + (if k % 2 = 0 then -1 else 1) := by
  unfold d2
  split_ifs <;> omega

lemma comb (m : ℕ) :
    a (m + 12) - a (m + 11) - 2 * a (m + 10) + 2 * a (m + 9) + a (m + 8) - a (m + 7) = 0 := by
  have h1 : ∀ j, 7 ≤ j → a j = prog (j + 1) := fun j hj => by
    unfold a; rw [if_neg (by omega)]
  rw [h1 _ (by omega), h1 _ (by omega), h1 _ (by omega), h1 _ (by omega), h1 _ (by omega),
    h1 _ (by omega)]
  have p : ∀ k, prog (k + 3) = prog (k + 2) + d1 (k + 3) := fun k => rfl
  have q : ∀ k, d1 (k + 4) = d1 (k + 3) + d2 (k + 4) := fun k => rfl
  have e1 := p (m + 10); have e2 := p (m + 9); have e3 := p (m + 8); have e4 := p (m + 7)
  have e5 := p (m + 6)
  have f1 := q (m + 9); have f2 := q (m + 8); have f3 := q (m + 7); have f4 := q (m + 6)
  have g1 := d2_shift (m + 11); have g2 := d2_shift (m + 10)
  have g3 : (m + 11) % 2 = 0 ↔ ¬ (m + 10) % 2 = 0 := by omega
  simp only [show m + 10 + 3 = m + 13 by rfl, show m + 10 + 2 = m + 12 by rfl,
    show m + 9 + 3 = m + 12 by rfl, show m + 9 + 2 = m + 11 by rfl,
    show m + 8 + 3 = m + 11 by rfl, show m + 8 + 2 = m + 10 by rfl,
    show m + 7 + 3 = m + 10 by rfl, show m + 7 + 2 = m + 9 by rfl,
    show m + 6 + 3 = m + 9 by rfl, show m + 6 + 2 = m + 8 by rfl,
    show m + 9 + 4 = m + 13 by rfl, show m + 8 + 4 = m + 12 by rfl,
    show m + 7 + 4 = m + 11 by rfl, show m + 6 + 4 = m + 10 by rfl,
    show m + 11 + 2 = m + 13 by rfl, show m + 10 + 2 = m + 12 by rfl] at *
  split_ifs at g1 g2 <;> omega

end OMA.P_oeis_a230370

lemma cm (f : PowerSeries ℤ) (c : ℤ) (k n : ℕ) :
    PowerSeries.coeff n (f * (PowerSeries.C c * PowerSeries.X ^ k)) =
      c * (if k ≤ n then PowerSeries.coeff (n - k) f else 0) := by
  rw [mul_left_comm, PowerSeries.coeff_C_mul, PowerSeries.coeff_mul_X_pow']

open PowerSeries OMA.S_oeis_a230370 in
theorem OMA.solution : type_of% @OMA.S_oeis_a230370.main := by
  have hden : ((1 - X) * (1 - X ^ 2) ^ 2 : PowerSeries ℤ) =
      C 1 * X ^ 0 - C 1 * X ^ 1 - C 2 * X ^ 2 + C 2 * X ^ 3 + C 1 * X ^ 4 - C 1 * X ^ 5 := by
    simp only [map_one, map_ofNat]; ring
  have hrhs : (X ^ 3 * (11 * X ^ 8 - 5 * X ^ 7 - 21 * X ^ 6 + 6 * X ^ 5 + 9 * X ^ 4 + X ^ 2 +
      3 * X + 3) : PowerSeries ℤ) =
      C 3 * X ^ 3 + C 3 * X ^ 4 + C 1 * X ^ 5 + C 9 * X ^ 7 + C 6 * X ^ 8 - C 21 * X ^ 9 -
        C 5 * X ^ 10 + C 11 * X ^ 11 := by
    simp only [map_one, map_ofNat]; ring
  rw [hden, hrhs]
  ext n
  simp only [mul_sub, mul_add, map_sub, map_add, cm, coeff_mk, coeff_C_mul_X_pow]
  rcases lt_or_ge n 12 with hn | hn
  · interval_cases n <;> simp [a, prog, d1, d2]
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 12 := ⟨n - 12, by omega⟩
    have := OMA.P_oeis_a230370.comb m
    simp only [show ¬ (m + 12 = 3) by omega, show ¬ (m + 12 = 4) by omega,
      show ¬ (m + 12 = 5) by omega, show ¬ (m + 12 = 7) by omega, show ¬ (m + 12 = 8) by omega,
      show ¬ (m + 12 = 9) by omega, show ¬ (m + 12 = 10) by omega,
      show ¬ (m + 12 = 11) by omega, if_false, show 0 ≤ m + 12 by omega,
      show 1 ≤ m + 12 by omega,
      show 2 ≤ m + 12 by omega, show 3 ≤ m + 12 by omega, show 4 ≤ m + 12 by omega,
      show 5 ≤ m + 12 by omega, if_true, show m + 12 - 0 = m + 12 by omega,
      show m + 12 - 1 = m + 11 by omega,
      show m + 12 - 2 = m + 10 by omega, show m + 12 - 3 = m + 9 by omega,
      show m + 12 - 4 = m + 8 by omega, show m + 12 - 5 = m + 7 by omega]
    linarith
