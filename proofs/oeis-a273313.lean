import OMAStatements.S_oeis_a273313

/-!
# A273313: Rules 643, 651, 707 and 715 from one ON cell

* `o`: outside the diamond `|x| + |y| ≤ t` the four automata show the background (ON from stage 1).
* `b`: so for the stages `t ≤ 2` only the 25 cells with `|x|, |y| ≤ 2` have to be evaluated; the
  rules agree there, and at stage 2 exactly the eight cells around the origin are OFF (`Q`).
* `k`: `Q` is a fixed point of the four rules, so it persists.
* `c`: the square of radius `s ≥ 2` therefore holds `(2 s + 1)^2 - 8` ON cells, which gives the
  closed form, hence the recurrence, hence all coefficients of the generating function from the
  fifth on; the first five are evaluated.
-/

namespace OMA.S_oeis_a273313

def Q (x y : ℤ) : Bool := decide (2 ≤ x.natAbs ∨ 2 ≤ y.natAbs ∨ x = 0 ∧ y = 0)

end OMA.S_oeis_a273313

set_option maxHeartbeats 0 in
open OMA.S_oeis_a273313 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a273313.main := by
  have o (r : ℕ) (hr : r = 643 ∨ r = 651 ∨ r = 707 ∨ r = 715) (t : ℕ) : ∀ x y : ℤ,
      ¬(x + y ≤ t ∧ x - y ≤ t ∧ y - x ≤ t ∧ -x - y ≤ t) → state r t x y = decide (1 ≤ t) := by
    induction t with
    | zero => intro x y h; simp [state] at h ⊢; omega
    | succ t ih =>
      intro x y h
      rw [state, ih x y (by omega), ih (x - 1) y (by omega), ih (x + 1) y (by omega),
        ih x (y - 1) (by omega), ih x (y + 1) (by omega)]
      rcases hr with rfl | rfl | rfl | rfl <;> cases t <;> simp <;> decide
  have b (r : ℕ) (hr : r = 643 ∨ r = 651 ∨ r = 707 ∨ r = 715) (t : ℕ) (ht : t ≤ 2) (x y : ℤ) :
      state r t x y = state 643 t x y ∧ (t = 2 → state 643 t x y = Q x y) := by
    by_cases hd : x + y ≤ 2 ∧ x - y ≤ 2 ∧ y - x ≤ 2 ∧ -x - y ≤ 2
    · obtain ⟨h1, h2, h3, h4⟩ : -2 ≤ x ∧ x ≤ 2 ∧ -2 ≤ y ∧ y ≤ 2 := by omega
      rcases hr with rfl | rfl | rfl | rfl <;> interval_cases t <;> interval_cases x <;>
        interval_cases y <;> decide
    · rw [o r hr t x y (by omega), o 643 (.inl rfl) t x y (by omega)]
      exact ⟨rfl, fun h => by subst h; simp [Q]; omega⟩
  have f (x y : ℤ) (h : 2 ≤ x.natAbs ∨ 2 ≤ y.natAbs) : Q x y = true := by simp [Q]; omega
  have k (r : ℕ) (hr : r = 643 ∨ r = 651 ∨ r = 707 ∨ r = 715) (t : ℕ) (ht : 2 ≤ t) :
      ∀ x y : ℤ, state r t x y = Q x y := by
    induction t, ht using Nat.le_induction with
    | base => intro x y; rw [(b r hr 2 le_rfl x y).1]; exact (b r hr 2 le_rfl x y).2 rfl
    | succ t _ ih =>
      intro x y
      rw [state]
      simp only [ih]
      by_cases hx : -2 ≤ x ∧ x ≤ 2 ∧ -2 ≤ y ∧ y ≤ 2
      · obtain ⟨h1, h2, h3, h4⟩ := hx
        rcases hr with rfl | rfl | rfl | rfl <;> interval_cases x <;> interval_cases y <;> decide
      · rw [f x y (by omega), f (x - 1) y (by omega), f (x + 1) y (by omega),
          f x (y - 1) (by omega), f x (y + 1) (by omega)]
        rcases hr with rfl | rfl | rfl | rfl <;> decide
  have e (r : ℕ) (hr : r = 643 ∨ r = 651 ∨ r = 707 ∨ r = 715) (t : ℕ) :
      state r t = state 643 t := by
    funext x y
    rcases Nat.le_total t 2 with h | h
    · exact (b r hr t h x y).1
    · rw [k r hr t h, k 643 (.inl rfl) t h]
  have c (s : ℕ) (hs : 2 ≤ s) : count 643 s + 8 = (2 * s + 1) * (2 * s + 1) := by
    have h := Finset.card_filter_add_card_filter_not
      (s := Finset.Icc (-(s : ℤ)) s ×ˢ Finset.Icc (-(s : ℤ)) s)
      (fun p => state 643 s p.1 p.2 = true)
    rw [show (Finset.Icc (-(s : ℤ)) s ×ˢ Finset.Icc (-(s : ℤ)) s).filter
        (fun p => ¬state 643 s p.1 p.2 = true) =
        {(-1, -1), (-1, 0), (-1, 1), (0, -1), (0, 1), (1, -1), (1, 0), (1, 1)} by
      ext ⟨x, y⟩; simp [k 643 (.inl rfl) s hs, Q]; omega,
      Finset.card_product, Int.card_Icc,
      show ((s : ℤ) + 1 - -(s : ℤ)).toNat = 2 * s + 1 by omega] at h
    exact h
  have cf (n : ℕ) (hn : 1 < n) : (a n : ℤ) = 4 * 4 ^ n - 4 * 2 ^ n - 7 := by
    have h4 : 2 ^ 2 ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
    obtain ⟨m, hm⟩ : ∃ m, 2 ^ n = m + 4 := ⟨2 ^ n - 4, by omega⟩
    have h : ((count 643 (m + 3) : ℕ) : ℤ) + 8 = (2 * (m + 3) + 1) * (2 * (m + 3) + 1) := by
      exact_mod_cast c (m + 3) (by omega)
    rw [show a n = count 643 (m + 3) by rw [a, hm]; rfl,
      show (4 : ℤ) ^ n = 2 ^ n * 2 ^ n by rw [← mul_pow]; norm_num,
      show (2 : ℤ) ^ n = m + 4 by exact_mod_cast hm]
    linear_combination h
  have rc (n : ℕ) (hn : 4 < n) : (a n : ℤ) = 7 * a (n - 1) - 14 * a (n - 2) + 8 * a (n - 3) := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
    rw [show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega,
      show m + 5 - 3 = m + 2 by omega, cf _ (by omega), cf _ (by omega), cf _ (by omega),
      cf _ (by omega)]
    ring
  refine ⟨fun n => ⟨by simp only [a, count, e 651 (by norm_num)],
    by simp only [a, count, e 707 (by norm_num)], by simp only [a, count, e 715 (by norm_num)]⟩,
    cf, rc, ?_⟩
  have e' (B : ℤ⟦X⟧) : B * ((1 - X) * (1 - 2 * X) * (1 - 4 * X)) =
      B - C 7 * (B * X ^ 1) + C 14 * (B * X ^ 2) - C 8 * (B * X ^ 3) := by
    simp only [map_ofNat]; ring
  rw [e', show (1 - 2 * X + 20 * X ^ 2 - 8 * X ^ 3 - 32 * X ^ 4 : ℤ⟦X⟧) =
    1 - C 2 * X ^ 1 + C 20 * X ^ 2 - C 8 * X ^ 3 - C 32 * X ^ 4 by simp only [map_ofNat]; ring]
  ext n
  simp only [map_add, map_sub, coeff_C_mul, coeff_mul_X_pow', coeff_C, coeff_one, coeff_mk]
  have a0 : (a 0 : ℤ) = 1 := by exact_mod_cast (by decide +kernel : a 0 = 1)
  have a1 : (a 1 : ℤ) = 5 := by exact_mod_cast (by decide +kernel : a 1 = 5)
  have a2 := cf 2 (by norm_num)
  have a3 := cf 3 (by norm_num)
  have a4 := cf 4 (by norm_num)
  generalize a = g at *
  rcases Nat.lt_or_ge n 5 with h | h
  · interval_cases n <;> norm_num <;> linarith
  · split_ifs <;> first | omega | linarith [rc n (by omega)]
