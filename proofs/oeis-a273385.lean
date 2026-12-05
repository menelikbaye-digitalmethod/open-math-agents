import OMAStatements.S_oeis_a273385

/-!
# A273385: Rule 659, eleven further rules and Rule 5 from one ON cell

* `o`: outside the diamond `|x| + |y| ≤ t` the twelve automata of `R` show the background (ON from
  stage 1 on).
* `b`: so for the stages `t ≤ 3` only the 49 cells with `|x|, |y| ≤ 3` have to be evaluated; the
  rules agree with Rule 659 there except at stage 2, and at stage 3 every cell is ON.
* `k`: the all-ON plane is a fixed point of the twelve rules.
* `o5`, `u5`: Rule 5 blinks: from stage 2 on the whole plane is ON at odd stages, OFF at even ones.
* The square of radius `s ≥ 3` therefore holds `(2 s + 1)^2` ON cells, which gives the closed
  form, the recurrence and all coefficients of the generating function from the fifth on; the
  first five are evaluated. The stages `2^n - 1` are never 2 and are odd.
-/

namespace OMA.S_oeis_a273385

def R (r : ℕ) : Prop := r = 659 ∨ r = 667 ∨ r = 723 ∨ r = 731 ∨ r = 931 ∨ r = 939 ∨ r = 947 ∨
  r = 955 ∨ r = 995 ∨ r = 1003 ∨ r = 1011 ∨ r = 1019

end OMA.S_oeis_a273385

set_option maxHeartbeats 0 in
open OMA.S_oeis_a273385 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a273385.main := by
  have o (r : ℕ) (hr : R r) (t : ℕ) : ∀ x y : ℤ,
      ¬(x + y ≤ t ∧ x - y ≤ t ∧ y - x ≤ t ∧ -x - y ≤ t) → state r t x y = decide (1 ≤ t) := by
    induction t with
    | zero => intro x y h; simp [state] at h ⊢; omega
    | succ t ih =>
      intro x y h
      rw [state, ih x y (by omega), ih (x - 1) y (by omega), ih (x + 1) y (by omega),
        ih x (y - 1) (by omega), ih x (y + 1) (by omega)]
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        cases t <;> simp <;> decide
  have b (r : ℕ) (hr : R r) (t : ℕ) (ht : t ≤ 3) (x y : ℤ) :
      (t ≠ 2 → state r t x y = state 659 t x y) ∧ (t = 3 → state 659 t x y = true) := by
    by_cases hd : x + y ≤ 3 ∧ x - y ≤ 3 ∧ y - x ≤ 3 ∧ -x - y ≤ 3
    · obtain ⟨h1, h2, h3, h4⟩ : -3 ≤ x ∧ x ≤ 3 ∧ -3 ≤ y ∧ y ≤ 3 := by omega
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        interval_cases t <;> interval_cases x <;> interval_cases y <;> decide
    · rw [o r hr t x y (by omega), o 659 (.inl rfl) t x y (by omega)]
      exact ⟨fun _ => rfl, fun h => by simp [h]⟩
  have k (r : ℕ) (hr : R r) (t : ℕ) (ht : 3 ≤ t) : ∀ x y : ℤ, state r t x y = true := by
    induction t, ht using Nat.le_induction with
    | base =>
      intro x y
      rw [(b r hr 3 le_rfl x y).1 (by norm_num)]
      exact (b r hr 3 le_rfl x y).2 rfl
    | succ t _ ih =>
      intro x y
      rw [state]
      simp only [ih]
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        decide
  have e (r : ℕ) (hr : R r) (t : ℕ) (h2 : t ≠ 2) : state r t = state 659 t := by
    funext x y
    rcases Nat.lt_or_ge t 3 with h | h
    · exact (b r hr t (by omega) x y).1 h2
    · rw [k r hr t h, k 659 (.inl rfl) t h]
  have o5 (t : ℕ) : ∀ x y : ℤ,
      ¬(x + y ≤ t ∧ x - y ≤ t ∧ y - x ≤ t ∧ -x - y ≤ t) → state 5 t x y = decide (t % 2 = 1) := by
    induction t with
    | zero => intro x y h; simp [state] at h ⊢; omega
    | succ t ih =>
      intro x y h
      rw [state, ih x y (by omega), ih (x - 1) y (by omega), ih (x + 1) y (by omega),
        ih x (y - 1) (by omega), ih x (y + 1) (by omega)]
      simp only [decide_eq_decide.mpr (show (t + 1) % 2 = 1 ↔ ¬t % 2 = 1 by omega), decide_not]
      cases decide (t % 2 = 1) <;> decide
  have u5 (t : ℕ) (ht : 2 ≤ t) : ∀ x y : ℤ, state 5 t x y = decide (t % 2 = 1) := by
    induction t, ht using Nat.le_induction with
    | base =>
      intro x y
      by_cases hd : x + y ≤ 2 ∧ x - y ≤ 2 ∧ y - x ≤ 2 ∧ -x - y ≤ 2
      · obtain ⟨h1, h2, h3, h4⟩ : -2 ≤ x ∧ x ≤ 2 ∧ -2 ≤ y ∧ y ≤ 2 := by omega
        interval_cases x <;> interval_cases y <;> decide
      · exact o5 2 x y (by omega)
    | succ t _ ih =>
      intro x y
      rw [state]
      simp only [ih, decide_eq_decide.mpr (show (t + 1) % 2 = 1 ↔ ¬t % 2 = 1 by omega), decide_not]
      cases decide (t % 2 = 1) <;> decide
  have ne (n : ℕ) : 2 ^ n - 1 ≠ 2 := by
    rcases n with _ | _ | n
    · norm_num
    · norm_num
    · simp [pow_succ]; omega
  have c (s : ℕ) (hs : 3 ≤ s) : count 659 s = (2 * s + 1) * (2 * s + 1) := by
    rw [count, Finset.filter_true_of_mem (fun p _ => k 659 (.inl rfl) s hs p.1 p.2),
      Finset.card_product, Int.card_Icc, show ((s : ℤ) + 1 - -(s : ℤ)).toNat = 2 * s + 1 by omega]
  have cf (n : ℕ) (hn : 1 < n) : (a n : ℤ) = 4 * 4 ^ n - 4 * 2 ^ n + 1 := by
    have h4 : 2 ^ 2 ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
    obtain ⟨m, hm⟩ : ∃ m, 2 ^ n = m + 4 := ⟨2 ^ n - 4, by omega⟩
    have h : ((count 659 (m + 3) : ℕ) : ℤ) = (2 * (m + 3) + 1) * (2 * (m + 3) + 1) := by
      exact_mod_cast c (m + 3) (by omega)
    rw [show a n = count 659 (m + 3) by rw [a, hm]; rfl,
      show (4 : ℤ) ^ n = 2 ^ n * 2 ^ n by rw [← mul_pow]; norm_num,
      show (2 : ℤ) ^ n = m + 4 by exact_mod_cast hm]
    linear_combination h
  have rc (n : ℕ) (hn : 4 < n) : (a n : ℤ) = 7 * a (n - 1) - 14 * a (n - 2) + 8 * a (n - 3) := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
    rw [show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega,
      show m + 5 - 3 = m + 2 by omega, cf _ (by omega), cf _ (by omega), cf _ (by omega),
      cf _ (by omega)]
    ring
  refine ⟨fun r hr n => ?_, fun n hn => ⟨cf n hn, ?_⟩, rc, ?_, fun n hn => ?_⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    simp only [a, count, e r (.inr hr) _ (ne n)]
  · rw [cf n hn, show (4 : ℤ) ^ n = 2 ^ n * 2 ^ n by rw [← mul_pow]; norm_num]
    ring
  · have e' (B : ℤ⟦X⟧) : B * ((1 - X) * (1 - 2 * X) * (1 - 4 * X)) =
        B - C 7 * (B * X ^ 1) + C 14 * (B * X ^ 2) - C 8 * (B * X ^ 3) := by
      simp only [map_ofNat]; ring
    rw [e', show (1 - 2 * X + 28 * X ^ 2 - 56 * X ^ 3 + 32 * X ^ 4 : ℤ⟦X⟧) =
      1 - C 2 * X ^ 1 + C 28 * X ^ 2 - C 56 * X ^ 3 + C 32 * X ^ 4 by simp only [map_ofNat]; ring]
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
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hn
    have hj := Nat.one_le_two_pow (n := j)
    obtain ⟨m, hm⟩ : ∃ m, 2 ^ (2 + j) = 2 * m + 4 := ⟨2 * 2 ^ j - 2, by rw [pow_add]; omega⟩
    have h5 : state 5 (2 ^ (2 + j) - 1) = state 659 (2 ^ (2 + j) - 1) := by
      funext x y
      rw [u5 _ (by omega) x y, k 659 (.inl rfl) _ (by omega) x y]
      exact decide_eq_true (by omega)
    simp only [a, count, h5]
