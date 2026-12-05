import OMAStatements.S_oeis_a273446

/-!
# A273446: Rules 721 and 729 from one ON cell

* `o`: outside the diamond `|x| + |y| ≤ t` both automata show the background (ON from stage 1 on).
* `b`: so for the stages `t ≤ 4` only the 81 cells with `|x|, |y| ≤ 4` have to be evaluated; the two
  rules agree there, and at stage 4 the origin is the only OFF cell.
* `k`: that pattern is a fixed point of both rules (the origin has four ON neighbours, its
  neighbours three, every other cell four), so it persists.
* The count in the square of radius `s ≥ 4` is therefore `(2s+1)^2 - 1`.
-/

set_option maxHeartbeats 0 in
open OMA.S_oeis_a273446 in
theorem OMA.solution : type_of% @OMA.S_oeis_a273446.main := by
  have o (N : ℕ) (hN : N = 721 ∨ N = 729) (t : ℕ) : ∀ x y : ℤ,
      ¬(x + y ≤ t ∧ x - y ≤ t ∧ y - x ≤ t ∧ -x - y ≤ t) → state N t (x, y) = decide (1 ≤ t) := by
    induction t with
    | zero => intro x y h; simp [state] at h ⊢; omega
    | succ t ih =>
      intro x y h
      rw [state]
      simp only [nbrs, List.countP_cons, List.countP_nil]
      rw [ih x y (by omega), ih (x + 1) y (by omega), ih (x - 1) y (by omega),
        ih x (y + 1) (by omega), ih x (y - 1) (by omega)]
      rcases hN with rfl | rfl <;> cases t <;> simp [rule] <;> decide
  have b (t : ℕ) (ht : t ≤ 4) (x y : ℤ) : state 729 t (x, y) = state 721 t (x, y) ∧
      (t = 4 → state 721 t (x, y) = decide ((x, y) ≠ (0, 0))) := by
    by_cases hd : x + y ≤ 4 ∧ x - y ≤ 4 ∧ y - x ≤ 4 ∧ -x - y ≤ 4
    · obtain ⟨h1, h2, h3, h4⟩ : -4 ≤ x ∧ x ≤ 4 ∧ -4 ≤ y ∧ y ≤ 4 := by omega
      interval_cases t <;> interval_cases x <;> interval_cases y <;> decide
    · rw [o 729 (.inr rfl) t x y (by omega), o 721 (.inl rfl) t x y (by omega)]
      exact ⟨rfl, fun h => by subst h; simp; omega⟩
  have f (u v : ℤ) (h : u ≠ 0 ∨ v ≠ 0) : decide ((u, v) ≠ ((0 : ℤ), (0 : ℤ))) = true := by
    simp; omega
  have k (N : ℕ) (hN : N = 721 ∨ N = 729) (t : ℕ) (ht : 4 ≤ t) :
      ∀ x y : ℤ, state N t (x, y) = decide ((x, y) ≠ (0, 0)) := by
    induction t, ht using Nat.le_induction with
    | base =>
      intro x y
      rcases hN with rfl | rfl
      · exact (b 4 le_rfl x y).2 rfl
      · rw [(b 4 le_rfl x y).1]; exact (b 4 le_rfl x y).2 rfl
    | succ t _ ih =>
      intro x y
      rw [state]
      simp only [nbrs, List.countP_cons, List.countP_nil, ih]
      by_cases hx : -1 ≤ x ∧ x ≤ 1 ∧ -1 ≤ y ∧ y ≤ 1
      · obtain ⟨h1, h2, h3, h4⟩ := hx
        rcases hN with rfl | rfl <;> interval_cases x <;> interval_cases y <;> decide
      · rw [f x y (by omega), f (x + 1) y (by omega), f (x - 1) y (by omega),
          f x (y + 1) (by omega), f x (y - 1) (by omega)]
        rcases hN with rfl | rfl <;> decide
  have e (t : ℕ) : state 729 t = state 721 t := by
    funext ⟨x, y⟩
    rcases Nat.le_total t 4 with h | h
    · exact (b t h x y).1
    · rw [k 729 (.inr rfl) t h, k 721 (.inl rfl) t h]
  refine ⟨fun n => by simp only [a, count, e], fun n hn => ?_⟩
  have h8 : 2 ^ 3 ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
  obtain ⟨s, hs⟩ : ∃ s, 2 ^ n = s + 8 := ⟨2 ^ n - 8, by omega⟩
  have hk (p : ℤ × ℤ) : state 721 (2 ^ n - 1) p = decide (p ≠ (0, 0)) :=
    k 721 (.inl rfl) _ (by omega) p.1 p.2
  simp only [a, count, hk, decide_eq_true_eq]
  rw [Finset.filter_ne', Finset.card_erase_of_mem (by simp; exact_mod_cast Nat.one_le_two_pow), Finset.card_product,
    Int.card_Icc,
    show 4 ^ n = 2 ^ n * 2 ^ n by rw [← mul_pow]; norm_num, hs,
    show (((s + 8 - 1 : ℕ) : ℤ) + 1 - -((s + 8 - 1 : ℕ) : ℤ)).toNat = 2 * s + 15 by omega,
    show (2 * s + 15) * (2 * s + 15) = 4 * (s * s) + 60 * s + 225 by ring,
    show (s + 8) * (s + 8) = s * s + 16 * s + 64 by ring]
  omega
