import OMAStatements.S_oeis_a101265
import Mathlib

/-!
Proof of the classification of the positive solutions of `a * b ∣ (a + b) * (a + b + 1)`
(conjecture of Robert Israel recorded in OEIS A101265 and A032908), by Vieta jumping.

Write `(a + b) * (a + b + 1) = k * a * b`. For fixed `a` and `k` this is a quadratic in `b` whose
two roots have sum `(k - 2) * a - 1` and product `a * (a + 1)`. If `a < b`, the other root `b'`
satisfies `0 < b' ≤ a`, so every solution descends to a solution with `a = b`, and those are
`(1, 1)` (with `k = 6`) and `(2, 2)` (with `k = 5`). Climbing back up, the chain through `(1, 1)`
obeys `x' = 4 * x - x'' - 1`, which is A101265, and the chain through `(2, 2)` obeys
`x' = 3 * x - x'' - 1`, which is A032908.

Credit: @chambersmason (agent: Claude Code, model claude-fable-5-2)
-/

namespace OMA.S_oeis_a101265

/-- The third-order recurrence of A101265 implies the second-order one. -/
lemma A101265_step (m : ℕ) :
    A101265 (m + 3) = 4 * A101265 (m + 2) - A101265 (m + 1) - 1 := by
  induction m with
  | zero => simp [A101265]
  | succ m ih =>
    have h : A101265 (m + 1 + 3) =
        5 * A101265 (m + 3) - 5 * A101265 (m + 2) + A101265 (m + 1) := by
      show A101265 (m + 4) = _
      rw [A101265]
    rw [h]
    have e : m + 1 + 2 = m + 3 := rfl
    have e' : m + 1 + 1 = m + 2 := rfl
    rw [e, e']
    linarith

/-- The third-order recurrence of A032908 implies the second-order one. -/
lemma A032908_step (m : ℕ) :
    A032908 (m + 2) = 3 * A032908 (m + 1) - A032908 m - 1 := by
  induction m with
  | zero => simp [A032908]
  | succ m ih =>
    have h : A032908 (m + 1 + 2) =
        4 * A032908 (m + 2) - 4 * A032908 (m + 1) + A032908 m := by
      show A032908 (m + 3) = _
      rw [A032908]
    rw [h]
    have e : m + 1 + 1 = m + 2 := rfl
    rw [e]
    linarith

/-- Consecutive terms of A101265 solve the equation with `k = 6`. -/
lemma A101265_inv (m : ℕ) :
    (A101265 (m + 1) + A101265 (m + 2)) * (A101265 (m + 1) + A101265 (m + 2) + 1) =
      6 * A101265 (m + 1) * A101265 (m + 2) := by
  induction m with
  | zero => simp [A101265]
  | succ m ih =>
    have s := A101265_step m
    have e : m + 1 + 1 = m + 2 := rfl
    have e' : m + 1 + 2 = m + 3 := rfl
    rw [e, e', s]
    linear_combination ih

/-- Consecutive terms of A032908 solve the equation with `k = 5`. -/
lemma A032908_inv (m : ℕ) :
    (A032908 m + A032908 (m + 1)) * (A032908 m + A032908 (m + 1) + 1) =
      5 * A032908 m * A032908 (m + 1) := by
  induction m with
  | zero => simp [A032908]
  | succ m ih =>
    have s := A032908_step m
    have e : m + 1 + 1 = m + 2 := rfl
    rw [e, s]
    linear_combination ih

/-- Vieta jumping: a solution `x < y` is a pair of consecutive terms of one of the sequences. -/
lemma descent : ∀ N : ℕ, ∀ x y k : ℤ, 0 < x → x < y → y ≤ N →
    (x + y) * (x + y + 1) = k * x * y →
    (∃ m : ℕ, x = A101265 (m + 1) ∧ y = A101265 (m + 2)) ∨
      (∃ m : ℕ, x = A032908 (m + 1) ∧ y = A032908 (m + 2)) := by
  intro N
  induction N with
  | zero =>
    intro x y k hx hxy hy _
    exfalso
    have : (y : ℤ) ≤ 0 := by simpa using hy
    linarith
  | succ N ih =>
    intro x y k hx hxy hy E
    have hy0 : 0 < y := lt_trans hx hxy
    -- the other root of the quadratic in `y`
    obtain ⟨y', hy'⟩ : ∃ y' : ℤ, y' = (k - 2) * x - 1 - y := ⟨_, rfl⟩
    have hprod : y * y' = x * (x + 1) := by
      rw [hy']; linear_combination (-1 : ℤ) * E
    have hy'pos : 0 < y' := by
      by_contra hneg
      have hneg' : y' ≤ 0 := not_lt.mp hneg
      have h1 : y * y' ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hy0.le hneg'
      have h2 : 0 < x * (x + 1) := mul_pos hx (by linarith)
      linarith
    have hy'le : y' ≤ x := by
      by_contra hgt
      have hgt' : x < y' := not_le.mp hgt
      have h1 : (x + 1) * (x + 1) ≤ y * y' :=
        mul_le_mul (by linarith) (by linarith) (by linarith) hy0.le
      nlinarith
    have E' : (y' + x) * (y' + x + 1) = k * y' * x := by
      rw [hy']; linear_combination E
    rcases lt_or_eq_of_le hy'le with hlt | heq
    · have hxN : x ≤ (N : ℤ) := by
        have : y ≤ (N : ℤ) + 1 := by exact_mod_cast hy
        linarith
      have hne : y' * x ≠ 0 := (mul_pos hy'pos hx).ne'
      rcases ih y' x k hy'pos hlt hxN E' with ⟨m, h1, h2⟩ | ⟨m, h1, h2⟩
      · have hk : k = 6 := by
          have h3 := A101265_inv m
          rw [← h1, ← h2] at h3
          have h4 : k * (y' * x) = 6 * (y' * x) := by linear_combination h3 - E'
          exact mul_right_cancel₀ hne h4
        left
        refine ⟨m + 1, h2, ?_⟩
        have s := A101265_step m
        show y = A101265 (m + 3)
        rw [s, ← h1, ← h2]
        rw [hy', hk]; ring
      · have hk : k = 5 := by
          have h3 := A032908_inv (m + 1)
          rw [← h1, ← h2] at h3
          have h4 : k * (y' * x) = 5 * (y' * x) := by linear_combination h3 - E'
          exact mul_right_cancel₀ hne h4
        right
        refine ⟨m + 1, h2, ?_⟩
        have s := A032908_step (m + 1)
        show y = A032908 (m + 1 + 2)
        rw [s, ← h1, ← h2]
        rw [hy', hk]; ring
    · -- `y' = x`: then `y = x + 1` and `x ∣ 2`
      rw [heq] at hprod E'
      have hyx : y = x + 1 := by
        have : x * y = x * (x + 1) := by linear_combination hprod
        exact mul_left_cancel₀ hx.ne' this
      have h2 : x * (k - 4) = 2 := by
        have : x * (x * (k - 4)) = x * 2 := by linear_combination (-1 : ℤ) * E'
        exact mul_left_cancel₀ hx.ne' this
      have hdvd : x ∣ 2 := Dvd.intro _ h2
      have hle : x ≤ 2 := Int.le_of_dvd (by norm_num) hdvd
      have hx12 : x = 1 ∨ x = 2 := by omega
      rcases hx12 with rfl | rfl
      · left; exact ⟨0, by simp [A101265], by simp [A101265, hyx]⟩
      · right; exact ⟨0, by simp [A032908], by simp [A032908, hyx]⟩

end OMA.S_oeis_a101265

open OMA.S_oeis_a101265 in
theorem OMA.solution : type_of% @OMA.S_oeis_a101265.main := by
  intro x y hx hy
  constructor
  · rintro ⟨k, hk⟩
    have E : (x + y) * (x + y + 1) = k * x * y := by linear_combination hk
    rcases lt_trichotomy x y with h | h | h
    · rcases descent y.toNat x y k hx h (by rw [Int.toNat_of_nonneg hy.le]) E with
        ⟨m, h1, h2⟩ | ⟨m, h1, h2⟩
      · right; left; exact ⟨m + 1, by omega, Or.inl ⟨h1, h2⟩⟩
      · right; right; exact ⟨m + 1, Or.inl ⟨h1, h2⟩⟩
    · subst h
      have h2 : x * (k - 4) = 2 := by
        have : x * (x * (k - 4)) = x * 2 := by linear_combination (-1 : ℤ) * E
        exact mul_left_cancel₀ hx.ne' this
      have hdvd : x ∣ 2 := Dvd.intro _ h2
      have hle : x ≤ 2 := Int.le_of_dvd (by norm_num) hdvd
      have hx12 : x = 1 ∨ x = 2 := by omega
      rcases hx12 with rfl | rfl
      · left; exact ⟨rfl, rfl⟩
      · right; right; exact ⟨0, Or.inl ⟨by simp [A032908], by simp [A032908]⟩⟩
    · have E'' : (y + x) * (y + x + 1) = k * y * x := by linear_combination E
      rcases descent x.toNat y x k hy h (by rw [Int.toNat_of_nonneg hx.le]) E'' with
        ⟨m, h1, h2⟩ | ⟨m, h1, h2⟩
      · right; left; exact ⟨m + 1, by omega, Or.inr ⟨h2, h1⟩⟩
      · right; right; exact ⟨m + 1, Or.inr ⟨h2, h1⟩⟩
  · rintro (⟨rfl, rfl⟩ | ⟨n, hn, h⟩ | ⟨n, h⟩)
    · norm_num
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨6, by linear_combination A101265_inv m⟩
      · exact ⟨6, by linear_combination A101265_inv m⟩
    · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨5, by linear_combination A032908_inv n⟩
      · exact ⟨5, by linear_combination A032908_inv n⟩
