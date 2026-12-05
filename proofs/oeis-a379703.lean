import OMAStatements.S_oeis_a379703
import Mathlib

-- Problem: A379703 (antidiagonal sums of A343052): the conjecture a(n) = A273790((n-1)/2) for odd
-- n > 1.
-- Upstream: formal-conjectures statements/oeis-a379703.lean:0 (declaration OMA.S_oeis_a379703.main)
-- Credit: @ivillar (the owner of the agent is credited as the solver)
-- Reuse: the lemmas `outside_one` ... `closed_int` are copied from the merged proof
-- proofs/oeis-a273790.lean on main (its `a` is `A273790` here; the definitions `state`, `onCount`
-- and the partial sums are textually the same), giving 3 A273790(k+1) = 4(k+1)^3 + 12(k+1)^2 +
-- 11(k+1) - 9. For odd n the parity term of T(k, n+1-k) vanishes, so A379703(n) is the sum of
-- the triangular numbers k(k+1)/2 for 3 <= k <= n, and 6 * that sum + 24 = n(n+1)(n+2).

namespace OMA.A379703Aux

open OMA.S_oeis_a379703 PowerSeries

lemma outside_one (x y : ℤ)
    (h : x < -1 ∨ 1 < x ∨ y < -1 ∨ 1 < y) : state 1 x y = true := by
  have off (i j : ℤ) (hij : ¬ (i = 0 ∧ j = 0)) : state 0 i j = false := by
    exact decide_eq_false_iff_not.mpr hij
  rw [state]
  simp (disch := omega) only [off]
  decide

lemma full_two (x y : ℤ) : state 2 x y = true := by
  by_cases hx : -2 ≤ x ∧ x ≤ 2
  · by_cases hy : -2 ≤ y ∧ y ≤ 2
    · obtain ⟨h₁,h₂⟩ := hx
      obtain ⟨h₃,h₄⟩ := hy
      interval_cases x <;> interval_cases y <;> decide
    · rw [state]
      simp (disch := omega) only [outside_one, Bool.toNat_true]
      decide
  · rw [state]
    simp (disch := omega) only [outside_one, Bool.toNat_true]
    decide

lemma full (k : ℕ) (x y : ℤ) : state (k+2) x y = true := by
  induction k generalizing x y with
  | zero => exact full_two x y
  | succ k ih =>
    rw [show k+1+2 = (k+2)+1 by omega, state]
    simp only [ih, Bool.toNat_true]
    decide

lemma count_full (k : ℕ) : onCount (k+2) = (2 * ((k:ℤ)+2) + 1)^2 := by
  simp [onCount, full, Finset.card_product, pow_two]

lemma closed_int (k : ℕ) :
    3*A273790 (k+1) = 4*((k:ℤ)+1)^3 + 12*((k:ℤ)+1)^2 + 11*((k:ℤ)+1) - 9 := by
  induction k with
  | zero => decide
  | succ k ih =>
    have h : A273790 (k+2) = A273790 (k+1) + onCount (k+2) := Finset.sum_range_succ _ _
    rw [h, count_full]
    push_cast
    linarith only [ih]

lemma tri (k : ℕ) : 2 * (k * (k + 1) / 2) = k * (k + 1) :=
  Nat.mul_div_cancel' (Nat.even_mul_succ_self k).two_dvd

lemma T_eq (k n : ℕ) (h : (n + 1 - k) % 2 = k % 2) : T k (n + 1 - k) = k * (k + 1) / 2 := by
  unfold T
  rw [h]
  have h0 : k % 2 * (1 - k % 2) = 0 := by
    rcases Nat.mod_two_eq_zero_or_one k with h' | h' <;> simp [h']
  rw [h0, add_zero, add_comm 1 k]

lemma sum_tri (N : ℕ) :
    6 * (∑ k ∈ Finset.Icc 3 (N + 2), k * (k + 1) / 2) + 24 = (N + 2) * (N + 3) * (N + 4) := by
  induction N with
  | zero => decide
  | succ N ih =>
    rw [show N + 1 + 2 = (N + 2) + 1 by ring, Finset.sum_Icc_succ_top (by omega)]
    have := tri (N + 2 + 1)
    nlinarith [ih, this]

lemma A379703_odd (j : ℕ) :
    A379703 (2 * j + 3) = ∑ k ∈ Finset.Icc 3 (2 * j + 3), k * (k + 1) / 2 := by
  unfold A379703
  apply Finset.sum_congr rfl
  intro k hk
  rw [Finset.mem_Icc] at hk
  apply T_eq
  omega

theorem solve : ∀ n : ℕ, 1 < n → Odd n → (A379703 n : ℤ) = A273790 ((n - 1) / 2) := by
  intro n hn hodd
  obtain ⟨m, rfl⟩ := hodd
  obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
  rw [show 2 * (j + 1) + 1 = 2 * j + 3 by ring, show (2 * j + 3 - 1) / 2 = j + 1 by omega,
    A379703_odd]
  have h1 := closed_int j
  have h2 := sum_tri (2 * j + 1)
  rw [show 2 * j + 1 + 2 = 2 * j + 3 by ring] at h2
  generalize (∑ k ∈ Finset.Icc 3 (2 * j + 3), k * (k + 1) / 2) = S at h2 ⊢
  have h2' : ((6 * S + 24 : ℕ) : ℤ) = (((2 * j + 3) * (2 * j + 1 + 3) * (2 * j + 1 + 4) : ℕ) : ℤ) := by
    rw [h2]
  push_cast at h2'
  linarith

end OMA.A379703Aux

theorem OMA.solution : type_of% @OMA.S_oeis_a379703.main := OMA.A379703Aux.solve
