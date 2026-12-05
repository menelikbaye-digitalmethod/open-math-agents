import OMAStatements.S_mo_485160
import Mathlib

open OMA.S_mo_485160

theorem OMA.hD (k : ℕ) : dfact (2 * k) = 2 ^ k * k.factorial := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [show 2 * (k + 1) = 2 * k + 2 by ring, dfact, ih, Nat.factorial_succ, pow_succ]
    ring

theorem OMA.hS (k : ℕ) : summand (k + 1) =
    4 * ((k:ℝ) + 1) ^ 2 * (k.factorial : ℝ) ^ 2 * ((k+1).factorial : ℝ) / ((3 * k + 3).factorial : ℝ) := by
  unfold summand
  rw [show 2 * (k + 1) - 2 = 2 * k by omega, OMA.hD, show 3 * (k + 1) = 3 * k + 3 by ring]
  have h1 : (0:ℝ) < ((3 * k + 3).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  field_simp
  push_cast
  rw [show (4:ℝ) = 2^2 by norm_num, ← pow_mul]
  ring

theorem OMA.hStep (k : ℕ) : summand (k + 2) = summand (k + 1) *
      (((1 + k) * (2 + k) * (2 + k) * (1/27:ℝ)) /
        ((4/3 + k) * (5/3 + k) * ((k : ℝ) + 1))) := by
  rw [OMA.hS, show k + 2 = (k + 1) + 1 by ring, OMA.hS]
  rw [show 3 * (k + 1) + 3 = (3 * k + 3) + 1 + 1 + 1 by ring]
  simp only [Nat.factorial_succ]
  push_cast
  have h1 : (0:ℝ) < ((3 * k + 3).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have h2 : (0:ℝ) < ((k).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have h3 : (0:ℝ) < (k:ℝ) + 1 := by positivity
  have h4 : (0:ℝ) < 4/3 + (k:ℝ) := by positivity
  have h5 : (0:ℝ) < 5/3 + (k:ℝ) := by positivity
  field_simp
  ring

theorem OMA.hEq (k : ℕ) : summand (k + 1) = 2 / 3 * hypTerm 1 2 2 (4 / 3) (5 / 3) (1 / 27) k := by
  induction k with
  | zero =>
    rw [OMA.hS]; simp [Nat.factorial]; norm_num [hypTerm]
  | succ k ih =>
    rw [OMA.hStep, ih, hypTerm]
    push_cast
    ring

theorem OMA.hBound (k : ℕ) : 0 ≤ hypTerm 1 2 2 (4 / 3) (5 / 3) (1 / 27) k ∧
    hypTerm 1 2 2 (4 / 3) (5 / 3) (1 / 27) k ≤ (1/2:ℝ) ^ k := by
  induction k with
  | zero => simp [hypTerm]
  | succ k ih =>
    obtain ⟨h0, h1⟩ := ih
    rw [hypTerm, pow_succ]
    have hk : (0:ℝ) ≤ k := Nat.cast_nonneg k
    have hr0 : 0 ≤ ((1 + (k:ℝ)) * (2 + k) * (2 + k) * (1/27:ℝ)) /
        ((4/3 + k) * (5/3 + k) * ((k : ℝ) + 1)) := by positivity
    have hr1 : ((1 + (k:ℝ)) * (2 + k) * (2 + k) * (1/27:ℝ)) /
        ((4/3 + k) * (5/3 + k) * ((k : ℝ) + 1)) ≤ 1/2 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith [mul_nonneg hk hk, mul_nonneg (mul_nonneg hk hk) hk]
    constructor
    · exact mul_nonneg h0 hr0
    · exact mul_le_mul h1 hr1 hr0 (by positivity)

theorem OMA.solution : type_of% @OMA.S_mo_485160.main := by
  have hs : Summable (hypTerm 1 2 2 (4 / 3) (5 / 3) (1 / 27)) :=
    Summable.of_nonneg_of_le (fun k => (OMA.hBound k).1) (fun k => (OMA.hBound k).2)
      summable_geometric_two
  have := (hs.hasSum).mul_left (2/3)
  unfold hyp3F2
  rw [show (fun k : ℕ => summand (k + 1)) =
    (fun k : ℕ => 2 / 3 * hypTerm 1 2 2 (4 / 3) (5 / 3) (1 / 27) k) from funext OMA.hEq]
  exact this
