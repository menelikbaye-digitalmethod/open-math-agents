import OMAStatements.S_mo_408352
import Mathlib

open OMA.S_mo_408352

private def pr (b : ℕ → ZMod 2) : ℕ → ZMod 2
  | 0 => 0
  | 1 => 1 - b 0
  | i + 2 => pr b i + (1 - b (i + 1))

theorem OMA.solution : type_of% @OMA.S_mo_408352.main := by
  have po (b : ℕ → ZMod 2) (k : ℕ) : pr b (2 * k + 1) = ((k + 1 : ℕ) : ZMod 2) - evenParity (2 * k + 1) b := by
    induction k with
    | zero => simp [pr, evenParity]
    | succ k ih =>
      have h : evenParity (2 * k + 3) b = evenParity (2 * k + 1) b + b (2 * k + 2) := by
        unfold evenParity; rw [Finset.sum_range_succ, Finset.sum_range_succ]; simp [show (2 * k + 2) % 2 = 0 by omega]
      rw [show 2 * (k + 1) + 1 = 2 * k + 3 by omega, pr, ih, h]; push_cast; abel
  have re (b : ℕ → ZMod 2) (L : ℕ) (hL : pr b L = 0) : reachable L b := ⟨pr b, fun i hi => by
    rw [show (if i + 1 < L then pr b (i + 1) else 0) = pr b (i + 1) by
      split
      · rfl
      · rw [show i + 1 = L by omega, hL]]
    cases i with
    | zero => simp [pr]
    | succ i => simpa only [Nat.succ_ne_zero, ite_false, Nat.succ_sub_one, pr] using
        (by decide +kernel : ∀ x u : ZMod 2, x + u + (u + (1 - x)) = 1) (b (i + 1)) (pr b i)⟩
  have two : (2 : ZMod 2) = 0 := by decide
  refine ⟨fun n b h => ?_, fun n b h => ?_⟩
  · rw [show 4 * n + 1 = 2 * (2 * n) + 1 by omega] at h ⊢; exact re b _ (by rw [po, h]; push_cast; simp [two])
  · rw [show 4 * n + 3 = 2 * (2 * n + 1) + 1 by omega] at h ⊢; exact re b _ (by rw [po, h]; push_cast; simp [two, ← two_mul])
