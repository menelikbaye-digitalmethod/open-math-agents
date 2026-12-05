import OMAStatements.S_mo_107895
import Mathlib

open OMA.S_mo_107895

private def wt (n : ℕ) (w : ℕ → ZMod n) (xs : List ℕ) (k : ℕ) : ZMod n :=
  (xs.map fun x => w x * (x : ZMod n) ^ k).sum

private lemma van (n : ℕ) : ∀ (xs : List ℕ) (w : ℕ → ZMod n),
    (∀ k < xs.length, wt n w xs k = 0) → ∀ k, wt n w xs k = 0
  | [], _, _, _ => rfl
  | a :: xs, w, h, k => by
    let w' (x : ℕ) := ((x : ZMod n) - a) * w x
    have hst (m : ℕ) : wt n w (a :: xs) (m + 1) - a * wt n w (a :: xs) m = wt n w' xs m := by
      have sub (l : List ℕ) : wt n w l (m + 1) - a * wt n w l m = wt n w' l m := by
        induction l with
        | nil => simp [wt]
        | cons x l ih => simp only [wt, pow_succ] at ih ⊢; simp only [List.map_cons, List.sum_cons, w']; linear_combination ih
      simpa [wt, w'] using sub (a :: xs)
    have ht := van n xs w' fun m hm => by
      have e := hst m; rw [h (m + 1) (by simp; omega), h m (by simp; omega), mul_zero, sub_zero] at e; exact e.symm
    induction k with
    | zero => exact h 0 (by simp)
    | succ m ih => simpa [ih, ht m] using hst m

theorem OMA.solution : type_of% @OMA.S_mo_107895.main := by
  intro n xs _ _ _
  refine ⟨fun h k hk => h k (Finset.mem_Icc.1 hk).1, fun h k hk => ?_⟩
  have hc (m : ℕ) : wt n Nat.cast xs m = (powerSum xs (m + 1) : ZMod n) := by
    simp only [wt, powerSum, Nat.cast_list_sum, List.map_map]
    refine congrArg List.sum (List.map_congr_left fun x _ => ?_)
    simp [pow_succ, mul_comm]
  have hv := van n xs Nat.cast fun m hm => by
    rw [hc, ZMod.natCast_eq_zero_iff]; exact h (m + 1) (Finset.mem_Icc.2 ⟨by omega, by omega⟩)
  cases k with
  | zero => omega
  | succ m => exact (ZMod.natCast_eq_zero_iff _ _).1 ((hc m).symm.trans (hv m))
