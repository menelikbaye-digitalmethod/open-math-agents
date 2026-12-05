import OMAStatements.S_oeis_a202440
import Mathlib

open OMA.S_oeis_a202440

def G (n : Nat) (s : Fin 64) : Int :=
  count (n + 5) s - 3 * count (n + 4) s + 2 * count (n + 3) s + 2 * count (n + 2) s
    - 3 * count (n + 1) s + count n s

lemma G_succ (n : Nat) (s : Fin 64) : G (n + 1) s = step (G n) s := by
  simp only [G, count, step, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]

lemma G_all (n : Nat) : ∀ s, G (n + 2) s = 0 := by
  induction n with
  | zero => decide +kernel
  | succ n ih =>
    intro s
    rw [G_succ, funext ih]
    simp [step]

lemma D_all (n : Nat) :
    total (n + 6) - 4 * total (n + 5) + 6 * total (n + 4) - 4 * total (n + 3) + total (n + 2) = 0 := by
  induction n with
  | zero => decide +kernel
  | succ n ih =>
    have h : ∑ s : Fin 64, G (n + 2) s = 0 := Finset.sum_eq_zero fun s _ => G_all n s
    unfold G at h
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at h
    unfold total at *
    linarith

theorem OMA.solution : type_of% @OMA.S_oeis_a202440.main := by
  refine ⟨D_all, fun n => ?_⟩
  rcases n with _ | _ | _ | _ | _ | _ | m
  · rfl
  all_goals first | exact D_all m | decide +kernel
