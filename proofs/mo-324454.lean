import OMAStatements.S_mo_324454
import Mathlib

open OMA.S_mo_324454 

def fs {X : Type} (op : X → X → X) (x y : X) : ℕ → X
  | 0 => y
  | 1 => x
  | (n + 2) => op (fs op x y (n + 1)) (fs op x y n)

theorem OMA.solution : type_of% @OMA.S_mo_324454.main := by
  intro X op one hLD hl hr
  refine ⟨?_, ?_⟩
  · intro x p hp0 hps n
    induction n with
    | zero => rw [hps 0, hp0]
    | succ n ih =>
      calc p (n + 2) = op x (p (n + 1)) := hps _
        _ = op x (op (p n) (p n)) := by rw [ih]
        _ = op (op x (p n)) (op x (p n)) := hLD _ _ _
        _ = op (p (n + 1)) (p (n + 1)) := by rw [← hps n]
  · intro hall ⟨a, b, hab⟩ hassoc
    have key : ∀ x, x = one := by
      intro x
      have hc : ∀ n, op x (fs op x x n) = op (fs op x x n) x ∧
          op x (fs op x x (n + 1)) = op (fs op x x (n + 1)) x := by
        intro n
        induction n with
        | zero => exact ⟨rfl, rfl⟩
        | succ n ih =>
          refine ⟨ih.2, ?_⟩
          show op x (op (fs op x x (n + 1)) (fs op x x n)) =
            op (op (fs op x x (n + 1)) (fs op x x n)) x
          rw [← hassoc, ih.2, hassoc, ih.1, hassoc]
      obtain ⟨m, hm⟩ := hall x x (fs op x x) rfl rfl (fun n => rfl)
      have := (hc m).1
      rw [hm, hr, hl] at this
      exact this.symm
    exact hab ((key a).trans (key b).symm)
