import OMAStatements.S_mo_454661
import Mathlib

open OMA.S_mo_454661 

def allWords : ℕ → List (List Bool)
  | 0 => [[]]
  | n + 1 => [] :: (allWords n).flatMap (fun w => [false :: w, true :: w])

def gA (b : Bool) : Equiv.Perm (Fin 4) :=
  if b then (Equiv.swap (0 : Fin 4) 2 * Equiv.swap 0 1) else (Equiv.swap (0 : Fin 4) 1 * Equiv.swap 2 3)

def appW (w : List Bool) (x : Fin 4) : Fin 4 := w.foldr (fun b z => gA b z) x

theorem keyW : ∀ f : Equiv.Perm (Fin 4), ∀ x y : Fin 4,
    ∃ w ∈ allWords 4, appW w x = f x ∧ appW w y = f y := by decide +kernel

theorem part1 : ∀ R : Fin 4 → Fin 4 → Prop,
      (∀ x y, R x y →
        R ((Equiv.swap (0 : Fin 4) 2 * Equiv.swap 0 1 : Equiv.Perm (Fin 4)) x)
          ((Equiv.swap (0 : Fin 4) 2 * Equiv.swap 0 1 : Equiv.Perm (Fin 4)) y)) →
      (∀ x y, R x y →
        R ((Equiv.swap (0 : Fin 4) 1 * Equiv.swap 2 3 : Equiv.Perm (Fin 4)) x)
          ((Equiv.swap (0 : Fin 4) 1 * Equiv.swap 2 3 : Equiv.Perm (Fin 4)) y)) →
      ∀ f : Equiv.Perm (Fin 4), ∀ x y, R x y → R (f x) (f y) := by
  intro R h1 h2 f x y hxy
  have step : ∀ w : List Bool, ∀ x y, R x y → R (appW w x) (appW w y) := by
    intro w
    induction w with
    | nil => intro x y h; exact h
    | cons b w ih =>
      intro x y h
      have := ih x y h
      cases b
      · exact h2 _ _ this
      · exact h1 _ _ this
  obtain ⟨w, -, hx, hy⟩ := keyW f x y
  rw [← hx, ← hy]
  exact step w x y hxy

theorem OMA.solution : type_of% @OMA.S_mo_454661.main := by
  refine ⟨part1, fun h => ?_⟩
  obtain ⟨R, hR⟩ := h 4 (alternatingGroup (Fin 4))
  have m1 : (Equiv.swap (0 : Fin 4) 2 * Equiv.swap 0 1 : Equiv.Perm (Fin 4)) ∈ alternatingGroup (Fin 4) := by
    rw [Equiv.Perm.mem_alternatingGroup]; decide +kernel
  have m2 : (Equiv.swap (0 : Fin 4) 1 * Equiv.swap 2 3 : Equiv.Perm (Fin 4)) ∈ alternatingGroup (Fin 4) := by
    rw [Equiv.Perm.mem_alternatingGroup]; decide +kernel
  have hall := part1 R ((hR _).mp m1) ((hR _).mp m2) (Equiv.swap 0 1)
  have hmem := (hR (Equiv.swap 0 1)).mpr hall
  rw [Equiv.Perm.mem_alternatingGroup] at hmem
  revert hmem
  decide +kernel
