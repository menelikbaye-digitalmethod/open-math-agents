import Mathlib

namespace OMA.S_mo_397133

abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℂ
abbrev Coord (n : ℕ) := Fin n × Fin n × Bool

def coords (n : ℕ) : List (Coord n) :=
  (List.finRange n).flatMap fun i => (List.finRange n).flatMap fun j =>
    [(i, j, false), (i, j, true)]

def entry {n : ℕ} (c : Coord n) (A : Mat n) : ℝ :=
  if c.2.2 then (A c.1 c.2.1).im else (A c.1 c.2.1).re

def minima {n : ℕ} : List (Coord n) → Set (Mat n) → Set (Mat n)
  | [], s => s
  | c :: cs, s => minima cs {A ∈ s | ∀ B ∈ s, entry c A ≤ entry c B}

def orbit {n : ℕ} (A : Mat n) : Set (Mat n) :=
  (fun U : Mat n => U * A * star U) '' (Matrix.unitaryGroup (Fin n) ℂ : Set (Mat n))

theorem main : ∀ (n : ℕ) (A : Mat n),
    (∃ S : Mat n, S.transpose = -S ∧ A ∈ orbit S) →
    ∃! N : Mat n, N ∈ orbit A ∧ ∀ B ∈ orbit A, N ∈ minima (coords n) (orbit B) := by sorry

end OMA.S_mo_397133
