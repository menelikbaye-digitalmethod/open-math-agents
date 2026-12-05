import Mathlib

/-! # Action of the mapping class group on curves and triangulations
https://mathoverflow.net/questions/419218

Test universal existence of the proposed arc pool on marked disks. Vertices are numbered in positive cyclic order. Interior arc classes in a disk are diagonals, and a triangulation uses n-3 noncrossing diagonals. The orientation-preserving mapping class group allowing permutation of the unlabelled marks acts by cyclic shifts. Boundary sides, common to every triangulation, are implicit.
-/
namespace OMA.S_mo_419218
abbrev Edge (n : ℕ) := Fin n × Fin n
abbrev diagonal {n : ℕ} (e : Edge n) := e.1.val + 1 < e.2.val ∧ ¬ (e.1.val = 0 ∧ e.2.val + 1 = n)
abbrev cross {n : ℕ} (a b : Edge n) := (a.1 < b.1 ∧ b.1 < a.2 ∧ a.2 < b.2) ∨ (b.1 < a.1 ∧ a.1 < b.2 ∧ b.2 < a.2)
abbrev triangulation {n : ℕ} (T : Finset (Edge n)) := T.card = n - 3 ∧ (∀ e ∈ T, diagonal e) ∧ ∀ a ∈ T, ∀ b ∈ T, ¬ cross a b

def rotate {n : ℕ} [NeZero n] (k : Fin n) (T : Finset (Edge n)) : Finset (Edge n) := T.image (fun e => (min (k + e.1) (k + e.2), max (k + e.1) (k + e.2)))

def orbit {n : ℕ} [NeZero n] (T : Finset (Edge n)) := Finset.univ.image (fun k => rotate k T)

theorem main : ∀ n : ℕ, [NeZero n] → 3 ≤ n → ∃ A : Finset (Edge n), (∀ e ∈ A, diagonal e) ∧ ∀ T : Finset (Edge n), triangulation T → ((orbit T).filter (· ⊆ A)).card = 1 := by sorry
end OMA.S_mo_419218
