import Mathlib

/-! # Finding a largest set of strings of bounded pairwise Levenshtein distance
https://mathoverflow.net/questions/28195
-/
namespace OMA.S_mo_28195

def dist {M : ℕ} : List (Fin M) → List (Fin M) → ℕ
  | [], v => v.length
  | a :: u, [] => u.length + 1
  | a :: u, b :: v => min (1 + dist u (b :: v)) (min (1 + dist (a :: u) v) ((if a = b then 0 else 1) + dist u v))
termination_by u v => u.length + v.length

abbrev Word (M L : ℕ) := Fin L → Fin M
abbrev near {M L : ℕ} (p : ℕ) (x y : Word M L) := dist (List.ofFn x) (List.ofFn y) ≤ p
def good {M L : ℕ} (p : ℕ) (s : Finset (Word M L)) := ∀ x ∈ s, ∀ y ∈ s, near p x y

def neighbors {M L : ℕ} (p : ℕ) (x : Word M L) (u : Finset (Word M L)) := u.filter fun y => y ≠ x ∧ near p x y ∧ near p y x

/-- Compare the best family skipping the current word with the best family extending it. -/
def search {M L : ℕ} (p : ℕ) : List (Word M L) → Finset (Word M L) → Finset (Word M L)
  | [], _ => ∅
  | x :: xs, u =>
    let a := search p xs u
    if x ∈ u ∧ near p x x then
      let b := insert x (search p xs (neighbors p x u))
      if a.card ≤ b.card then b else a
    else a

def words (M : ℕ) : (L : ℕ) → List (Word M L)
  | 0 => [Matrix.vecEmpty]
  | L+1 => (List.finRange M).flatMap fun a => (words M L).map fun w => Fin.cons a w

def family (M L p : ℕ) := search p (words M L) Finset.univ

theorem main : ∀ (M L p : ℕ), 0 < M → good p (family M L p) ∧ ∀ t : Finset (Word M L), good p t → t.card ≤ (family M L p).card := by sorry
end OMA.S_mo_28195
