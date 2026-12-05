import Mathlib
/-! # Good range and fair range
https://mathoverflow.net/questions/304678

Test the proposed implication on the standard compact diagonal Cartan of SU(n,1).
The Cartan involution is diagonal conjugation, so the standard block (n,1)
parabolic is stable. We use diagonal character coordinates modulo the all-ones
vector: integer tuples are integral weights and their pairings with roots are
coordinate differences. Doubled pairings remove the halves in the rho shifts.
-/
namespace OMA.S_mo_304678
abbrev Idx (n : ℕ) := Fin (n+1)
def pos (n : ℕ) := (Finset.univ : Finset (Idx n × Idx n)).filter fun p => p.1 < p.2
def nil (n : ℕ) := (pos n).filter fun p => p.2 = Fin.last n
def levi (n : ℕ) := (pos n).filter fun p => p.2 ≠ Fin.last n
def pair {n : ℕ} (x : Idx n → ℤ) (a : Idx n × Idx n) := x a.1 - x a.2
def root {n : ℕ} (a : Idx n × Idx n) (i : Idx n) : ℤ := (if a.1 = i then 1 else 0) - (if a.2 = i then 1 else 0)
def inRange {n : ℕ} (x : Idx n → ℤ) (s : Finset (Idx n × Idx n)) := ∀ a ∈ nil n, 0 ≤ 2 * pair x a + ∑ b ∈ s, pair (root b) a
 theorem main : ∀ (n : ℕ), 2 ≤ n → ∀ x : Idx n → ℤ, (∀ a ∈ levi n, pair x a = 0) → inRange x (nil n) → inRange x (pos n) := by sorry
end OMA.S_mo_304678
