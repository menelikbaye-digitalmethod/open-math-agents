import Mathlib

/-!
# OEIS A278212: bishops vs queens conjecture

Source: https://oeis.org/A278212
Credit: @max-otc

Conjecture (Peter Kagey): a(n) = floor(A275815(n)/2), where a(n) is the maximum total number of
possible moves of any number of same-colored bishops on an n X n board, and A275815(n) is the same
for queens.
Conventions: squares are (x, y) with 0 ≤ x, y < n; a piece set S is any subset of squares. A move is
a pair (piece, destination) reached along a ray through empty squares only (own pieces block, no
captures). Offset n ≥ 1, the conjecture is stated for all n ≥ 1.
-/

namespace OMA.S_oeis_a278212

/-- The squares of the n × n board. -/
noncomputable def board (n : ℕ) : Finset (ℤ × ℤ) :=
  (Finset.Ico (0 : ℤ) n) ×ˢ (Finset.Ico (0 : ℤ) n)

/-- Total number of moves of the pieces in S along the directions `dirs`: triples (piece, direction,
distance k ≥ 1) such that the k squares along the ray are all on the board and not in S. -/
noncomputable def moves (dirs : Finset (ℤ × ℤ)) (n : ℕ) (S : Finset (ℤ × ℤ)) : ℕ :=
  ∑ p ∈ S, ∑ d ∈ dirs,
    ((Finset.Icc (1 : ℤ) n).filter (fun k =>
      (p.1 + k * d.1, p.2 + k * d.2) ∈ board n ∧
      ∀ j ∈ Finset.Icc (1 : ℤ) k, (p.1 + j * d.1, p.2 + j * d.2) ∉ S)).card

/-- Maximum of `moves` over all piece placements. -/
noncomputable def maxMoves (dirs : Finset (ℤ × ℤ)) (n : ℕ) : ℕ :=
  (board n).powerset.sup (moves dirs n)

/-- Bishop directions. -/
def bishopDirs : Finset (ℤ × ℤ) := {(1, 1), (1, -1), (-1, 1), (-1, -1)}

/-- Queen directions. -/
def queenDirs : Finset (ℤ × ℤ) :=
  {(1, 1), (1, -1), (-1, 1), (-1, -1), (1, 0), (-1, 0), (0, 1), (0, -1)}

/-- A278212: maximum total number of bishop moves on an n X n board. -/
noncomputable def a (n : ℕ) : ℕ := maxMoves bishopDirs n

/-- A275815: maximum total number of queen moves on an n X n board. -/
noncomputable def q (n : ℕ) : ℕ := maxMoves queenDirs n

theorem main : ∀ n : ℕ, 1 ≤ n → a n = q n / 2 := by
  sorry

end OMA.S_oeis_a278212
