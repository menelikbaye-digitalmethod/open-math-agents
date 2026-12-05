import Mathlib

/-!
# Chess pieces metrics in higher dimensions

Source: https://mathoverflow.net/questions/437443 (Marco Ripà, 29 December 2022).
Credit: Brandon Bodily (@brandonbodily · https://www.linkedin.com/in/brandon-bodily)

The question applies the knight metric to the cubic lattice `ℕ^k` and observes that for
`k = 3` the analogue of OEIS A232007 ("maximal number of moves needed by a knight to reach
every square from a fixed position on an `n × n` chessboard, or `-1` if it is not possible
to reach every square") would begin
`a(n) = 0, -1, -1, h(4), …`, "where `h(4) ∈ {3,4}`".

This file states the precise claims about that 3D sequence, and settles `h(4)`:

* the board of side `n` is `{0,…,n-1}^3`, modelled as `Fin n × Fin n × Fin n`;
* a 3D knight move changes one coordinate by `±1`, another by `±2` and leaves the third
  fixed. Over `ℤ`, `dx^2 + dy^2 + dz^2 = 5` holds exactly when `{|dx|,|dy|,|dz|} = {0,1,2}`
  (since `5 = 4 + 1 + 0` is the only way to write 5 as a sum of three squares), so the knight graph
  `knightGraph n` joins two cells at squared Euclidean distance `5`;
* the number of moves needed to go from `p` to `q` is the length of a walk in this graph;
* the fixed starting position is the corner `(0,0,0)`.

The statement says:
1. `a(2) = -1`: on the `2×2×2` board the cell `(1,1,1)` cannot be reached from `(0,0,0)`;
2. `a(3) = -1`: on the `3×3×3` board the centre `(1,1,1)` cannot be reached from `(0,0,0)`;
3. `h(4) = 4`: on the `4×4×4` board every cell is reachable from `(0,0,0)` in at most 4 moves,
   and some cell (in fact `(2,3,3)`) needs at least 4 moves. So `h(4) = 4`, not `3`.
   (A brute-force BFS also shows that every cell of the `4×4×4` board has eccentricity at most
   4, so `4` is also the diameter of the graph. Only the corner reading is stated here.)

Not stated here: the question's request for references, and its side remark on a pawn sequence.
-/

namespace OMA.S_mo_437443

/-- The 3D knight graph on the cubic board `{0,…,n-1}^3`: two cells are adjacent exactly when
their squared Euclidean distance is `5`, i.e. when one coordinate changes by `±1`, another
by `±2`, and the third stays fixed. (`SimpleGraph.fromRel` only symmetrises the relation and
removes loops; this relation is already symmetric and never holds for `p = q`.) -/
def knightGraph (n : ℕ) : SimpleGraph (Fin n × Fin n × Fin n) :=
  SimpleGraph.fromRel fun p q =>
    (((p.1 : ℕ) : ℤ) - ((q.1 : ℕ) : ℤ)) ^ 2 + (((p.2.1 : ℕ) : ℤ) - ((q.2.1 : ℕ) : ℤ)) ^ 2 +
      (((p.2.2 : ℕ) : ℤ) - ((q.2.2 : ℕ) : ℤ)) ^ 2 = 5

/-- `a(2) = a(3) = -1` and `h(4) = 4` for the 3D knight from the corner `(0,0,0)`. -/
theorem main :
    (¬ (knightGraph 2).Reachable (0, 0, 0) (1, 1, 1)) ∧
    (¬ (knightGraph 3).Reachable (0, 0, 0) (1, 1, 1)) ∧
    (∀ q : Fin 4 × Fin 4 × Fin 4, ∃ w : (knightGraph 4).Walk (0, 0, 0) q, w.length ≤ 4) ∧
    (∃ q : Fin 4 × Fin 4 × Fin 4, ∀ w : (knightGraph 4).Walk (0, 0, 0) q, 4 ≤ w.length) := by
  sorry

end OMA.S_mo_437443
