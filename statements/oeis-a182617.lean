import Mathlib

/-!
# OEIS A182617: toothpicks in a toothpick spiral around n cells on the hexagonal net

Source: https://oeis.org/A182617
Credit: Sudharsan Rajendiran

A182617(n) is the number of toothpicks in the toothpick spiral on the hexagonal net (honeycomb)
at the moment when `n` hexagonal cells are ON, a cell being ON when all 6 of its vertices are
covered by toothpicks. Vincenzo Librandi conjectured (Sep 2017) that
`a(n) = 2n + ⌈√(12n - 3)⌉` for `n > 0`. We state exactly this.

Conventions: we place the honeycomb in the triangular lattice `ℤ × ℤ` (coordinates in the basis
`1, ω` with `ω = e^{iπ/3}`); the six unit directions are `dvec 0, ..., dvec 5` in
counterclockwise order. The spiral is the self-avoiding walk of unit toothpicks that starts at
the origin with heading `0` and at each step turns left by 60 degrees if the vertex in that
direction has not been visited yet, and otherwise turns right by 60 degrees (so it alternates
turns and stays on one honeycomb). It first runs 5 edges around the central hexagon and then
winds around it ring by ring. A cell is a unit hexagon with center `c`, whose vertices are the
points `c + dvec k`; it is ON after `t` toothpicks when all six vertices are among the first
`t + 1` visited points. `a(n)` is the least `t` such that at least `n` cells are ON. This
reproduces all 40 terms of the entry (including `a(0) = 0`).
-/

namespace OMA.S_oeis_a182617

/-- The six unit directions of the triangular lattice, counterclockwise. -/
def dvec : Fin 6 → ℤ × ℤ := ![(1, 0), (0, 1), (-1, 1), (-1, 0), (0, -1), (1, -1)]

/-- One step of the spiral; the state is (current point, heading, visited points). -/
def step (s : (ℤ × ℤ) × Fin 6 × List (ℤ × ℤ)) : (ℤ × ℤ) × Fin 6 × List (ℤ × ℤ) :=
  let d : Fin 6 := if s.1 + dvec (s.2.1 + 1) ∈ s.2.2 then s.2.1 - 1 else s.2.1 + 1
  (s.1 + dvec d, d, (s.1 + dvec d) :: s.2.2)

/-- The state of the spiral after `t` toothpicks. -/
def walk (t : ℕ) : (ℤ × ℤ) × Fin 6 × List (ℤ × ℤ) :=
  step^[t] ((0, 0), 0, [(0, 0)])

/-- The number of hexagonal cells that are ON after `t` toothpicks. -/
noncomputable def cells (t : ℕ) : ℕ :=
  Set.ncard {c : ℤ × ℤ | ∀ k : Fin 6, c + dvec k ∈ (walk t).2.2}

/-- A182617(n): the number of toothpicks when `n` cells are ON. -/
noncomputable def a (n : ℕ) : ℕ := sInf {t : ℕ | n ≤ cells t}

theorem main :
    ∀ n : ℕ, 0 < n → (a n : ℤ) = 2 * n + ⌈Real.sqrt (12 * n - 3)⌉ := by
  sorry

end OMA.S_oeis_a182617
