import Mathlib

/-!
# Dilated lattice polygons are self-avoiding and admit no shortening BFACF move

Source: https://arxiv.org/abs/2605.25322, Proposition 4.12 (Makoto Ozawa, "Merge Trees of
Length-Filtered Lattice Knot Spaces")

Let P be a polygon in the simple cubic lattice and m ≥ 2. Dilating P by the factor m and
subdividing into unit edges gives a lattice polygon P(m) of length m · ℓ(P) which is immediately
nonshortenable, that is, it admits no BFACF move of length change −2.

Modelling notes. A polygon of length n is given by its cyclic sequence of steps s 0, …, s (n − 1)
(only the values s i with i < n matter), each a signed unit coordinate vector of ℤ³; its vertices
are the partial sums, the walk closes up, and the n vertices are pairwise distinct. A simple closed
curve has n ≥ 4, which is part of `IsPolygon`. The dilation P(m) repeats every step m times, so
its vertices are m p_j + r s_j with 0 ≤ r < m. A shortening BFACF move replaces three consecutive
sides of a unit plaquette by the fourth side, so it applies exactly at a cyclic index where the
direction word reads a, b, −a with a perpendicular to b; `HasShorteningMove` says such an index
exists (for a polygon of length more than 4 the result of that replacement is always
self-avoiding, so no further legality condition is needed). The theorem states both that P(m) is
again a self-avoiding closed polygon, of length m · n, and that it has no such index.

Dropped: the paper also says that P(m) has the same knot type as P. Knot type is not available
in Mathlib, so that clause is not stated. The final remark of the proposition (such lengths are
unbounded) is the immediate consequence obtained by letting m grow. This is a proved result of the
paper, not one of its open questions.
-/

namespace OMA.S_arxiv_2605_25322

/-- A unit step of the simple cubic lattice: plus or minus a coordinate vector. -/
def IsUnitStep (v : Fin 3 → ℤ) : Prop :=
  ∃ j : Fin 3, v = Pi.single j 1 ∨ v = -Pi.single j 1

/-- The `i`-th vertex of the walk with steps `s`, starting at the origin. -/
def vertex (s : ℕ → Fin 3 → ℤ) (i : ℕ) : Fin 3 → ℤ :=
  ∑ j ∈ Finset.range i, s j

/-- The steps `s 0, …, s (n - 1)` form a self-avoiding closed lattice polygon of length `n`. -/
def IsPolygon (n : ℕ) (s : ℕ → Fin 3 → ℤ) : Prop :=
  4 ≤ n ∧ (∀ i < n, IsUnitStep (s i)) ∧ vertex s n = 0 ∧
    ∀ i < n, ∀ j < n, vertex s i = vertex s j → i = j

/-- The step sequence of the `m`-fold dilation: every step is repeated `m` times. -/
def dilate (m : ℕ) (s : ℕ → Fin 3 → ℤ) : ℕ → Fin 3 → ℤ :=
  fun i => s (i / m)

/-- Some three cyclically consecutive steps of the length `N` polygon `t` read `a, b, -a` with
`a` perpendicular to `b`: three sides of a unit plaquette, where a shortening BFACF move applies. -/
def HasShorteningMove (N : ℕ) (t : ℕ → Fin 3 → ℤ) : Prop :=
  ∃ i < N, t ((i + 2) % N) = -t i ∧ ∑ c : Fin 3, t i c * t ((i + 1) % N) c = 0

theorem main : ∀ (n m : ℕ) (s : ℕ → Fin 3 → ℤ), 2 ≤ m → IsPolygon n s →
    IsPolygon (m * n) (dilate m s) ∧ ¬ HasShorteningMove (m * n) (dilate m s) := by
  sorry

end OMA.S_arxiv_2605_25322
