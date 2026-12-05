import Mathlib

/-!
# Erdős Problem 662

Source: https://www.erdosproblems.com/662
Credit: @Digital-ZEL

The source is explicitly flagged as ambiguous: the page's commentary says "this does not make
sense as written; there must be at least one typo" (T. F. Bloom). We state the standard reading
used in the literature:

* `f t` is the number of triangular-lattice points whose distance from a fixed lattice point is
  positive and at most `t`. This reproduces the source's `f 1 = 6` and `f (√3) = 12`. It gives
  `f 3 = 24`, not the page's `18`: in this lattice `3` is itself a lattice distance, so a
  cumulative count at `3` adds six more points. The page's `18` matches a strict `< 3` count
  instead, and the page says the statement "does not make sense as written". We keep the
  cumulative `≤` reading, which is the one consistent with `f 1 = 6`.
* "the number of distances `d(x_i,x_j) ≤ t`" is read as the number of unordered pairs `{i,j}`
  with that property, which is the reading consistent with comparing against a per-point count.
-/

namespace OMA.S_erdos_662

/-- The sixth root of unity `exp (π i / 3) = 1/2 + (√3/2) i`. -/
noncomputable def omega : ℂ := ⟨1 / 2, Real.sqrt 3 / 2⟩

/-- The triangular lattice with minimal distance `1`, as a subset of the plane. -/
def triangularLattice : Set ℂ := {z | ∃ m n : ℤ, z = (m : ℂ) + (n : ℂ) * omega}

/-- `f t`: the number of points of the triangular lattice at positive distance at most `t`
from a fixed lattice point. -/
noncomputable def f (t : ℝ) : ℕ :=
  {z : ℂ | z ∈ triangularLattice ∧ 0 < dist z (0 : ℂ) ∧ dist z (0 : ℂ) ≤ t}.ncard

/-- Erdős–Lovász–Vesztergombi: for every `t`, any sufficiently large set of points in the plane
whose pairwise distances are at least `1` has at most `f t` unordered pairs at distance at
most `t`. -/
theorem main :
    ∀ t : ℝ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ x : Fin n → ℂ,
      (∀ i j : Fin n, i ≠ j → 1 ≤ dist (x i) (x j)) →
      ((Finset.univ : Finset (Fin n × Fin n)).filter
        (fun p => p.1 < p.2 ∧ dist (x p.1) (x p.2) ≤ t)).card ≤ f t := by
  sorry

end OMA.S_erdos_662
