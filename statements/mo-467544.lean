import Mathlib

/-!
# MathOverflow 467544: inscribing a regular m-gon in a regular n-gon with coprime m, n

Source: https://mathoverflow.net/questions/467544
Credit: Sudharsan Rajendiran

A polygon `P` is inscribed in a polygon `Q` if `P` is contained in `Q` (interior and boundary) and every
vertex of `P` lies on an edge of `Q`. A regular `m`-gon can be inscribed in a regular `n`-gon when
`m ∣ 2n` and when `m ∈ {3, 4}`. The question (also problem P220 of The Playground, Math Horizons 2008)
asks whether a regular `m`-gon with `m > 4` can ever be inscribed in a regular `n`-gon with
`gcd(m, n) = 1`; the asker expects not, and the answer proves impossibility for all sufficiently
large coprime `m`, `n` via sums of roots of unity. We state the expected negative answer for all
coprime `m > 4` and `n ≥ 3`.

Conventions: the plane is `ℂ`. A regular `k`-gon has vertices `c + w * exp(2πi j / k)` for
`j = 0, …, k-1`, with centre `c` and `w ≠ 0` (any size, position and rotation); the polygon is the
convex hull of its vertices. Since `P ⊆ Q` and `Q` is convex, a vertex of `P` lies on an edge of `Q`
exactly when it lies on the frontier of `Q`.
-/

namespace OMA.S_mo_467544

/-- The `j`-th vertex of the regular `k`-gon with centre `c` and first vertex `c + w`. -/
noncomputable def vertex (k : ℕ) (c w : ℂ) (j : ℕ) : ℂ :=
  c + w * Complex.exp (2 * Real.pi * Complex.I * j / k)

/-- The closed regular `k`-gon (convex hull of its vertices). -/
noncomputable def polygon (k : ℕ) (c w : ℂ) : Set ℂ :=
  convexHull ℝ (Set.range fun j : Fin k => vertex k c w j)

theorem main :
    ∀ m n : ℕ, 4 < m → 3 ≤ n → Nat.Coprime m n →
      ¬ ∃ c w c' w' : ℂ, w ≠ 0 ∧ w' ≠ 0 ∧
        polygon m c' w' ⊆ polygon n c w ∧
        ∀ j : Fin m, vertex m c' w' j ∈ frontier (polygon n c w) := by
  sorry

end OMA.S_mo_467544
