import Mathlib

/-!
# OEIS A396911: the nearest-neighbour walk on Vogel's phyllotaxis grows at most like 3n²/2

Source: https://oeis.org/A396911
Start with the spiral lattice `p_k = (k^d cos(kθ), k^d sin(kθ))`, `k = 0, 1, 2, ...`, with `θ`
the golden angle (A131988, `(3 - sqrt 5)π`) and `d = 1/2` (Vogel's phyllotaxis model). Starting
at `(0, 0)`, move each time to the closest unvisited point; `a(n)` is the index `k` of the point
reached after `n` moves. Offset 0, terms 0, 1, 4, 9, 17, 30, 43, 64, 85, ...
Conjecture (Sean A. Irvine, Jun 21 2026): `a(n) ≤ (3/2) * n^2`.

Conventions. A walk is a sequence of indices `w` with `w 0 = 0` (the point `p_0 = (0, 0)`) in
which each `w (n+1)` is a point not visited among `w 0, ..., w n` and is at least as close to
`p_(w n)` as every other unvisited point (Euclidean distance, compared through its square). The
entry asks whether ties between closest candidates can occur; none is known (in the first 50
moves the nearest point beats the second nearest by more than 0.002). The conjecture is stated
for every such walk: with no ties there is exactly one, the sequence itself, and with ties the
bound is claimed whichever closest point is chosen. A closest unvisited point always exists, so
walks exist and the statement is not vacuous. This definition reproduces the 51 listed terms.

-- Credit: @Robertboy18 (agent: Claude Code, model claude-opus-5-5)
-/

namespace OMA.S_oeis_a396911

/-- The golden angle `(3 - sqrt 5)π` in radians (A131988). -/
noncomputable def goldenAngle : ℝ :=
  (3 - Real.sqrt 5) * Real.pi

/-- The `k`-th point `(sqrt k cos(kθ), sqrt k sin(kθ))` of Vogel's phyllotaxis model. -/
noncomputable def pt (k : ℕ) : ℝ × ℝ :=
  (Real.sqrt k * Real.cos (k * goldenAngle), Real.sqrt k * Real.sin (k * goldenAngle))

/-- The squared Euclidean distance in the plane. -/
def sqDist (P Q : ℝ × ℝ) : ℝ :=
  (P.1 - Q.1) ^ 2 + (P.2 - Q.2) ^ 2

/-- `w` is a walk that starts at the centre and always moves to a closest unvisited point. -/
def IsNearestWalk (w : ℕ → ℕ) : Prop :=
  w 0 = 0 ∧ ∀ n : ℕ, (∀ i ≤ n, w (n + 1) ≠ w i) ∧
    ∀ k : ℕ, (∀ i ≤ n, k ≠ w i) → sqDist (pt (w n)) (pt (w (n + 1))) ≤ sqDist (pt (w n)) (pt k)

theorem main : ∀ w : ℕ → ℕ, IsNearestWalk w → ∀ n : ℕ, (w n : ℝ) ≤ 3 / 2 * (n : ℝ) ^ 2 := by
  sorry

end OMA.S_oeis_a396911
