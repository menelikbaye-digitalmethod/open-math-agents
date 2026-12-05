import Mathlib

/-!
MathOverflow 182929, "Hlawka inequality for Lorentz quadratic form"
(https://mathoverflow.net/questions/182929).

"Let $q$ be a non-degenerate quadratic form of signature $(1,n-1)$ (it is a hyperbolic polynomial).
Let $K$ be the future cone of $q$. Does $-\sqrt q$ satisfy the Hlawka inequality over $K$ ? In other
words, is is true that
$$\sqrt{q(x+y)}+\sqrt{q(y+z)}+\sqrt{q(z+x)}\ge\sqrt{q(x)}+\sqrt{q(y)}+\sqrt{q(z)}+\sqrt{q(x+y+z)}\quad ?$$"
The asker's later edit: "Eventually, I got the answer, which is positive."

Formalization: by Sylvester's law of inertia every such form is, in suitable coordinates, the
Lorentz form `q (t, v) = t^2 - ‖v‖^2` on `ℝ × ℝ^m` (`m = n - 1` spatial dimensions, with the
Euclidean norm on `EuclideanSpace ℝ (Fin m)`), and its future cone is `K = {(t, v) | ‖v‖ ≤ t}`.
`main` states the displayed inequality for all `x y z ∈ K`, in every dimension.
-/

namespace OMA.S_mo_182929

/-- The Lorentz quadratic form `t² - ‖v‖²` of signature `(1, m)`. -/
noncomputable def q {m : ℕ} (x : ℝ × EuclideanSpace ℝ (Fin m)) : ℝ := x.1 ^ 2 - ‖x.2‖ ^ 2

/-- The (closed) future cone of `q`. -/
def K (m : ℕ) : Set (ℝ × EuclideanSpace ℝ (Fin m)) := {x | ‖x.2‖ ≤ x.1}

theorem main : ∀ (m : ℕ) (x y z : ℝ × EuclideanSpace ℝ (Fin m)), x ∈ K m → y ∈ K m → z ∈ K m →
    Real.sqrt (q (x + y)) + Real.sqrt (q (y + z)) + Real.sqrt (q (z + x)) ≥
      Real.sqrt (q x) + Real.sqrt (q y) + Real.sqrt (q z) + Real.sqrt (q (x + y + z)) := by
  sorry

end OMA.S_mo_182929
