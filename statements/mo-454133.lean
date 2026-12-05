import Mathlib

/-!
# Divide Euclidean space by surfaces

Source: https://mathoverflow.net/questions/454133
Credit: @HaZeLnU7

The question recalls that `n` hyperplanes divide `ℝ^k` into at most
`1 + n + C(n,2) + ⋯ + C(n,k)` regions, and asks for a similar bound for `n` hypersurfaces
defined by polynomials of degree `d` (not necessarily homogeneous), or of several degrees.

Such a bound is Warren's theorem (H. E. Warren, "Lower bounds for approximation by nonlinear
manifolds", Trans. Amer. Math. Soc. 133 (1968), 167–178, Theorem 3): if `f₁, …, fₙ` are real
polynomials in `k` variables, each of degree at most `d`, and `n ≥ k`, then the complement
`ℝ^k \ (Z(f₁) ∪ ⋯ ∪ Z(fₙ))` has at most `(4 e d n / k)^k` connected components.
`main` states exactly this. For several degrees `d₁, …, dₙ` it applies with `d = max dᵢ`.

Formalization notes:
* `ℝ^k` is `Fin k → ℝ` with the product topology, which is the Euclidean topology.
* The polynomials are `f : Fin n → MvPolynomial (Fin k) ℝ`; "degree at most `d`" is
  `(f i).totalDegree ≤ d`. A zero polynomial is allowed (then the complement is empty).
* `Regions f` is the open set where no `fᵢ` vanishes, as a subtype; its regions are the
  elements of `ConnectedComponents (Regions f)`. `main` asserts that there are finitely many
  and bounds their number.
* `1 ≤ d` is needed: for nonzero constant polynomials the complement is all of `ℝ^k`, one
  region, while `(4 e · 0 · n / k)^k = 0`. Warren's theorem assumes `n ≥ k`; `1 ≤ k` avoids
  the empty space of directions.
* The MathOverflow answer gives a sharper bound by a generating function; Warren's theorem is
  the classical, citable answer and already has the optimal order `n^k` for fixed `d`, `k`.
-/

namespace OMA.S_mo_454133

/-- The points of `ℝ^k` where none of the polynomials `f i` vanishes. -/
def Regions {k n : ℕ} (f : Fin n → MvPolynomial (Fin k) ℝ) : Type :=
  {x : Fin k → ℝ // ∀ i, MvPolynomial.eval x (f i) ≠ 0}

instance {k n : ℕ} (f : Fin n → MvPolynomial (Fin k) ℝ) : TopologicalSpace (Regions f) :=
  inferInstanceAs (TopologicalSpace {x : Fin k → ℝ // ∀ i, MvPolynomial.eval x (f i) ≠ 0})

/-- Warren's theorem: `n ≥ k` real polynomials of degree at most `d ≥ 1` in `k` variables
cut `ℝ^k` into finitely many, and at most `(4 e d n / k)^k`, connected regions. -/
theorem main : ∀ (k n d : ℕ) (f : Fin n → MvPolynomial (Fin k) ℝ),
    1 ≤ k → k ≤ n → 1 ≤ d → (∀ i, (f i).totalDegree ≤ d) →
      Finite (ConnectedComponents (Regions f)) ∧
        (Nat.card (ConnectedComponents (Regions f)) : ℝ) ≤
          (4 * Real.exp 1 * d * n / k) ^ k := by
  sorry

end OMA.S_mo_454133
