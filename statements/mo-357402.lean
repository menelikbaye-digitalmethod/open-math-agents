import Mathlib

/-!
# Bounds on the second derivative of a natural cubic spline in terms of the data

Source: https://mathoverflow.net/questions/357402 (ducks-and-cheese, 13 April 2020).

Given `n ≥ 3` strictly increasing knots `x_0 < x_1 < ... < x_{n-1}` and data values
`v_0, ..., v_{n-1}`, let `f` be a natural cubic spline interpolating `f (x_i) = v_i` on
`[x_0, x_{n-1}]` (that is, `f` is `C^2` on `[x_0, x_{n-1}]`, restricts to a polynomial of
degree at most `3` on each knot interval `[x_i, x_{i+1}]`, and satisfies the natural boundary
conditions `f''(x_0) = f''(x_{n-1}) = 0` via `iteratedDerivWithin`).

We state the explicit uniform bound on `‖f''‖_∞` over `[x_0, x_{n-1}]`:
`|f''(t)| ≤ 6 * max_{0 ≤ j < n - 2} |((v_{j+2} - v_{j+1})/(x_{j+2} - x_{j+1}) - (v_{j+1} - v_j)/(x_{j+1} - x_j))| / (x_{j+2} - x_j)`.
The case `n = 2` is omitted because a natural cubic spline on two knots is affine (`f'' = 0`).
-/

namespace OMA.S_mo_357402

theorem main :
    ∀ (n : ℕ) (hn : 3 ≤ n)
      (x v : Fin n → ℝ) (_hx : StrictMono x) (f : ℝ → ℝ),
      (∀ i : Fin n, f (x i) = v i) →
      ContDiffOn ℝ 2 f (Set.Icc (x ⟨0, by omega⟩) (x ⟨n - 1, by omega⟩)) →
      (∀ (i : ℕ) (hi : i + 1 < n),
        ∃ P : Polynomial ℝ, P.natDegree ≤ 3 ∧
          ∀ t ∈ Set.Icc (x ⟨i, by omega⟩) (x ⟨i + 1, hi⟩), f t = P.eval t) →
      iteratedDerivWithin 2 f (Set.Icc (x ⟨0, by omega⟩) (x ⟨n - 1, by omega⟩))
        (x ⟨0, by omega⟩) = 0 →
      iteratedDerivWithin 2 f (Set.Icc (x ⟨0, by omega⟩) (x ⟨n - 1, by omega⟩))
        (x ⟨n - 1, by omega⟩) = 0 →
      ∀ t ∈ Set.Icc (x ⟨0, by omega⟩) (x ⟨n - 1, by omega⟩),
        |iteratedDerivWithin 2 f (Set.Icc (x ⟨0, by omega⟩) (x ⟨n - 1, by omega⟩)) t| ≤
          6 * (Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ fun j : Fin (n - 2) =>
            |(v ⟨j.1 + 2, by omega⟩ - v ⟨j.1 + 1, by omega⟩) /
                (x ⟨j.1 + 2, by omega⟩ - x ⟨j.1 + 1, by omega⟩) -
              (v ⟨j.1 + 1, by omega⟩ - v ⟨j.1, by omega⟩) /
                (x ⟨j.1 + 1, by omega⟩ - x ⟨j.1, by omega⟩)| /
              (x ⟨j.1 + 2, by omega⟩ - x ⟨j.1, by omega⟩)) := by
  sorry

end OMA.S_mo_357402
