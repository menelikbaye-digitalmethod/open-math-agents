import Mathlib

/-!
# On the number of equilibria balancing Newtonian point masses with a central force

Source: https://arxiv.org/abs/2106.11416
Credit: Sudharsan Rajendiran

For point masses `m i > 0` at positions `z i` in the plane, consider the potential
`F(w) = |w|^2 / 2 + ∑ i, m i / |w - z i|` (equation (1) of arXiv:2106.11416).
Its equilibria (critical points) are the points `w`, different from every `z i`, where
the gradient vanishes, i.e. `w = ∑ i, m i (w - z i) / |w - z i|^3`.
Let `N(n)` be the maximum number of equilibria over the parameters with finitely many
equilibria. The paper proves `5n - 5 ≤ N(n) ≤ 4^(n+2)` and conjectures that `N(n)` grows
linearly in `n` (abstract and Concluding Remarks).

Formalization: the plane is `EuclideanSpace ℝ (Fin 2)`; equilibria are written via the
explicit gradient equation. The (open) upper half of the conjecture is stated: there is a
constant `C` such that every configuration of `n ≥ 1` positive point masses with finitely
many equilibria has at most `C * n` of them (the lower bound `5n - 5` is proved in the paper).
-/

namespace OMA.S_arxiv_2106_11416

/-- The set of equilibria (critical points away from the masses) of
`F(w) = |w|^2 / 2 + ∑ i, m i / |w - z i|`. -/
def equilibria (n : ℕ) (z : Fin n → EuclideanSpace ℝ (Fin 2)) (m : Fin n → ℝ) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  {w | (∀ i, w ≠ z i) ∧ w = ∑ i, (m i / ‖w - z i‖ ^ 3) • (w - z i)}

theorem main :
    ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → ∀ (z : Fin n → EuclideanSpace ℝ (Fin 2)) (m : Fin n → ℝ),
      (∀ i, 0 < m i) → (equilibria n z m).Finite →
        ((equilibria n z m).ncard : ℝ) ≤ C * n := by
  sorry

end OMA.S_arxiv_2106_11416
