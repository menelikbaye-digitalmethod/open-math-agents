import Mathlib

/-!
# Ideal convergence preserves the Korovkin norm inequality

M. del Carmen Listán-García and María Pilar Romero de la Rosa,
*Korovkin-type approximation results through summability methods in the Applied Science*,
Theorem 3.1.
https://arxiv.org/abs/2307.02515

If three sequences converge along a proper ideal, a fourth sequence whose norm error
is bounded by a fixed multiple of the sum of their norm errors also converges along
that ideal. The normed additive group formulation covers both supremum-norm spaces
in the theorem.
-/

namespace OMA.S_arxiv_2307_02515

def IdealConverges {X : Type*} [NormedAddCommGroup X]
    (I : Order.Ideal (Set ℕ)) (u : ℕ → X) (a : X) : Prop :=
  ∀ ε > (0 : ℝ), {n | ε < ‖u n - a‖} ∈ I

theorem main : ∀ {X : Type*} [NormedAddCommGroup X]
    (I : Order.Ideal (Set ℕ)), I.IsProper →
    ∀ (w x y z : ℕ → X) (w₀ x₀ y₀ z₀ : X) (C : ℝ), 0 < C →
    (∀ n, ‖w n - w₀‖ ≤ C * (‖x n - x₀‖ + ‖y n - y₀‖ + ‖z n - z₀‖)) →
    IdealConverges I x x₀ → IdealConverges I y y₀ → IdealConverges I z z₀ →
    IdealConverges I w w₀ := by
  sorry

end OMA.S_arxiv_2307_02515
