import Mathlib

/-!
# Boundary behavior of a holomorphic function on D ?

Source: https://mathoverflow.net/questions/71632
Credit: @xor2k

The question (MathOverflow 71632) asks two related questions. Question A reads:
  $D$ = open init disk in the complex plane $C$.
  A.   Let $f: D \to C $ be a holomorphic function. Then is it possible that
  $\forall   q \in S^1$,there exists a sequence $ (x_n) \to q$ such that $f(x_n)\to \infty $  ?

What is stated: the positive answer to Question A only. There is a function `f` holomorphic on
the open unit disc such that for every point `q` of the unit circle there is a sequence `x n`
in the open unit disc with `x n -> q` and `f (x n) -> infinity`.

Question B (whether some boundary point has a neighbourhood `U` with `f` in `L^p(U)`) is a
separate question and is not covered here.

Reading choices:
* `f` is a function `ℂ → ℂ` that is complex differentiable on `Metric.ball 0 1` (this is
  holomorphy on the open unit disc `D`); its values outside `D` play no role.
* `S^1` is the unit circle `‖q‖ = 1`.
* The sequence lies in `D` (it is a sequence of arguments of `f : D → C`) and is indexed by `ℕ`.
* `f (x n) -> infinity` in `ℂ` is read as `‖f (x n)‖ -> +infinity`
  (`Tendsto (fun n => ‖f (x n)‖) atTop atTop`).

Disclosure: answer 71640 on the source page (not accepted) already answers Question A
positively with `f(z) = sum_{n >= 1} z^(2^n)`. The dump of the page ends April 2024; later
answers were not available.
-/

namespace OMA.S_mo_71632

open Filter Topology

/-- Question A, positive form: there is a holomorphic function on the open unit disc that
tends to infinity along some sequence approaching each point of the unit circle. -/
theorem main :
    ∃ f : ℂ → ℂ, DifferentiableOn ℂ f (Metric.ball 0 1) ∧
      ∀ q : ℂ, ‖q‖ = 1 →
        ∃ x : ℕ → ℂ, (∀ n, x n ∈ Metric.ball (0 : ℂ) 1) ∧ Tendsto x atTop (𝓝 q) ∧
          Tendsto (fun n => ‖f (x n)‖) atTop atTop := by
  sorry

end OMA.S_mo_71632
