import Mathlib

/-!
# Chain recurrent points of a gradient-like system

Source: https://mathoverflow.net/questions/389353
Credit: @Aryan-Poonacha

The question: X is a compact metric space, f : X -> X a homeomorphism and V : X -> R a Lyapunov
function for (X, f), that is, V is continuous and V(f(x)) < V(x) for every x that is not a fixed
point. V(Fix(f)) is finite. A sequence x_0, ..., x_(n+1) is an epsilon-pseudoorbit when
d(f(x_i), x_(i+1)) < epsilon for i = 0, ..., n. The setup: z is not a fixed point, and N is such
that all V(f^k(z)) with k >= N lie in one of the open intervals into which V(Fix(f)) cuts the
line. For each c outside V(Fix(f)) a number delta_c > 0 is given with: V(x) < c + delta_c implies
V(f(x)) < c. Put x = f^N(z), a = V(f(x)), b = V(x), delta = min(delta_a, delta_b, (b - a)/2), and
let epsilon > 0 be such that d(x_1, x_2) < epsilon implies |V(x_1) - V(x_2)| < delta.
The ask stated here, quoted: `We want to prove that there's no $\epsilon$‐pseudoorbit from $x$ to
$x$.`
Answer stated here: the claim is true. `main` is the claim, with the setup above as hypotheses.
Asks left out: none.

The question had no accepted answer (and no answer at all) when read on 2026-11-29 UTC. The answer
and the proof in this submission are its own; they are not taken from the source.

Reading choices:
* `All V(f^k(z)) with k >= N lie in one of the open intervals` is stated as: no value of
  V(Fix(f)) lies in the closed interval between V(f^N(z)) and V(f^k(z)), for every k >= N.
* delta_c is a function `r` of c with the stated property for every c outside V(Fix(f)).
* A pseudoorbit from x to x is a sequence y_0 = x, ..., y_(n+1) = x with n >= 0, as in the
  question's definition.
-/

namespace OMA.S_mo_389353

universe u

theorem main : ∀ (X : Type u) [MetricSpace X] [CompactSpace X] (f : X ≃ₜ X) (V : X → ℝ),
    Continuous V → (∀ p : X, f p ≠ p → V (f p) < V p) → (V '' {p : X | f p = p}).Finite →
    ∀ z : X, f z ≠ z → ∀ N : ℕ,
      (∀ k : ℕ, N ≤ k → ∀ c ∈ V '' {p : X | f p = p},
        c ∉ Set.uIcc (V (f^[N] z)) (V (f^[k] z))) →
      ∀ r : ℝ → ℝ,
        (∀ c : ℝ, c ∉ V '' {p : X | f p = p} →
          0 < r c ∧ ∀ p : X, V p < c + r c → V (f p) < c) →
        ∀ ε : ℝ, 0 < ε →
          (∀ u v : X, dist u v < ε → |V u - V v| <
            min (min (r (V (f (f^[N] z)))) (r (V (f^[N] z))))
              ((V (f^[N] z) - V (f (f^[N] z))) / 2)) →
          ¬ ∃ (n : ℕ) (y : ℕ → X), y 0 = f^[N] z ∧ y (n + 1) = f^[N] z ∧
            ∀ i : ℕ, i ≤ n → dist (f (y i)) (y (i + 1)) < ε := by
  sorry

end OMA.S_mo_389353
