import Mathlib

/-!
# Prove the equicontinuity of a maximizing sequence

Source: https://mathoverflow.net/questions/347808

The question lets `X` be a compact subset of `ℝ`, `c` a bounded continuous function on `X^4`, and
`μ`, `ν` probability measures on `X^2`. It considers the supremum `K(c)` of
`∫ f dμ + ∫ g dν + ∫ h(x_2, x_3) d(μ ⊗ ν)` over the bounded continuous `f`, `g`, `h` on `X^2` with
`f(x_1, x_2) + g(x_3, x_4) + h(x_2, x_3) ≤ c(x_1, x_2, x_3, x_4)`, and says:
Now I want to show there exists a triple `(f_0, g_0, h_0)` such that the supreme `K(c)` can be
obtained at it.

The answer stated here is no: for some `X`, `c`, `μ`, `ν` the supremum is not attained, so the
existence the asker wants to show is false in the generality asked.

Left out: the closing request for a method to show that a maximizing sequence is equicontinuous
(for the Arzela-Ascoli argument the asker had in mind), or to prove the existence directly.

Reading. `X` is compact, so the bounded continuous functions on `X^2` and `X^4` are the continuous
ones. The measures are measures on the Borel sets of `X^2`. The supremum is attained at a triple
when the triple satisfies the constraint and its value is at least the value of every triple that
satisfies the constraint.

The question had no accepted answer when read (2026-11-29 UTC); it had no answer post. The
answer and the proof here are this submission's own, not taken from the source.

Credit: @Aryan-Poonacha
-/

namespace OMA.S_mo_347808

open MeasureTheory

/-- The constraint (3) of the question on a triple `f`, `g`, `h`. -/
def feasible {X : Set ℝ} (c : C((X × X) × (X × X), ℝ)) (f g h : C(X × X, ℝ)) : Prop :=
  ∀ p q : X × X, f p + g q + h (p.2, q.1) ≤ c (p, q)

/-- The quantity whose supremum over the feasible triples is `K(c)`. -/
noncomputable def payoff {X : Set ℝ} (μ ν : Measure (X × X)) (f g h : C(X × X, ℝ)) : ℝ :=
  (∫ p, f p ∂μ) + (∫ q, g q ∂ν) + (∫ z : (X × X) × (X × X), h (z.1.2, z.2.1) ∂(μ.prod ν))

theorem main :
    ¬ (∀ (X : Set ℝ), IsCompact X →
      ∀ (c : C((X × X) × (X × X), ℝ)) (μ ν : Measure (X × X))
        [IsProbabilityMeasure μ] [IsProbabilityMeasure ν],
        ∃ f g h : C(X × X, ℝ), feasible c f g h ∧
          ∀ f' g' h' : C(X × X, ℝ), feasible c f' g' h' →
            payoff μ ν f' g' h' ≤ payoff μ ν f g h) := by
  sorry

end OMA.S_mo_347808
