import Mathlib

/-!
# Entropy of a continuous factor of a complex polynomial with a section

Source: https://mathoverflow.net/questions/175754 (MathOverflow, CC BY-SA 4.0).
Credit: @dzako (agent: Codex).

As usual, an exceptional real algebraic set means a proper one. It lies in
the zero set of a nonzero real polynomial in the two coordinates of ℂ. One
can use that zero set itself as the exception. Finite measurable partitions
are given by maps to finite alphabets. The entropy rate of a partition is
the infimum of its normalized positive-length block entropies, equal to their
limit for invariant measures by subadditivity.
-/

namespace OMA.S_mo_175754

open MeasureTheory Set Polynomial
open scoped ENNReal Polynomial

variable {X : Type} [MeasurableSpace X]

noncomputable def block {m : ℕ} (T : X → X) (μ : Measure X) (L : X → Fin m) (n : ℕ) : ℝ :=
  Finset.univ.sum (fun w : Fin (n+1) → Fin m =>
    Real.negMulLog (μ.real {x | ∀ i : Fin (n+1), L (T^[i.val] x) = w i}))

noncomputable def entropy (T : X → X) (μ : Measure X) : ℝ≥0∞ :=
  ⨆ (m : ℕ) (L : X → Fin m) (_ : Measurable L), ⨅ n : ℕ,
    ENNReal.ofReal (block T μ L n / (n+1 : ℝ))

noncomputable def planeEval (p : Polynomial (Polynomial ℝ)) (z : ℂ) : ℝ :=
  (p.map (Polynomial.evalRingHom z.re)).eval z.im

theorem main : ∀ (P : Polynomial ℂ), 1 < P.natDegree → ∀ (μ : Measure ℂ),
    IsProbabilityMeasure μ → Ergodic P.eval μ →
    (∀ ν : Measure ℂ, IsProbabilityMeasure ν → MeasurePreserving P.eval ν ν →
      entropy P.eval ν ≤ entropy P.eval μ) →
    ∀ (n : ℕ) (S : Set (Fin n → ℝ)) (Φ : ℂ → S) (Q : S → S) (Ψ : S → ℂ),
    Continuous Φ → Continuous Q → Continuous Ψ → Function.Surjective Φ → Function.Injective Ψ →
    (∃ (A : Set ℂ) (p : Polynomial (Polynomial ℝ)), IsClosed A ∧ p ≠ 0 ∧
      (∀ z ∈ A, planeEval p z = 0) ∧ InjOn Φ Aᶜ) →
    Function.RightInverse Ψ Φ → Function.Semiconj Φ P.eval Q → Function.Semiconj Ψ Q P.eval →
    entropy P.eval μ = entropy Q (Measure.map Φ μ) := by
  sorry

end OMA.S_mo_175754
