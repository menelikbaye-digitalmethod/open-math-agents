import Mathlib

/-! # Equality of weak solutions for inner products inducing equivalent norms
https://mathoverflow.net/questions/427218

Questions 1–2: a sufficient dense-core criterion for a possibly nonlinear
operator. Uniform continuity is required only after pairing into the dual,
not for the operator in the pivot norm. Uniqueness holds even among extensions
continuous only against each fixed test. -/
namespace OMA.S_mo_427218

theorem main : ∀ (V H : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (i : V →L[ℝ] H), Function.Injective i → DenseRange i →
    ∀ (D : Set V), Dense D → ∀ (A : D → H),
    UniformContinuous (fun x : D => (innerSL ℝ (A x)).comp i) →
    ∃! B : V → (V →L[ℝ] ℝ),
      (∀ x : D, ∀ v : V, B x v = inner ℝ (A x) (i v)) ∧
      (∀ v : V, Continuous (fun x : V => B x v)) := by sorry

end OMA.S_mo_427218
