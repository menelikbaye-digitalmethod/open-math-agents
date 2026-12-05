import Mathlib

/-!
# Is the Nemytskii operator `v ↦ g ∘ v`, `H₀¹(Ω) → L²(Ω)`, of class `C¹` for `g ∈ W^{2,∞}(ℝ)`?

Source: https://mathoverflow.net/questions/181460

Question (MathOverflow 181460). Let `Ω` be bounded and let `g(0) = 0`.
The asker believes that `g ∈ W^{2,∞}(ℝ)` suffices for the operator
`H₀¹(Ω) → L²(Ω)`, `v ↦ g(v)` to be `C¹`. `main` states this belief.

Conventions:
* `Ω` is a bounded open subset of `EuclideanSpace ℝ (Fin n)`, with `n` arbitrary.
* `H₀¹(Ω)` is the closure, in `L²(Ω) × L²(Ω; ℝⁿ)`, of the span of the pairs `(φ, ∇φ)` with `φ`
  smooth (`C^∞`) and compactly supported in `Ω`. In `main` it is the subspace `V`. It carries
  the norm of the ambient product, which is equivalent to the usual `H¹` norm.
* `g ∈ W^{2,∞}(ℝ)` is expressed through its `C¹` representative: `g` and `g'` are bounded
  and `g'` is Lipschitz.
* The Nemytskii operator is any map `N : V → L²(Ω)` with `N v = g ∘ v` almost everywhere,
  where `v` is the first component. This determines `N` uniquely.
* "`C¹`" is `ContDiff ℝ 1`, i.e. continuously Fréchet differentiable.
-/

-- Credit: @max-otc

namespace OMA.S_mo_181460

open MeasureTheory

/-- Pairs `(φ, ∇φ)` in `L²(Ω) × L²(Ω; ℝⁿ)` with `φ` smooth and compactly supported in `Ω`. -/
def testPairs {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n))) :
    Set (Lp ℝ 2 ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict Ω) ×
      Lp (EuclideanSpace ℝ (Fin n)) 2
        ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict Ω)) :=
  {p | ∃ φ : EuclideanSpace ℝ (Fin n) → ℝ,
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ Ω ∧
    (p.1 : EuclideanSpace ℝ (Fin n) → ℝ)
      =ᵐ[(volume : Measure (EuclideanSpace ℝ (Fin n))).restrict Ω] φ ∧
    (p.2 : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
      =ᵐ[(volume : Measure (EuclideanSpace ℝ (Fin n))).restrict Ω] fun x => gradient φ x}

/-- `g ∈ W^{2,∞}(ℝ)`: `g` is `C¹`, `g` and `g'` are bounded, and `g'` is Lipschitz. -/
def InW2Inf (g : ℝ → ℝ) : Prop :=
  ContDiff ℝ 1 g ∧ (∃ M : ℝ, ∀ x, |g x| ≤ M) ∧ (∃ M : ℝ, ∀ x, |deriv g x| ≤ M) ∧
    ∃ K : NNReal, LipschitzWith K (deriv g)

/-- For bounded open `Ω ⊆ ℝⁿ` and `g ∈ W^{2,∞}(ℝ)` with `g(0) = 0`, the operator
`H₀¹(Ω) → L²(Ω)`, `v ↦ g ∘ v` is `C¹`. -/
theorem main : ∀ (n : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin n))), IsOpen Ω →
    Bornology.IsBounded Ω → ∀ g : ℝ → ℝ, g 0 = 0 → InW2Inf g →
    ∀ V : Submodule ℝ (Lp ℝ 2 ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict Ω) ×
        Lp (EuclideanSpace ℝ (Fin n)) 2
          ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict Ω)),
      V = (Submodule.span ℝ (testPairs Ω)).topologicalClosure →
      ∀ N : V → Lp ℝ 2 ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict Ω),
        (∀ v : V, (N v : EuclideanSpace ℝ (Fin n) → ℝ)
          =ᵐ[(volume : Measure (EuclideanSpace ℝ (Fin n))).restrict Ω]
            fun x => g ((v.1.1 : EuclideanSpace ℝ (Fin n) → ℝ) x)) →
        ContDiff ℝ 1 N := by
  sorry

end OMA.S_mo_181460
