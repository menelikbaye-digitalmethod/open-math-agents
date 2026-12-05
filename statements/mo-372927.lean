import Mathlib

/-!
# MathOverflow 372927: How to define Lebesgue Integrability of functions assuming values in an arbitrary topological vector space over an arbitrary topological field?

Source: https://mathoverflow.net/questions/372927
Credit: @YevhenDiachenko0

The asker proposes a Riemann-style integral and asks whether, in the classical case (a measure
space `(X, 𝒴, ν)`, `𝒳` = measurable sets of finite measure, `κ = ℵ₁`, `μ = ν` on `𝒳`), a
nonnegative measurable `f` is Lebesgue integrable iff it is integrable in his new sense (he proved
(2) ⇒ (1), and (1) ⇒ (2) when `ν(X) < ∞`, and asks about the general case).
Conventions, following the post: `Ω` = countable (`|𝒜| < ℵ₁`) families of pairwise disjoint
nonempty sets of `𝒳` whose union is in `𝒳`; `𝒜 ≤ 𝓑` iff every `A ∈ 𝒜` is a union of members of
`𝓑`; a choice function picks `b_B ∈ B`; `s` is an integral of `f` iff for every neighbourhood `U`
of `s` there is `𝒜 ∈ Ω` such that for every `(𝓑, b)` with `𝒜 ≤ 𝓑` the sum
`∑_{B ∈ 𝓑} f(b_B) ν(B)` converges (unconditionally, Mathlib `HasSum`, as in the post's definition
of convergence of sums in a topological group) to some element of `U`. "Lebesgue integrable in
the usual sense" is Mathlib's `Integrable`. The statement asserts the equivalence of (1) and (2).
-/

namespace OMA.S_mo_372927

open MeasureTheory

/-- `𝒳`: measurable sets of finite measure. -/
def FinMeas {X : Type*} [MeasurableSpace X] (ν : Measure X) (A : Set X) : Prop :=
  MeasurableSet A ∧ ν A ≠ ⊤

/-- `Ω`: countable families of pairwise disjoint nonempty sets of `𝒳` whose union is in `𝒳`. -/
def Omega {X : Type*} [MeasurableSpace X] (ν : Measure X) (𝒜 : Set (Set X)) : Prop :=
  𝒜.Countable ∧ (∀ A ∈ 𝒜, FinMeas ν A ∧ A.Nonempty) ∧ 𝒜.PairwiseDisjoint id ∧
    FinMeas ν (⋃₀ 𝒜)

/-- `𝒜 ≤ 𝓑`: every member of `𝒜` is a union of members of `𝓑`. -/
def Refines {X : Type*} (𝒜 𝓑 : Set (Set X)) : Prop :=
  ∀ A ∈ 𝒜, ∃ 𝒞 ⊆ 𝓑, A = ⋃₀ 𝒞

/-- `s` is an integral of `f` in the asker's new sense. -/
def IsNewIntegral {X : Type*} [MeasurableSpace X] (ν : Measure X) (f : X → ℝ) (s : ℝ) : Prop :=
  ∀ U ∈ nhds s, ∃ 𝒜, Omega ν 𝒜 ∧ ∀ 𝓑, Omega ν 𝓑 → Refines 𝒜 𝓑 →
    ∀ b : 𝓑 → X, (∀ B : 𝓑, b B ∈ (B : Set X)) →
      ∃ t ∈ U, HasSum (fun B : 𝓑 => f (b B) * (ν (B : Set X)).toReal) t

theorem main : ∀ (X : Type) [MeasurableSpace X] (ν : Measure X) (f : X → ℝ),
    Measurable f → (∀ x, 0 ≤ f x) → (Integrable f ν ↔ ∃ s, IsNewIntegral ν f s) := by
  sorry

end OMA.S_mo_372927
