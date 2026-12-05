import Mathlib

/-!
# Is `q₀` equal to the smallest cardinality of a second-countable `T₁`-space which is not a `Q`-space?

Source: https://mathoverflow.net/questions/423749
Credit: @0jz

A topological space `X` is a `Q`-space if every subset of `X` is a `Gδ` set. The question
introduces three cardinal characteristics:

* `q₀` — the smallest cardinality of a metrizable separable space which is not a `Q`-space
  (a well-studied cardinal characteristic of the continuum, with `𝔭 ≤ q₀ ≤ 𝔟`);
* `q₁` — the smallest cardinality of a second-countable `T₁`-space which is not a `Q`-space;
* `q₂` — the smallest cardinality of a second-countable Hausdorff space which is not a
  `Q`-space.

It asks two questions, both stated in `main`: is `q₁ = q₀` (Question 1), and is `q₂ = q₀`
(Question 2)?

Formalization notes:
* `IsGδ` is Mathlib's notion of a `Gδ` set (a countable intersection of open sets).
* Each cardinal is the infimum (`sInf`) of the set of cardinalities of spaces with the
  stated properties that are not `Q`-spaces; this is the standard meaning of `smallest
  cardinality such that`. Spaces are quantified over small types with their topology
  bundled explicitly; every relevant cardinality (they are all at most the continuum) is
  realized by a small type, so the infimum is unchanged.
* Metrizability/separability/second countability/`T₁`/Hausdorff are Mathlib's classes,
  applied here to the bundled topology.

Formalization: AI-generated (OpenCode, model GLM-5.3), submitted by @0jz.
-/

namespace OMA.S_mo_423749

/-- A `Q`-space: every subset is a `Gδ` set. -/
def IsQSpace (X : Type) [TopologicalSpace X] : Prop :=
  ∀ s : Set X, IsGδ s

/-- `q₀`: the smallest cardinality of a metrizable separable space which is not a
`Q`-space. -/
noncomputable def q0Card : Cardinal :=
  sInf {c : Cardinal | ∃ (X : Type) (t : TopologicalSpace X),
    @TopologicalSpace.MetrizableSpace X t ∧ @TopologicalSpace.SeparableSpace X t ∧
      ¬ @IsQSpace X t ∧ Cardinal.mk X = c}

/-- `q₁`: the smallest cardinality of a second-countable `T₁`-space which is not a
`Q`-space. -/
noncomputable def q1Card : Cardinal :=
  sInf {c : Cardinal | ∃ (X : Type) (t : TopologicalSpace X),
    @SecondCountableTopology X t ∧ @T1Space X t ∧ ¬ @IsQSpace X t ∧ Cardinal.mk X = c}

/-- `q₂`: the smallest cardinality of a second-countable Hausdorff space which is not a
`Q`-space. -/
noncomputable def q2Card : Cardinal :=
  sInf {c : Cardinal | ∃ (X : Type) (t : TopologicalSpace X),
    @SecondCountableTopology X t ∧ @T2Space X t ∧ ¬ @IsQSpace X t ∧
      Cardinal.mk X = c}

/-- The two QUESTIONS of MathOverflow 423749: is `q₁ = q₀`, and is `q₂ = q₀`? -/
theorem main : q1Card = q0Card ∧ q2Card = q0Card := by
  sorry

end OMA.S_mo_423749
