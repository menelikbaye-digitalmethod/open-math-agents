import Mathlib

/-!
# Skorokhod' representation theorem: What is (are) possible filtration(s) on the common probability space?
Source: https://mathoverflow.net/questions/250833

The joint natural filtration on the common representation space. Specialize
`ι` to `Option ℕ`, with `none` the limit process and `some n` the nth process,
`τ` to `[0,T]`, and `E` to `ℝ`. Coordinate measurability is all that is needed:
the construction does not depend on the probability law or on convergence.
It does not assert preservation of martingale properties.
-/
namespace OMA.S_mo_250833

variable {Ω ι τ E : Type*} [MeasurableSpace Ω] [MeasurableSpace E] [Preorder τ]
variable (X : ι → τ → Ω → E)

def observable (t : τ) : Set (Set Ω) :=
  {A | ∃ i u, u ≤ t ∧ ∃ B : Set E, MeasurableSet B ∧ A = (X i u) ⁻¹' B}

def natural (t : τ) : MeasurableSpace Ω :=
  MeasurableSpace.generateFrom (observable X t)

def IsFiltration (F : τ → MeasurableSpace Ω) : Prop :=
  ∀ ⦃s t : τ⦄, s ≤ t → F s ≤ F t

def Adapted (F : τ → MeasurableSpace Ω) : Prop :=
  ∀ i t, @Measurable Ω E (F t) inferInstance (X i t)

/-- The joint natural filtration is an ambient sub-sigma-algebra at each time,
makes all processes adapted, and is minimal among filtrations doing so. -/
theorem main :
    (∀ i t, Measurable (X i t)) →
    ∃ F : τ → MeasurableSpace Ω,
      (∀ t, F t = natural X t) ∧
      (∀ t, F t ≤ ‹MeasurableSpace Ω›) ∧
      IsFiltration F ∧ Adapted X F ∧
      ∀ G : τ → MeasurableSpace Ω, IsFiltration G → Adapted X G →
        ∀ t, F t ≤ G t := by sorry

end OMA.S_mo_250833
