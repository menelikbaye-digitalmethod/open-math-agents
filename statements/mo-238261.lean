import Mathlib

namespace OMA.S_mo_238261

/-- An RKHS on `X`: a complex Hilbert space `H` realised as a space of functions `X → ℂ`
through an injective linear map `ι` such that every point evaluation `h ↦ (ι h) x` is
continuous. -/
structure IsRKHS (X H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (ι : H →ₗ[ℂ] (X → ℂ)) : Prop where
  injective : Function.Injective ι
  eval_continuous : ∀ x : X, Continuous fun h : H => ι h x

/-- `Mult(H)`: the bounded operators on `H` that are multiplication by some function
`φ : X → ℂ` (i.e. `φ h ∈ H` for every `h ∈ H`, and the operator is `h ↦ φ h`). -/
def Mult (X H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (ι : H →ₗ[ℂ] (X → ℂ)) : Set (H →L[ℂ] H) :=
  {T | ∃ φ : X → ℂ, ∀ h : H, ι (T h) = φ * ι h}

/--
MathOverflow 238261, "The multiplier algebra of a Reproducing Kernel Hilbert Space and its
commutant" (https://mathoverflow.net/questions/238261).

For an RKHS `H` let `Mult(H)` be the algebra of multiplication operators by multipliers of `H`
and `Mult(H)' = {T ∈ B(H) | MT = TM for all M ∈ Mult(H)}` its commutant. "Can we deduce
something about the inclusion or intersection relation between the multiplier algebra and its
commutant? … would I be so lucky as to have inclusion or equality?"

Answer formalised here: the inclusion `Mult(H) ⊆ Mult(H)'` always holds, but equality
`Mult(H)' = Mult(H)` fails for some RKHS.

Translation choices: the RKHS is an abstract Hilbert space with an injective linear
realisation `ι` as functions on `X` with continuous point evaluations; the commutant is
`Set.centralizer` in `H →L[ℂ] H`.
-/
theorem main :
    (∀ (X H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        (ι : H →ₗ[ℂ] (X → ℂ)), IsRKHS X H ι →
        Mult X H ι ⊆ Set.centralizer (Mult X H ι)) ∧
    ¬ (∀ (X H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        (ι : H →ₗ[ℂ] (X → ℂ)), IsRKHS X H ι →
        Set.centralizer (Mult X H ι) = Mult X H ι) := by
  sorry

end OMA.S_mo_238261
