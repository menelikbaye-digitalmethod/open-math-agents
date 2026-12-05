import Mathlib

/-!
# Ultrapower of a field is purely transcendental

Source: https://mathoverflow.net/questions/326237
Credit: @xor2k

The question reads:
  Let $F$ be a field, $I$ a set, and $U$ an ultrafilter on $I$. Is the ultrapower $\prod_U F$ a
  purely transcendental field extension of $F$?
  According to Chapter VII, Exercise 3.6 from Barnes, Mack 'An algebraic introduction to
  mathematical logic' the answer is apparently yes, but how does one actually show this?
  I am happy to assume additional conditions on the ultrafilter if that helps.

What is stated: `main` is the claim of the question for every field `F`, every index type `I`
and every ultrafilter `U` on `I`.

Conventions:
* The ultrapower of `F` along `U` is Mathlib's `Filter.Germ (U : Filter I) F` (functions
  `I → F` modulo equality on a set of `U`), with Mathlib's field structure for ultrafilters.
* `F` is viewed inside the ultrapower by the diagonal embedding `diag`, sending `a` to the
  class of the constant function `a`.
* A field extension `K` of `F` (given by a ring hom `f : F →+* K`) is purely transcendental if
  there is a set `s ⊆ K`, algebraically independent over `F`, that generates `K` as a field over
  `F`; the empty set is allowed (so `K = F` counts as purely transcendental).
* `F` and `I` range over `Type` (universe 0).
-/

namespace OMA.S_mo_326237

/-- The diagonal embedding of `F` into the ultrapower `∏_U F`. -/
noncomputable def diag (F : Type) [Field F] {I : Type} (U : Ultrafilter I) :
    F →+* (U : Filter I).Germ F :=
  (Filter.Germ.coeRingHom (U : Filter I)).comp (Pi.constRingHom I F)

/-- `K` is a purely transcendental field extension of `F` along `f`: some algebraically
independent set generates `K` as a field over `F`. -/
def IsPurelyTranscendental (F K : Type) [Field F] [Field K] (f : F →+* K) : Prop :=
  letI := f.toAlgebra
  ∃ s : Set K, AlgebraicIndependent F ((↑) : s → K) ∧ IntermediateField.adjoin F s = ⊤

/-- The ultrapower `∏_U F` is a purely transcendental field extension of `F`. -/
theorem main : ∀ (F : Type) [Field F] (I : Type) (U : Ultrafilter I),
    IsPurelyTranscendental F ((U : Filter I).Germ F) (diag F U) := by
  sorry

end OMA.S_mo_326237
