import Mathlib

/-!
# Are all henselian fields algebraic over complete fields?

Source: https://mathoverflow.net/questions/95938
Credit: @xor2k

The post: 'What I mean when I say that K is a henselian field is that there exists a henselian
DVR R, such that K = Frac(R). What I mean when I say that L is a complete field is that there
exists a complete DVR S such that L = Frac(S).'
Question: 'Is it true that for every henselian field K there exists a subfield L ⊂ K such that
L is complete and such that K/L is an algebraic extension?'
The edit of the post repeats that these definitions are meant literally: 'under the definitions
above R does not constitute as a complete field. (This is because R is not the fraction field
of a complete DVR.)' and 'my definition of a henselian field requires it to be the fraction
field of a henselian DVR, not a general henselian ring.'

`main` is the positive claim as asked. It is false; the proof file is a disproof.

Reading choices.
* DVR is Mathlib's `IsDiscreteValuationRing` (a local principal ideal domain that is not a
  field). Henselian is Mathlib's `HenselianLocalRing` (simple roots of monic polynomials in the
  residue field lift). A complete DVR is a DVR `S` that is adically complete with respect to
  its maximal ideal, `IsAdicComplete (IsLocalRing.maximalIdeal S) S` (separated and complete),
  which for a DVR is completeness for its valuation.
* 'K = Frac(R)' is `IsFractionRing R K` for some algebra structure of `R` on `K`, that is, `K`
  is a fraction field of `R` up to isomorphism.
* The subfield `L` is a `Subfield K`; the complete DVR `S` with `L = Frac(S)` is not required
  to be related to the henselian DVR `R` of `K` or to its valuation (the post does not ask for
  that; requiring it would only make the claim stronger on the conclusion side, and the disproof
  refutes the weaker form stated here). The inclusion `L ⊂ K` is not required to be proper
  (`L = K` is allowed, as it must be for complete `K`).
* All fields and rings live in `Type` (universe 0); the counterexample is a countable field.

Disclosure: the offline dump used as source (it ends in April 2024) records no answer to this
question; there was no accepted answer, and later answers were not available. The counterexample
used (the fraction field of the ring of algebraic p-adic integers, which is countable, while a
complete DVR is uncountable) is folklore.
-/

namespace OMA.S_mo_95938

/-- `K` is the fraction field of a henselian discrete valuation ring. -/
def IsHenselianField (K : Type) [Field K] : Prop :=
  ∃ (R : Type) (_ : CommRing R) (_ : IsDomain R) (_ : IsDiscreteValuationRing R)
    (_ : HenselianLocalRing R) (_ : Algebra R K), IsFractionRing R K

/-- `L` is the fraction field of a complete discrete valuation ring. -/
def IsCompleteField (L : Type) [Field L] : Prop :=
  ∃ (S : Type) (_ : CommRing S) (_ : IsDomain S) (_ : IsDiscreteValuationRing S)
    (_ : IsAdicComplete (IsLocalRing.maximalIdeal S) S) (_ : Algebra S L), IsFractionRing S L

theorem main : ∀ (K : Type) [Field K], IsHenselianField K →
    ∃ L : Subfield K, IsCompleteField L ∧ Algebra.IsAlgebraic L K := by
  sorry

end OMA.S_mo_95938
