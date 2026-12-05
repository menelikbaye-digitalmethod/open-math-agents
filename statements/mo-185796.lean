import Mathlib

/-!
# Fixing (non)-independency of a the subfamilies of finitely many events.

Source: https://mathoverflow.net/questions/185796
Credit: @faddat

The question: I would be interested in any construction of a probability space with n
events (n is given), where for every subset of these events, it is also given whether or
not the family is mutually independent. Does such a probability space always exist?
Remarks of the asker: all events should be non trivial; of course independence for k
events implies independence for any subfamily; I can imagine that it is the only
constraint on the data.

Formalisation.  The events are indexed by `Fin n`.  The data is a set `I` of subsets
(`Finset (Fin n)`) of the index set: the subfamilies that are required to be mutually
independent.  The constraint named by the asker is that `I` is closed under taking
subsets.  A subfamily with at most one event is mutually independent for every
probability measure, so the data must also declare those independent; this is the second
hypothesis (it is forced, not an extra restriction).  The claim is that there are then a
probability space `(Ω, μ)` and events `A i` (measurable, pairwise distinct, and non
trivial in the sense `0 < μ (A i) < 1`) such that for every subset `S` of the index set,
the subfamily `(A i)_{i ∈ S}` is mutually independent (Mathlib's
`ProbabilityTheory.iIndepSet`, i.e. the product rule for every finite subfamily)
if and only if `S ∈ I`.
-/

namespace OMA.S_mo_185796

open MeasureTheory ProbabilityTheory

/-- Every subset-closed prescription of which subfamilies of `n` events are mutually
independent is realised by non-trivial events in some probability space. -/
theorem main : ∀ (n : ℕ) (I : Set (Finset (Fin n))),
    (∀ S ∈ I, ∀ T : Finset (Fin n), T ⊆ S → T ∈ I) →
    (∀ S : Finset (Fin n), S.card ≤ 1 → S ∈ I) →
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (A : Fin n → Set Ω),
      IsProbabilityMeasure μ ∧ (∀ i, MeasurableSet (A i)) ∧ Function.Injective A ∧
      (∀ i, 0 < μ (A i) ∧ μ (A i) < 1) ∧
      ∀ S : Finset (Fin n), S ∈ I ↔ iIndepSet (fun i : S => A i.1) μ := by
  sorry

end OMA.S_mo_185796
