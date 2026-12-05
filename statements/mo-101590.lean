import Mathlib

/-!
Source: https://mathoverflow.net/questions/101590
Credit: @joaonevess

The question asks for a proof of the following statement:
> Let $X$ be a stochastic process and let $(\mathcal{F}(t) : t \geq 0)$ be the
> filtration that it generates (unaugmented). Let $T$ be a bounded stopping time.
> Then we have $\mathcal{F}(T) = \sigma(X(T \wedge t) : t \geq 0)$

As in the question's definition of the path space, the process is real-valued.
Time takes values in the nonnegative reals. Each coordinate is Borel measurable
on the sample space. The equality depends only on sigma-algebras, so the type
does not carry a choice of probability law. The natural filtration uses the
coordinate sigma-algebras up to and including the given time, with no augmentation.
Mathlib uses strong measurability in this construction, which follows from
measurability for real-valued functions. The stopping time is finite with a
uniform deterministic bound. Its stopped sigma-algebra is Mathlib's
`IsStoppingTime.measurableSpace`. The supremum of the pullback sigma-algebras
of the stopped coordinates is their generated sigma-algebra.

The posted answer gives an additional path-space closure hypothesis under which
the equality holds. The accompanying counterexample settles the question as
stated. A sample consists of a time in $(1,2)$ and a bit. Stopped coordinates
can distinguish the two bits at only one sample time per coordinate, so the
event that the bit is true is absent from their generated sigma-algebra. The
event belongs to the stopped sigma-algebra because by any deterministic time
the bit is observable on the event that the process has stopped.
-/

open scoped MeasureTheory NNReal

namespace OMA.S_mo_101590

open MeasureTheory

theorem main :
    ∀ (Ω : Type) [MeasurableSpace Ω] (X : ℝ≥0 → Ω → ℝ)
      (hX : ∀ t, Measurable (X t)) (T : Ω → ℝ≥0)
      (hT : IsStoppingTime (Filtration.natural X (fun t => (hX t).stronglyMeasurable))
        (fun ω => (T ω : WithTop ℝ≥0))),
      (∃ b : ℝ≥0, ∀ ω, T ω ≤ b) →
        hT.measurableSpace =
          ⨆ t : ℝ≥0, MeasurableSpace.comap (fun ω => X (min (T ω) t) ω) inferInstance := by
  sorry

end OMA.S_mo_101590
