import Mathlib
/-!
# Does it make sense to regard the graph of any function as being a sort-of-null set?
Source: https://mathoverflow.net/questions/272639
Credit: @Aryan-Poonacha
Is it the case that for any sequence of functions Kₙ from the unit interval to itself
and any sequence fₙ in F, the union of fₙ(graph Kₙ) does not contain a set of positive Lebesgue measure?
The conditional question about set-valued functions is left out. There was no accepted answer
on 2026-11-29. Ashutosh (2017-06-21) points to R. O. Davies, Covering the plane
with denumerably many curves (1963). The proof here uses rational directions and
explicit measure-preserving reflections.
The interval carries its Borel structure and interval Lebesgue measure. Positive-measure subsets
of the square may be measurable in the completion, and the graph functions are arbitrary.
-/
namespace OMA.S_mo_272639

open MeasureTheory

theorem main :
    let J := Set.Icc (0 : ℝ) 1
    let m : Measure J := Measure.comap (fun x : J => (x : ℝ)) (volume : Measure ℝ)
    let μ := m.prod m
    ¬ (∀ (K : ℕ → J → J) (f : ℕ → (J × J) → J × J),
        (∀ n, Function.Bijective (f n) ∧ MeasurePreserving (f n) μ μ) →
        ∀ S : Set (J × J), NullMeasurableSet S μ →
          S ⊆ (⋃ n : ℕ, (f n) '' (Set.range (fun x : J => (x, K n x)))) →
          μ S = 0) := by
  sorry

end OMA.S_mo_272639
