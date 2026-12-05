import Mathlib

/-!
# A073008: Decimal expansion of the Traveling Salesman constant.

Source: https://oeis.org/A073008
Credit: @jsnider3

Robert G. Wilson v, Aug 03 2002:
Conjectured to be equal to (4/153)*(1+2*sqrt(2))*sqrt(51).

Conventions:
* Use n+1 independent uniform points in the unit square (area 1), and take
  the expected length of their shortest closed tour divided by √(n+1).
  Its limit is the planar Beardwood-Halton-Hammersley constant.
* Tour length uses ordinary Euclidean distance. Addition of 1 on Fin (n+1)
  wraps back to the starting vertex for the final edge.
* OEIS index 0 is the first digit after the decimal point. The entry
  gives digits of the proposed expression. The known formula for the
  MNPeano point sets motivates the conjecture for uniform random points.
-/

namespace OMA.S_oeis_a073008

open MeasureTheory

abbrev Point := ℝ × ℝ

noncomputable def tourLength {n : ℕ} (p : Fin (n + 1) → Point)
    (order : Equiv.Perm (Fin (n + 1))) : ℝ :=
  ∑ i, Real.sqrt (((p (order i)).1 - (p (order (i + 1))).1) ^ 2 +
    ((p (order i)).2 - (p (order (i + 1))).2) ^ 2)

noncomputable def expectedLength (n : ℕ) : ℝ :=
  let square := Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1
  let law := Measure.pi (fun _ : Fin (n + 1) => (volume : Measure Point).restrict square)
  ∫ p, ⨅ order, tourLength p order ∂law

noncomputable def proposedValue : ℝ := (4 / 153) * (1 + 2 * Real.sqrt 2) * Real.sqrt 51

theorem main :
    Filter.Tendsto (fun n : ℕ => expectedLength n / Real.sqrt (n + 1 : ℝ))
      Filter.atTop (nhds proposedValue) := by
  sorry

end OMA.S_oeis_a073008
