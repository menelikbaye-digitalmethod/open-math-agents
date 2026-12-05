import Mathlib

namespace OMA.S_mo_460739

open NumberField AlgebraicGeometry CategoryTheory

/-- Genus of a number field. https://mathoverflow.net/questions/460739
Neukirch's arithmetic genus normalizes the residue in the analytic class number
formula. The affine arithmetic scheme has no structure over a field, so
its genus is not the ordinary geometric genus of a smooth proper curve. -/
theorem main : ∀ (K : Type*) [Field K] [NumberField K],
    let g := Real.log ((Units.torsionOrder K : ℝ) * Real.sqrt |(discr K : ℝ)| /
      (2 ^ InfinitePlace.nrRealPlaces K * (2 * Real.pi) ^ InfinitePlace.nrComplexPlaces K))
    Filter.Tendsto (fun s : ℝ => ((s : ℂ) - 1) * dedekindZeta K s)
      (nhdsWithin 1 (Set.Ioi 1))
      (nhds ((↑((classNumber K : ℝ) * Units.regulator K * Real.exp (-g))) : ℂ)) ∧
    (∀ (k : Type _) [Field k],
      IsEmpty (Spec (CommRingCat.of (RingOfIntegers K)) ⟶ Spec (CommRingCat.of k))) := by sorry

end OMA.S_mo_460739
