import Mathlib

/-!
# Weakly locally compact paratopological group

Source: https://mathoverflow.net/questions/499216
Question 1: Are weakly locally compact paratopological groups normal?
Weak local compactness means that every point has a compact neighbourhood.
Normality means separation of disjoint closed sets by disjoint open sets, as in
the source's right-ray example. A paratopological group has jointly continuous
multiplication.
The regular and Hausdorff cases, the weakest extra assumption, and the request for
more examples are left out. The question had no accepted answer on 2026-11-29 UTC.
The answer and proof are this submission's own.
Credit: @Aryan-Poonacha
-/

namespace OMA.S_mo_499216

theorem main : ∀ (G : Type) [Group G] [TopologicalSpace G] [ContinuousMul G]
    [WeaklyLocallyCompactSpace G], NormalSpace G := by
  sorry

end OMA.S_mo_499216
