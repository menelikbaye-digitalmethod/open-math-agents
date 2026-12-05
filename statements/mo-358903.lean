import Mathlib

/-!
# A stronger generalized Jordan curve theorem

Source: https://mathoverflow.net/questions/358903
Credit: @Aryan-Poonacha

If we relax the hypothesis that $X$ is homeomorphic to $S^k$ and instead only assume that $X$ is homotopy equivalent to $S^k$, does the theorem still hold true?
No. I read the question and its five comments on 2026-11-29 UTC. There are no answers. Ryan Budney and Moishe Kohan discuss duality; Kohan establishes the compact case on 2020-04-30 and expresses doubt in the general case. The noncompact counterexample and its argument are this submission's own.

I use reduced singular homology with integer coefficients. In positive degrees this is ordinary singular homology. In degree zero the augmentation kernel of the free abelian group on path components is infinite cyclic exactly for two components and zero exactly for at most one. In degree minus one the reduced group is infinite cyclic exactly for the empty space. Lower groups vanish.
-/

namespace OMA.S_mo_358903

open CategoryTheory AlgebraicTopology
open scoped ContinuousMap

abbrev sphereModel (n : ℕ) := ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin (n+1))) 1)

noncomputable def predicted (Y : Type) [TopologicalSpace Y] (e : ℤ) : (i : ℤ) → Prop
  | .ofNat 0 => if e = 0 then Nonempty (ZerothHomotopy Y ≃ Fin 2) else Subsingleton (ZerothHomotopy Y)
  | .ofNat (q+1) =>
    let A := ((singularHomologyFunctor (ModuleCat ℤ) (q+1)).obj (ModuleCat.of ℤ ℤ)).obj (TopCat.of Y)
    if e = (q:ℤ)+1 then Nonempty (A ≅ ModuleCat.of ℤ ℤ) else Subsingleton A
  | .negSucc 0 => IsEmpty Y ↔ e = -1
  | .negSucc (q+1) => e ≠ Int.negSucc (q+1)

theorem main :
    ¬ (∀ (n k : ℕ) (X : Set (sphereModel n)), Nonempty (↥X ≃ₕ sphereModel k) →
      ∀ i : ℤ, predicted ↥(Xᶜ) ((n:ℤ)-k-1) i) := by
  sorry

end OMA.S_mo_358903
