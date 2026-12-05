import Mathlib

/-! Source: https://mathoverflow.net/questions/282701 -/

open Filter Set

namespace OMA.S_mo_282701

abbrev CSpace (n : ℕ) := Fin n → ℂ

def critical (n m : ℕ) (U : Set (CSpace n)) (F : CSpace n → CSpace m) : Set (CSpace n) :=
  {x ∈ U | ¬ Function.Injective (fderiv ℂ F x)}

noncomputable def minor {n m : ℕ} (F : CSpace n → CSpace m)
    (rows : Fin n ↪ Fin m) (x : CSpace n) : ℂ :=
  LinearMap.det ((LinearMap.funLeft ℂ ℂ rows).comp (fderiv ℂ F x).toLinearMap)

/-- At each critical point it suffices to find n maximal Jacobian minors
whose differentials are linearly independent there. For holomorphic minors
this transversality condition gives an invertible strict derivative. -/
theorem main : ∀ (n m : ℕ) (U : Set (CSpace n)) (F : CSpace n → CSpace m),
    n ≤ m → IsOpen U → DifferentiableOn ℂ F U →
    (∀ x ∈ critical n m U F, ∃ (rows : Fin n → (Fin n ↪ Fin m))
      (D : CSpace n ≃L[ℂ] CSpace n),
      HasStrictFDerivAt (fun y i => minor F (rows i) y) (D : CSpace n →L[ℂ] CSpace n) x) →
    DiscreteTopology (critical n m U F) := by sorry

end OMA.S_mo_282701
