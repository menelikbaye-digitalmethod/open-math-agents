import Mathlib

namespace OMA.S_mo_222040

open CliffordAlgebra

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

abbrev Fock (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] := ExteriorAlgebra ℂ H

noncomputable def blade (xs : List H) : Fock H :=
  (xs.map (ExteriorAlgebra.ι ℂ)).prod

noncomputable def expand (b : List (ℂ × List H)) : Fock H :=
  (b.map (fun t => t.1 • blade t.2)).sum

noncomputable def lower (x : H) : Fock H →ₗ[ℂ] Fock H :=
  contractLeft ((innerSL ℂ x).toLinearMap)

noncomputable def annihilate : List H → Fock H →ₗ[ℂ] Fock H
  | [] => LinearMap.id
  | v :: vs => (annihilate vs).comp (lower v)

noncomputable def twist : List H → Fock H → Fock H
  | [], w => w
  | _ :: vs, w => twist vs (involute w)

noncomputable def crossTerms : List H → Fock H → Fock H → Fock H
  | [], _, _ => 0
  | v :: vs, w, z =>
    annihilate vs (lower v w * z) + crossTerms vs (involute w) (lower v z)

noncomputable def adjointWedge (b : List (ℂ × List H)) (z : Fock H) : Fock H :=
  (b.map (fun t => star t.1 • annihilate t.2 z)).sum

theorem main : ∀ (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (ω η : Fock H), (∃ b, expand b = η) ∧
    ∀ (b : List (ℂ × List H)), expand b = η → ∀ z : Fock H,
      ω * adjointWedge b z -
        (b.map (fun t => star t.1 • annihilate t.2 (twist t.2 ω * z))).sum =
      -(b.map (fun t => star t.1 • crossTerms t.2 (twist t.2 ω) z)).sum := by
  sorry

end OMA.S_mo_222040
