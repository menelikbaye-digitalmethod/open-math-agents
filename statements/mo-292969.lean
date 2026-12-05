import Mathlib

namespace OMA.S_mo_292969

/-- Edges give the braid relation of length three. Nonedges give
commutation. Each relator is the left side times the inverse of the right. -/
def relators {ι : Type} (A : SimpleGraph ι) : Set (FreeGroup ι) :=
  {r | ∃ i j : ι, i ≠ j ∧
    let s := FreeGroup.of i
    let t := FreeGroup.of j
    (A.Adj i j ∧ r = (s * t * s) * (t * s * t)⁻¹) ∨
      (¬ A.Adj i j ∧ r = (s * t) * (t * s)⁻¹)}

abbrev ArtinGroup {ι : Type} (A : SimpleGraph ι) := PresentedGroup (relators A)

def generator {ι : Type} (A : SimpleGraph ι) (i : ι) : ArtinGroup A :=
  PresentedGroup.of i

abbrev ThreeStrandBraid := ArtinGroup (⊤ : SimpleGraph (Fin 2))

/-- MathOverflow 292969. The two conjugates of standard generators of an
Artin group of small type are conjectured to generate one of the listed
groups, with the infinite cyclic case corresponding to equal conjugates. -/
theorem main :
    ∀ (ι : Type) (A : SimpleGraph ι) (i j : ι) (x y : ArtinGroup A),
      let a := x * generator A i * x⁻¹
      let b := y * generator A j * y⁻¹
      let H := Subgroup.closure ({a, b} : Set (ArtinGroup A))
      (a = b ∧ Nonempty (H ≃* Multiplicative ℤ)) ∨
        Nonempty (H ≃* (Multiplicative ℤ × Multiplicative ℤ)) ∨
        Nonempty (H ≃* ThreeStrandBraid) ∨
        Nonempty (H ≃* FreeGroup (Fin 2)) := by
  sorry

end OMA.S_mo_292969
