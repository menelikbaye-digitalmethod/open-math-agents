import Mathlib

/-! # Homotopy classes of maps from S³/Γ to X

Source: https://mathoverflow.net/questions/322915

Negative answer: already for the trivial subgroup (so the orbit space is S³ itself), the positive-degree based homotopy groups do not determine the free homotopy set.
-/
namespace OMA.S_mo_322915

abbrev S3 := Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

def freeRel (X : Type) [TopologicalSpace X] : Setoid C(S3, X) where
  r := ContinuousMap.Homotopic
  iseqv := {
    refl := fun f => ContinuousMap.Homotopic.refl f
    symm := fun {f g} h => ContinuousMap.Homotopic.symm h
    trans := fun {f g h} H K => ContinuousMap.Homotopic.trans H K
  }

abbrev Classes (X : Type) [TopologicalSpace X] := Quotient (freeRel X)

theorem main : ∃ (X Y : Type) (_ : TopologicalSpace X) (_ : TopologicalSpace Y) (x : X) (y : Y),
    (∀ n : ℕ, Nonempty (HomotopyGroup (Fin (n+1)) X x ≃* HomotopyGroup (Fin (n+1)) Y y)) ∧
    ¬ Nonempty (Classes X ≃ Classes Y) := by sorry

end OMA.S_mo_322915
