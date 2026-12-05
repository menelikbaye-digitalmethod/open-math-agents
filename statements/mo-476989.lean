import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.LinearAlgebra.Matrix.Notation

open Filter Matrix
open scoped Topology

namespace OMA.S_mo_476989

abbrev PairMatrix := Matrix (Fin 4) (Fin 4) ℂ

noncomputable def bellPlus : PairMatrix :=
  !![1/2, 0, 0, 1/2; 0, 0, 0, 0; 0, 0, 0, 0; 1/2, 0, 0, 1/2]

noncomputable def bellMinus : PairMatrix :=
  !![1/2, 0, 0, -1/2; 0, 0, 0, 0; 0, 0, 0, 0; -1/2, 0, 0, 1/2]

def leftZ : PairMatrix := diagonal ![1, 1, -1, -1]

def rightZ : PairMatrix := diagonal ![1, -1, 1, -1]

def bellVector : Fin 4 → ℂ := ![1, 0, 0, 1]

def StrongLimit {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (P : ℕ → E →L[ℂ] E) (A : E →L[ℂ] E) : Prop :=
  ∀ x, Tendsto (fun n => P n x) atTop (𝓝 (A x))

def interleave {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (P : ℕ → E →L[ℂ] E) (A : E →L[ℂ] E) (n : ℕ) : E →L[ℂ] E :=
  if n % 2 = 0 then P (n/2) else A

/--
The local Bell projector is fixed by global Pauli \(Z\) and sent to an
orthogonal projector by the left Pauli action. For the tail sequences
of projectors in the Bell-pair product representation, eventual action
on a dense set determines their strong limits. These limits rule out a
nonzero bounded intertwiner and give a weakly nonconvergent image of a
strongly convergent interleaved sequence. This is the finite calculation
and operator convergence obstruction for MathOverflow 476989.
-/
theorem main :
    (bellPlusᴴ = bellPlus ∧ bellPlus * bellPlus = bellPlus ∧
      leftZᴴ = leftZ ∧ leftZ * leftZ = 1 ∧ rightZᴴ = rightZ ∧ rightZ * rightZ = 1 ∧
      leftZ * bellPlus * leftZ = bellMinus ∧ bellPlus * bellMinus = 0 ∧
      (leftZ * rightZ) * bellPlus * (leftZ * rightZ)ᴴ = bellPlus ∧
      bellPlus *ᵥ bellVector = bellVector ∧ bellMinus *ᵥ bellVector = 0) ∧
    (∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
      (D : Set E) (P Q : ℕ → E →L[ℂ] E), Dense D →
      (∀ n, ‖P n‖ ≤ 1 ∧ ‖Q n‖ ≤ 1) →
      (∀ x ∈ D, ∀ᶠ n in atTop, P n x = x ∧ Q n x = 0) →
      StrongLimit P (ContinuousLinearMap.id ℂ E) ∧ StrongLimit Q 0 ∧
      StrongLimit (interleave P (ContinuousLinearMap.id ℂ E)) (ContinuousLinearMap.id ℂ E) ∧
      (∀ U : E →L[ℂ] E, (∀ n x, U (P n x) = Q n (U x)) → U = 0) ∧
      ∀ (x : E) (ℓ : E →L[ℂ] ℂ), ℓ x ≠ 0 → ∀ z : ℂ,
        ¬ Tendsto (fun n => ℓ (interleave Q (ContinuousLinearMap.id ℂ E) n x))
          atTop (𝓝 z)) := by
  sorry

end OMA.S_mo_476989
