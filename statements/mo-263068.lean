import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Matrix.Normed
import Mathlib.LinearAlgebra.Matrix.Trace

open scoped BigOperators Topology Matrix.Norms.Frobenius
open Filter

namespace OMA.S_mo_263068

abbrev Coords (n : ℕ) := Fin n → ℝ
abbrev Endomorphism (n : ℕ) := Matrix (Fin n) (Fin n) ℝ
abbrev StructureConstants (n : ℕ) := Fin n → Fin n → Fin n → ℝ

def adjoint {n : ℕ} (c : StructureConstants n) (i : Fin n) : Endomorphism n :=
  fun a j => c i j a

def killing {n : ℕ} (c : StructureConstants n) (i j : Fin n) : ℝ :=
  (adjoint c i * adjoint c j).trace

def weight {n : ℕ} (c : StructureConstants n) (i : Fin n) : ℝ :=
  -killing c i i

def CompactSimple {n : ℕ} (c : StructureConstants n) : Prop :=
  (∀ i j a, c i j a = -c j i a) ∧
  (∀ i j k a, ∑ b, (c j k b * c i b a + c k i b * c j b a + c i j b * c k b a) = 0) ∧
  (∀ i j, i ≠ j → killing c i j = 0) ∧
  (∀ i, 0 < weight c i) ∧
  (∀ I : Submodule ℝ (Coords n),
    (∀ i x, x ∈ I → (adjoint c i).mulVec x ∈ I) → I = ⊥ ∨ I = ⊤)

def selfAdjoint {n : ℕ} (c : StructureConstants n) (R : Endomorphism n) : Prop :=
  ∀ a b, weight c a * R a b = weight c b * R b a

def positive {n : ℕ} (c : StructureConstants n) (R : Endomorphism n) : Prop :=
  ∀ x : Coords n, x ≠ 0 → 0 < ∑ a, weight c a * R.mulVec x a * x a

def bracketColumns {n : ℕ} (c : StructureConstants n) (R : Endomorphism n)
    (i j a : Fin n) : ℝ :=
  ∑ p, ∑ q, R p i * R q j * c p q a

/-- The polarized formula in a basis orthogonal for the negative Killing form.
Each basis vector of squared length `weight c i` contributes the reciprocal of that weight. -/
noncomputable def sharp {n : ℕ} (c : StructureConstants n) (R : Endomorphism n) : Endomorphism n :=
  fun a b => ∑ i, ∑ j,
    (bracketColumns c R i j a * c i j b + bracketColumns c R i j b * c i j a) *
      weight c b / (2 * weight c i * weight c j)

/-- At finite-time blow-up, the flow is conjectured to approach the identity ray.
Frobenius normalization represents that ray by the unit-norm identity. -/
theorem main :
    ∀ (n : ℕ), 0 < n → ∀ (c : StructureConstants n), CompactSimple c →
      ∀ (T : ℝ), 0 < T → ∀ (R : ℝ → Endomorphism n),
        (∀ t ∈ Set.Ico 0 T, selfAdjoint c (R t)) →
        positive c (R 0) →
        (∀ t ∈ Set.Ico 0 T, ∀ a b, HasDerivAt (fun x => R x a b) (sharp c (R t) a b) t) →
        Tendsto (fun t => ‖R t‖) (𝓝[<] T) atTop →
        ∀ a b, Tendsto (fun t => R t a b / ‖R t‖) (𝓝[<] T)
          (𝓝 (if a = b then ‖(1 : Endomorphism n)‖⁻¹ else 0)) := by
  sorry

end OMA.S_mo_263068
