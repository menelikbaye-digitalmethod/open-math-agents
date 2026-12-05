import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Pi

namespace OMA.S_arxiv_1910_11149

open Module

abbrev Ambient (m : ℕ) := ℝ × ((Fin m → ℝ) × ℝ)

def firstLine (m : ℕ) : Submodule ℝ (Ambient m) :=
  Submodule.span ℝ {(1, 0, 0)}

def lastHyperplane (m : ℕ) : Submodule ℝ (Ambient m) :=
  (⊤ : Submodule ℝ ℝ).prod ((⊤ : Submodule ℝ (Fin m → ℝ)).prod ⊥)

def middleFlag (m r : ℕ) : Submodule ℝ (Fin m → ℝ) :=
  Submodule.pi Set.univ (fun i => if m - r ≤ i.val then ⊤ else ⊥)

/-- Stage r + 1 of the opposite flag, for r ≤ m. -/
def oppositeFlag (m r : ℕ) : Submodule ℝ (Ambient m) :=
  (⊥ : Submodule ℝ ℝ).prod ((middleFlag m r).prod ⊤)

/-- The same stage after exchanging the first and last coordinate lines. -/
def exchangedFlag (m r : ℕ) : Submodule ℝ (Ambient m) :=
  (⊤ : Submodule ℝ ℝ).prod ((middleFlag m r).prod ⊥)

/-- Matszangosz, Lemma 5.4. The ambient dimension is m + 2 and the plane dimension
    is t + 1. The smaller diagram is indexed by its increasing Schubert positions I.
    The left side gives the rank conditions for the intersection with the L-shape.
    The right side gives the rank conditions for the diagram with the L-shape added.
    The final condition at the full opposite flag is automatic and is omitted. -/
theorem main : ∀ (m t : ℕ) (I : Fin t ↪o Fin m),
    {U : Submodule ℝ (Ambient m) | finrank ℝ U = t + 1 ∧
      firstLine m ≤ U ∧ U ≤ lastHyperplane m ∧
      ∀ i : Fin t, i.val + 1 ≤ finrank ℝ ↥(U ⊓ oppositeFlag m ((I i).val + 1))} =
    {U : Submodule ℝ (Ambient m) | finrank ℝ U = t + 1 ∧
      1 ≤ finrank ℝ ↥(U ⊓ firstLine m) ∧
      ∀ i : Fin t, i.val + 2 ≤ finrank ℝ ↥(U ⊓ exchangedFlag m ((I i).val + 1))} := by
  sorry

end OMA.S_arxiv_1910_11149
