import Mathlib.GroupTheory.PresentedGroup
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Matrix.Basic

/-!
# Representation of surface group where simple curves are mapped to non-diagonalizable elements

Source: https://mathoverflow.net/questions/507195

For every genus $g \ge 2$ the fundamental group is given by the standard presentation
with generators $a_i,b_i$ and relator $\prod_{i=0}^{g-1}[a_i,b_i]$, in increasing order.
Simple curves here are essential, as in the question's intended sense. The standard
nonseparating representatives are $a_i$. The standard separating representatives
bound the first $k$ handles for $0<k<g$, with boundary word
$\prod_{i=0}^{k-1}[a_i,b_i]$. The change-of-coordinates principle puts each essential
simple curve in one of these automorphism orbits, up to inversion. Conversely,
Dehn–Nielsen–Baer identifies an outer automorphism with a surface homeomorphism,
so every element in these orbits represents an essential simple curve. Inner
automorphisms account for the choice of path to the basepoint. See Farb and Margalit,
*A Primer on Mapping Class Groups*, §1.3 and Theorem 8.1.

The representation dimension can depend on the genus. Diagonalizability means
conjugacy by a complex invertible matrix to a diagonal matrix.
-/

namespace OMA.S_mo_507195
open scoped commutatorElement

/-- The ordered product of the commutators for the first `k` handles. -/
def boundaryWord (g k : ℕ) : FreeGroup (Fin g ⊕ Fin g) :=
  (List.ofFn fun i : Fin g =>
    if i.val < k then ⁅FreeGroup.of (Sum.inl (β := Fin g) i), FreeGroup.of (Sum.inr i)⁆ else 1).prod

/-- The standard presentation of the fundamental group of the closed orientable genus-`g` surface. -/
abbrev SurfaceGroup (g : ℕ) := PresentedGroup ({boundaryWord g g} : Set _)

/-- The two families of generators in the surface presentation. -/
def generator {g : ℕ} (i : Fin g ⊕ Fin g) : SurfaceGroup g :=
  PresentedGroup.of i

/-- A nonseparating generator or the boundary of a proper positive number of handles. -/
def IsStandardCurve {g : ℕ} (γ : SurfaceGroup g) : Prop :=
  (∃ i : Fin g, γ = generator (.inl i)) ∨
    ∃ k : ℕ, 0 < k ∧ k < g ∧ γ = PresentedGroup.mk _ (boundaryWord g k)

/-- The based elements represented by essential simple closed curves, with either orientation. -/
def IsEssentialSimple {g : ℕ} (γ : SurfaceGroup g) : Prop :=
  ∃ δ : SurfaceGroup g, IsStandardCurve δ ∧
    ∃ e : SurfaceGroup g ≃* SurfaceGroup g, γ = e δ ∨ γ = (e δ)⁻¹

/-- Diagonalizability over the complex numbers. -/
def IsDiagonalizable {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  ∃ (P : (Matrix (Fin n) (Fin n) ℂ)ˣ) (d : Fin n → ℂ),
    (P : Matrix (Fin n) (Fin n) ℂ) * A =
      Matrix.diagonal d * (P : Matrix (Fin n) (Fin n) ℂ)

/-- A single representation in each genus sends every essential simple curve to a
nondiagonalizable matrix. -/
theorem main :
    ∀ g : ℕ, 2 ≤ g → ∃ n : ℕ, 3 ≤ n ∧
      ∃ ρ : SurfaceGroup g →* (Matrix (Fin n) (Fin n) ℂ)ˣ,
        ∀ γ : SurfaceGroup g, IsEssentialSimple γ → ¬ IsDiagonalizable (ρ γ).val := by
  sorry

end OMA.S_mo_507195
