import Mathlib

/-!
# Trace generators for invariant adjoint tensors

Source: https://mathoverflow.net/questions/172897/generators-for-invariant-tensors-of-lie-algebras

For the connected adjoint group, invariance of a multilinear form is
equivalent to vanishing of the infinitesimal adjoint action. A trace monomial
uses each argument once, with an arbitrary ordering and partition into
blocks. Each block can use a different finite-dimensional representation.
-/

namespace OMA.S_mo_172897


variable {L : Type} [LieRing L] [LieAlgebra ℂ L]

structure Representation (L : Type) [LieRing L] [LieAlgebra ℂ L] where
  dim : ℕ
  act : L →ₗ[ℂ] Matrix (Fin dim) (Fin dim) ℂ
  map_bracket : ∀ x y, act ⁅x, y⁆ = act x * act y - act y * act x

abbrev Block (L : Type) [LieRing L] [LieAlgebra ℂ L] (n : ℕ) :=
  List (Fin n) × Representation L

noncomputable def traceProduct {n : ℕ} (blocks : List (Block L n)) (x : Fin n → L) : ℂ :=
  (blocks.map (fun block =>
    Matrix.trace ((block.1.map (fun i => block.2.act (x i))).prod))).prod

def TraceMonomials (L : Type) [LieRing L] [LieAlgebra ℂ L] (n : ℕ) :
    Set ((Fin n → L) → ℂ) :=
  {f | ∃ blocks : List (Block L n),
    (∀ block ∈ blocks, block.1 ≠ []) ∧
    ((blocks.map Prod.fst).flatten).Nodup ∧
    (∀ i : Fin n, i ∈ (blocks.map Prod.fst).flatten) ∧
    f = traceProduct blocks}

def AdjointInvariant {n : ℕ} (f : MultilinearMap ℂ (fun _ : Fin n => L) ℂ) : Prop :=
  ∀ (z : L) (x : Fin n → L), (∑ i, f (Function.update x i ⁅z, x i⁆)) = 0

theorem main : ∀ (L : Type) [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
    [LieAlgebra.IsSimple ℂ L] (n : ℕ)
    (f : MultilinearMap ℂ (fun _ : Fin n => L) ℂ),
    AdjointInvariant f → (⇑f) ∈ Submodule.span ℂ (TraceMonomials L n) := by
  sorry

end OMA.S_mo_172897
