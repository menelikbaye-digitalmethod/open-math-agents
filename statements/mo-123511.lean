import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.GroupTheory.Perm.Finite
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RepresentationTheory.Character

/-!
# Eigenvalues of the modified Johnson scheme

Source: https://mathoverflow.net/questions/123511

The vertices are injections from `Fin k` to `Fin n`. Two injections are related at
index `i` if they differ in exactly `i` coordinates and values common to their
images occur in the same coordinate. This defines the matrix `adjacency i`.

The symmetric groups on the values and on the coordinates act together on the
vertices. Fix any vertex `b` and let `H` be its stabilizer. An irreducible complex
representation with character `χ` occurs exactly when the sum of `χ` on `H` is
nonzero. On that representation the eigenvalue of `adjacency i` is the sum of
`χ(g)` over the group elements for which `b` and `g • b` are `i`-related,
divided by the order of `H`. Varying the occurring representations gives the
entire spectrum. This is the character projection formula for the injection
scheme and uses finite sums of characters of the two symmetric groups.
-/

namespace OMA.S_mo_123511

open Equiv Representation
open scoped BigOperators

noncomputable section

/-- The set of ordered tuples with distinct entries. -/
abbrev Tuple (n k : ℕ) := Fin k ↪ Fin n

/-- The group permuting the values and the coordinates independently. -/
abbrev Symmetry (n k : ℕ) := Perm (Fin n) × Perm (Fin k)

instance {n k : ℕ} : MulAction (Symmetry n k) (Tuple n k) where
  smul g x := g.2.symm.toEmbedding.trans (x.trans g.1.toEmbedding)
  one_smul x := by ext j; rfl
  mul_smul g h x := by ext j; rfl

/-- The action on the complex function space of tuples. -/
def tupleRepresentation (n k : ℕ) :
    Representation ℂ (Symmetry n k) (Tuple n k → ℂ) where
  toFun g := LinearMap.funLeft ℂ ℂ (fun x => g⁻¹ • x)
  map_one' := by ext f x; simp
  map_mul' g h := by ext f x; simp [mul_smul]

/-- The relation used to define the matrices in the question. -/
def Related {n k : ℕ} (i : ℕ) (x y : Tuple n k) : Prop :=
  (Finset.univ.filter (fun j => x j ≠ y j)).card = i ∧
    ∀ a b, x a = y b → a = b

open Classical in
/-- The zero-one adjacency matrix for the specified relation. -/
def adjacency {n k : ℕ} (i : ℕ) : Matrix (Tuple n k) (Tuple n k) ℂ :=
  fun x y => if Related i x y then 1 else 0

open Classical in
/-- The character sum that tests whether an irreducible occurs. -/
def stabilizerSum {n k : ℕ} (b : Tuple n k) (W : FDRep ℂ (Symmetry n k)) : ℂ :=
  ∑ h : MulAction.stabilizer (Symmetry n k) b, W.character h.val

open Classical in
/-- The eigenvalue given by the group character sum for the relation at index `i`. -/
def eigenvalue {n k : ℕ} (i : ℕ) (b : Tuple n k) (W : FDRep ℂ (Symmetry n k)) : ℂ :=
  (Fintype.card (MulAction.stabilizer (Symmetry n k) b) : ℂ)⁻¹ *
    ∑ g ∈ Finset.univ.filter (fun g : Symmetry n k => Related i b (g • b)), W.character g

/-- The character sums give all eigenvalues and identify their irreducible constituents. -/
theorem main : ∀ (n k : ℕ) (hk : 0 < k) (hkn : k ≤ n) (i : ℕ) (hi : i ≤ k)
    (b : Tuple n k),
    (∀ (W : FDRep ℂ (Symmetry n k)) [IsIrreducible W.ρ],
      (∃ f : IntertwiningMap W.ρ (tupleRepresentation n k), f ≠ 0) ↔
        stabilizerSum b W ≠ 0) ∧
    (∀ (W : FDRep ℂ (Symmetry n k)) [IsIrreducible W.ρ]
      (f : IntertwiningMap W.ρ (tupleRepresentation n k)) (w : W),
        (adjacency i).mulVecLin (f w) = eigenvalue i b W • f w) ∧
    (∀ z : ℂ, Module.End.HasEigenvalue (adjacency (n := n) (k := k) i).mulVecLin z ↔
      ∃ W : FDRep ℂ (Symmetry n k),
        IsIrreducible W.ρ ∧ stabilizerSum b W ≠ 0 ∧ z = eigenvalue i b W) := by
  sorry

end

end OMA.S_mo_123511
