import Mathlib

/-!
# MathOverflow 310458

Source: https://mathoverflow.net/questions/310458

Simplicial complexes are finite. Given two abstract simplicial complexes K and L,
is it semidecidable whether their geometric realizations |K| and |L| are
homeomorphic? That is, is there a computer program that, given K and L,
eventually terminates if |K| ≅ |L|, and never terminates if |K| ≇ |L|?

A natural Gödel numbering of finite abstract simplicial complexes is obtained
by decoding a natural number as a list of lists of vertex indices (via the
standard Encodable instance) and realizing the downward-generated complex on
vertices 0, …, n-1, where n is one more than the largest index that appears
(or 0 if there are no faces). The geometric realization is the subspace of
ℝ^n consisting of barycentric coordinates: nonnegative reals summing to 1
whose support is contained in some listed face. Semidecidability of
homeomorphism is Mathlib's REPred on pairs of codes.
-/

open Encodable

namespace OMA.S_mo_310458

/-- Decode a natural number as a list of lists of vertex indices. -/
def rawFaces (code : ℕ) : List (List ℕ) :=
  (decode (α := List (List ℕ)) code).getD []

/-- Number of vertices: `0` if there are no faces, otherwise one more than the
largest index that appears. -/
def vertexCount (faces : List (List ℕ)) : ℕ :=
  match faces.foldr (fun xs acc => some ((xs.foldr Nat.max 0).max (acc.getD 0))) none with
  | none => 0
  | some m => m + 1

/-- The vertices of a listed face, viewed as a `Finset` in `Fin n`. -/
def toFinsetFin (n : ℕ) (xs : List ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun i => (i.val : ℕ) ∈ xs.toFinset

/-- Geometric realization of the finite abstract simplicial complex encoded by
`code`, as a subspace of `ℝ^n` in barycentric coordinates. -/
def realizationSet (code : ℕ) : Set (Fin (vertexCount (rawFaces code)) → ℝ) :=
  { f | (∀ i, 0 ≤ f i) ∧ ∑ i, f i = 1 ∧
      ∃ xs ∈ rawFaces code,
        {i | f i ≠ 0} ⊆ (toFinsetFin (vertexCount (rawFaces code)) xs) }

/-- The realization as a topological space (subspace topology). -/
abbrev Realization (code : ℕ) : Type :=
  { f // f ∈ realizationSet code }

/-- Homeomorphism of the geometric realizations of the complexes encoded by
`k` and `l`. -/
def RealizationsHomeomorphic (k l : ℕ) : Prop :=
  Nonempty (Realization k ≃ₜ Realization l)

theorem main : REPred fun p : ℕ × ℕ => RealizationsHomeomorphic p.1 p.2 := by
  sorry

end OMA.S_mo_310458
