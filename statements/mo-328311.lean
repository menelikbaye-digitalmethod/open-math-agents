import Mathlib

/-!
# Closed specializations up to a given codimension

Source: https://mathoverflow.net/questions/328311 (user137767, 2019-04-17; CC BY-SA).
Credit: @Toolbloxindex

The question asks for an irreducible scheme for each nonnegative integer $n$. "Given a non-negative integer $n$, is it possible that there is a closed point in the closure of any point of codimension$\leq n$ but there is a point of codimension $n+1$ that has no closed points in its closure?"

Conventions: The cutoff $n$ is in `ℕ`. The scheme is a Mathlib `Scheme` in universe `u`.
Its underlying topological space is irreducible and nonempty by `IrreducibleSpace`.
A point's codimension is the `Order.coheight` of its singleton closure in the inclusion order on
`TopologicalSpace.IrreducibleCloseds`. This is the supremum of lengths of strict chains starting
at the closure, measured by the number of strict inclusions, and takes values in `ℕ∞`.
The finite codimension bounds are cast from `ℕ`. A point is closed when its singleton is
`IsClosed` in the whole scheme, and membership in `closure` describes specialization.
The closed point may depend on the point whose closure is being considered.

Not stated here: The introductory observations about point closures and the generic point, the
consequences for quasi-compactness and Krull dimension, the postscript's quasi-compactness question,
and the earlier formulation discussed in the comments.
-/

namespace OMA.S_mo_328311

open AlgebraicGeometry TopologicalSpace

universe u

/-- The codimension of the closure of a point in the underlying space of a scheme. -/
noncomputable def pointCodimension (X : Scheme.{u}) (x : X) : ℕ∞ :=
  Order.coheight
    (⟨closure ({x} : Set X), isIrreducible_singleton.closure, isClosed_closure⟩ :
      IrreducibleCloseds X)

theorem main :
    ∀ n : ℕ, ∃ X : Scheme.{u},
      IrreducibleSpace X ∧
        (∀ x : X, (pointCodimension X x ≤ (n : ℕ∞) →
          ∃ z : X, IsClosed ({z} : Set X) ∧ z ∈ closure ({x} : Set X))) ∧
        (∃ x : X, pointCodimension X x = ((n + 1 : ℕ) : ℕ∞) ∧
          ¬ (∃ z : X, IsClosed ({z} : Set X) ∧ z ∈ closure ({x} : Set X))) := by
  sorry

end OMA.S_mo_328311
