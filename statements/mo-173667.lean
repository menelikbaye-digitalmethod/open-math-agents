import Mathlib

/-!
# Non-semisimple Lie algebra tensors

Source: https://mathoverflow.net/questions/173667
Credit: @thomasfredrickson

The post takes a non-semisimple Lie algebra `L` with generators (a basis) `T i`, structure
constants `⁅T i, T j⁆ = C i j k • T k`, the metric tensor `g j m = C i j k * C k m i` and the
tensor `S i j m = C i j k * g k m` (Einstein summation over repeated indices). It calls `L`
bad when `S` vanishes identically and ugly when it does not, and asks whether bad and ugly can
be told apart by a standard Lie algebra property (nilpotent, reductive, solvable, ...).
`main` states the answer: `L` is bad exactly when it is solvable.

Formalization notes:
* The ground field is any field `K` of characteristic zero (this covers real and complex Lie
  algebras); `L` is finite-dimensional over `K`, with a basis `T` indexed by a finite type `ι`.
* `C`, `g` and `S` are defined by the post's index formulas, with the sums written out.
* The post's standing hypothesis that `L` is not semisimple is kept (Mathlib's
  `LieAlgebra.IsSemisimple`). Solvable is Mathlib's `LieAlgebra.IsSolvable`.
-/

namespace OMA.S_mo_173667

variable {K L ι : Type} [Field K] [LieRing L] [LieAlgebra K L]

/-- Structure constants in the basis `T`: `⁅T i, T j⁆ = ∑ k, C T i j k • T k`. -/
noncomputable def C (T : Module.Basis ι K L) (i j k : ι) : K :=
  T.repr ⁅T i, T j⁆ k

/-- The metric tensor `g j m = ∑ i, ∑ k, C i j k * C k m i`. -/
noncomputable def g [Fintype ι] (T : Module.Basis ι K L) (j m : ι) : K :=
  ∑ i, ∑ k, C T i j k * C T k m i

/-- The tensor `S i j m = ∑ k, C i j k * g k m`. -/
noncomputable def S [Fintype ι] (T : Module.Basis ι K L) (i j m : ι) : K :=
  ∑ k, C T i j k * g T k m

theorem main : ∀ (K : Type) [Field K] [CharZero K] (L : Type) [LieRing L] [LieAlgebra K L]
    [FiniteDimensional K L], ¬ LieAlgebra.IsSemisimple K L →
    ∀ (ι : Type) [Fintype ι] (T : Module.Basis ι K L),
      ((∀ i j m : ι, S T i j m = 0) ↔ LieAlgebra.IsSolvable L) := by
  sorry

end OMA.S_mo_173667
