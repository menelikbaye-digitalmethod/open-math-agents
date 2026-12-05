import Mathlib

/-!
# Wedge product of the entries of a matrix under `A ↦ U A`, and of the independent entries of a symmetric matrix under `A ↦ U A Uᵀ`

Source: https://mathoverflow.net/questions/245408

Question (MathOverflow 245408, 'Wedge product of entries of a matrix & volume form of the Siegel
metric'). For an `n × n` matrix `A = (a_ij)` let `ω(A)` be the wedge product of its entries. For
`B = U A` the asker expects `ω(B) = (det U)^n ω(A)` (wedge the columns one after the other, using
`⋀_i b_ij = det U ⋀_i a_ij` for each column `j`), but cannot extend this method to symmetric
matrices. The question proper: 'Let `A` be a symmetric matrix and `ω(A) = ⋀_{i ≤ j} a_ij` be the
wedge product of its independent entries. Let `B = U A Uᵀ`, for some square matrix `U`. How to
calculate `ω(B)`?' (The post also asks for a reference, which is not a mathematical claim and is
not formalized.)

`main` is the conjunction of the asker's expectation and of the answer to 'how to calculate `ω(B)`'.
Since the question asks for a formula and not for a yes/no, `main` asserts the known closed form
(the Jacobian of the congruence action on symmetric matrices):

1. for arbitrary `n × n` matrices `A`: `ω(U A) = (det U)^n ω(A)`;
2. for symmetric `n × n` matrices `A`: `ω(U A Uᵀ) = (det U)^(n+1) ω(A)`.

In other words, the Jacobian determinant of the linear change of variables `A ↦ U A` of the space
of all matrices is `(det U)^n`, and that of `A ↦ U A Uᵀ` on the space of symmetric matrices is
`(det U)^(n+1)`. Both are polynomial identities in the entries of `U`, so no absolute value is
needed. (In both cases `ω(A)` is a nonzero element, a basis vector of the top exterior power, so
the identity does determine the factor.)

## Conventions and reading choices

* Field. The post does not name the coefficient field (real or complex entries, in the intended
  application to the Siegel upper half space). `main` is stated for an arbitrary field `K`
  (`K : Type`), which includes `ℝ` and `ℂ`. `U` is an arbitrary `n × n` matrix over `K`, possibly
  singular (then both sides are `0` for `n ≥ 1`).
* Indexing. `n : ℕ`; matrices are `Matrix (Fin n) (Fin n) K`; indices are 0-based. For `n = 0` both
  sides of both identities are the empty wedge product `1`.
* Spaces. `Matrix (Fin n) (Fin n) K` is the space of all matrices. `SymMat K n` is the
  `K`-submodule of symmetric matrices (`Aᵀ = A`), a vector space of dimension `n (n + 1) / 2`.
* Forms. An entry `a_ij` is a linear function on the space of matrices (resp. of symmetric
  matrices). On a vector space the differential `d a_ij` of a linear function is the function
  itself, viewed as a constant-coefficient 1-form. So `a_ij` is the element `fullEntryForm K n i j`
  (resp. `entryForm K n i j`) of the dual space, and the constant-coefficient differential forms on
  the space are the elements of the exterior algebra of its dual space. The wedge product is the
  product of this algebra: `wedgeProd K f = ι (f 0) ∧ ι (f 1) ∧ ⋯ ∧ ι (f (N - 1))`.
* `B = U A` (resp. `B = U A Uᵀ`, which is again symmetric) has entries `b_ij` that are linear
  functions of the variable `A`; as 1-forms in `A` they are `leftForm K n U i j`
  (resp. `sandwichForm K n U i j`). So `ω(B)` is the wedge product of these forms, and `ω(A)` that of
  the forms `fullEntryForm K n i j` (resp. `entryForm K n i j`), with the same order of the factors.
* Which entries and in which order. For general matrices all `n²` entries `a_ij` are used; for
  symmetric matrices the independent entries, the `a_ij` with `i ≤ j` (index type `Idx n`, with
  `n (n + 1) / 2` elements). A wedge product depends on the order of its factors only up to a sign,
  the same sign for `A` and for `B`, and the post does not fix an order. So `main` quantifies over
  all orderings, given as bijections `Fin N ≃ index type` with `N` the cardinality of the index
  type; the lexicographic orders are among them.
-/

namespace OMA.S_mo_245408

/-- The `K`-vector space of symmetric `n × n` matrices over `K`, as a submodule of all matrices. -/
def SymMat (K : Type) [Field K] (n : ℕ) : Submodule K (Matrix (Fin n) (Fin n) K) where
  carrier := {A | A.transpose = A}
  add_mem' := by
    intro A B hA hB
    simp only [Set.mem_setOf_eq] at hA hB ⊢
    rw [Matrix.transpose_add, hA, hB]
  zero_mem' := by simp
  smul_mem' := by
    intro c A hA
    simp only [Set.mem_setOf_eq] at hA ⊢
    rw [Matrix.transpose_smul, hA]

/-- The index set `{(i, j) | i ≤ j}` of the independent entries of a symmetric `n × n` matrix. -/
abbrev Idx (n : ℕ) : Type := {p : Fin n × Fin n // p.1 ≤ p.2}

/-- The entry `a_ij` as a linear form on the space of all matrices, that is, as the constant
1-form `d a_ij`. -/
def fullEntryForm (K : Type) [Field K] (n : ℕ) (i j : Fin n) :
    Module.Dual K (Matrix (Fin n) (Fin n) K) where
  toFun A := A i j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The entry `b_ij = (U A)_ij` of `B = U A` as a linear form in the variable `A`, that is, as the
constant 1-form `d b_ij` on the space of all matrices `A`. -/
def leftForm (K : Type) [Field K] (n : ℕ) (U : Matrix (Fin n) (Fin n) K) (i j : Fin n) :
    Module.Dual K (Matrix (Fin n) (Fin n) K) where
  toFun A := (U * A) i j
  map_add' A B := by simp [Matrix.mul_add]
  map_smul' c A := by simp

/-- The entry `a_ij` as a linear form on the space of symmetric matrices, that is, as the constant
1-form `d a_ij`. -/
def entryForm (K : Type) [Field K] (n : ℕ) (i j : Fin n) : Module.Dual K (SymMat K n) where
  toFun A := A.1 i j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The entry `b_ij = (U A Uᵀ)_ij` of `B = U A Uᵀ` as a linear form in the variable `A`, that is,
as the constant 1-form `d b_ij` on the space of symmetric matrices `A`. -/
def sandwichForm (K : Type) [Field K] (n : ℕ) (U : Matrix (Fin n) (Fin n) K) (i j : Fin n) :
    Module.Dual K (SymMat K n) where
  toFun A := (U * A.1 * U.transpose) i j
  map_add' A B := by simp [Matrix.mul_add, Matrix.add_mul]
  map_smul' c A := by simp

/-- The wedge product `f 0 ∧ f 1 ∧ ⋯ ∧ f (N - 1)`, in this order, of `N` linear forms (constant
1-forms) on a vector space `V`, computed in the exterior algebra of the dual space of `V`. -/
noncomputable def wedgeProd (K : Type) [Field K] {V : Type} [AddCommGroup V] [Module K V] {N : ℕ}
    (f : Fin N → Module.Dual K V) : ExteriorAlgebra K (Module.Dual K V) :=
  (List.ofFn fun k => ExteriorAlgebra.ι K (f k)).prod

/-- For every field `K`, every `n` and every square matrix `U` over `K`:
1. `ω(U A) = (det U)^n ω(A)` for all matrices `A`, and
2. `ω(U A Uᵀ) = (det U)^(n+1) ω(A)` for all symmetric matrices `A`,
where `ω` is the wedge product of the entries (resp. of the independent entries `a_ij`, `i ≤ j`),
in an arbitrary fixed order of the factors. -/
theorem main : ∀ (K : Type) [Field K] (n : ℕ) (U : Matrix (Fin n) (Fin n) K),
    (∀ τ : Fin (Fintype.card (Fin n × Fin n)) ≃ Fin n × Fin n,
      wedgeProd K (fun k => leftForm K n U (τ k).1 (τ k).2) =
        U.det ^ n • wedgeProd K (fun k => fullEntryForm K n (τ k).1 (τ k).2)) ∧
    (∀ σ : Fin (Fintype.card (Idx n)) ≃ Idx n,
      wedgeProd K (fun k => sandwichForm K n U (σ k).1.1 (σ k).1.2) =
        U.det ^ (n + 1) • wedgeProd K (fun k => entryForm K n (σ k).1.1 (σ k).1.2)) := by
  sorry

end OMA.S_mo_245408
