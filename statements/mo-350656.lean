import Mathlib.GroupTheory.Coxeter.Inversion
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Recognizing reflection subgroups of Coxeter groups

Source: https://mathoverflow.net/questions/350656

A Coxeter graph is represented by its label matrix, with 2 for an absent edge
and 0 for an edge labelled infinity. For arbitrary graphs, the question asks
how to recognize when the first group has a reflection subgroup whose
canonical Coxeter graph is the second graph. The criterion uses substitutions
of conjugates of letters into the Coxeter presentations and compares
shortest word lengths in the first presentation.

The statement also specifies a sufficient graph operation. Remove a vertex
whose only noncommuting neighbour is joined to it by an even label. Duplicate
that neighbour, copy its labels to the other vertices, and join the twins
by half the original label, with infinity left unchanged.
Applying this operation to the end with label 4 in type B gives type D.
The type B and D graphs below have rank `n + 2`, including the usual
rank-two convention for type D.
-/

namespace OMA.S_mo_350656

universe u v

/-- The canonical generators of a reflection subgroup, as detected by
left inversions in the ambient Coxeter system. -/
def canonical {I : Type*} (M : CoxeterMatrix I) (H : Subgroup M.Group) : Set M.Group :=
  {r | r ∈ H ∧ M.toCoxeterSystem.IsReflection r ∧
    ∀ t ∈ H, M.toCoxeterSystem.IsLeftInversion r t → t = r}

/-- The target presentation gives the subgroup with its canonical generators. -/
def HasReflectionSubgroup {I J : Type*} (M : CoxeterMatrix I) (N : CoxeterMatrix J) : Prop :=
  ∃ H : Subgroup M.Group, ∃ e : N.Group ≃* H,
    Set.range (fun j => (e (N.simple j) : M.Group)) = canonical M H ∧
    Subgroup.closure {t | t ∈ H ∧ M.toCoxeterSystem.IsReflection t} = H

/-- Substitute conjugates of letters in the first presentation for the
letters of the second presentation. -/
def substitution {I J : Type*} (w : J → FreeGroup I) (i : J → I) :
    FreeGroup J →* FreeGroup I :=
  FreeGroup.lift (fun j => w j * FreeGroup.of (i j) * (w j)⁻¹)

/-- A conjugate of a letter evaluated using the first graph's presentation. -/
def wordReflection {I : Type*} (M : CoxeterMatrix I) (v : FreeGroup I) (a : I) : M.Group :=
  PresentedGroup.mk M.relationsSet (v * FreeGroup.of a * v⁻¹)

/-- Test a conjugate for membership and for the absence of any
distinct shortening reflection in the substituted words. -/
def WordCanonical {I J : Type*} (M : CoxeterMatrix I) (sub : FreeGroup J →* FreeGroup I)
    (v : FreeGroup I) (a : I) : Prop :=
  let mk := PresentedGroup.mk M.relationsSet
  let len := M.toCoxeterSystem.length
  let r := wordReflection M v a
  (∃ z, mk (sub z) = r) ∧
  ∀ (v' : FreeGroup I) (a' : I), (∃ z, mk (sub z) = wordReflection M v' a') →
    len (wordReflection M v' a' * r) < len r → wordReflection M v' a' = r

/-- The two presentation tests for a substitution. The normal closure test
checks all identities. The length test recognizes the canonical basis. -/
def WordCriterion {I J : Type*} (M : CoxeterMatrix I) (N : CoxeterMatrix J) : Prop :=
  ∃ (w : J → FreeGroup I) (i : J → I),
    let sub := substitution w i
    (Subgroup.normalClosure N.relationsSet =
      (Subgroup.normalClosure M.relationsSet).comap sub) ∧
    ∀ (v : FreeGroup I) (a : I),
      (∃ j, PresentedGroup.mk M.relationsSet (sub (FreeGroup.of j)) =
        wordReflection M v a) ↔ WordCanonical M sub v a

/-- The graph obtained by halving the edge at the distinguished vertex
`none` and replacing that vertex with a copy of its neighbour `a`. -/
def half {I : Type*} [DecidableEq I] (M : CoxeterMatrix (Option I))
    (a : I) (k : ℕ) (hk : k ≠ 1) : CoxeterMatrix (Option I) where
  M := Matrix.of fun i j =>
    match i, j with
    | none, none => 1
    | none, some j => if j = a then k else M (some a) (some j)
    | some i, none => if i = a then k else M (some a) (some i)
    | some i, some j => M (some i) (some j)
  isSymm := by
    apply Matrix.IsSymm.ext
    intro i j
    cases i <;> cases j <;> first | rfl | apply M.symmetric
  diagonal := by intro i; cases i <;> simp
  off_diagonal := by
    intro i j hij
    cases i with
    | none =>
      cases j with
      | none => exact (hij rfl).elim
      | some j =>
        change (if j = a then k else M (some a) (some j)) ≠ 1
        split
        · exact hk
        · rename_i h
          exact M.off_diagonal _ _ (by simpa [eq_comm] using h)
    | some i =>
      cases j with
      | none =>
        change (if i = a then k else M (some a) (some i)) ≠ 1
        split
        · exact hk
        · rename_i h
          exact M.off_diagonal _ _ (by simpa [eq_comm] using h)
      | some j => exact M.off_diagonal _ _ hij

/-- Index the type B path with its distinguished end last. -/
def typeB (n : ℕ) : CoxeterMatrix (Option (Fin (n + 1))) :=
  (CoxeterMatrix.B (n + 2)).reindex (finSuccEquivLast (n := n + 1))

/-- The simply labelled path with one more leaf at the penultimate
vertex. The two leaves have the same neighbour when the rank is at least three. -/
def typeD (n : ℕ) : CoxeterMatrix (Option (Fin (n + 1))) where
  M := Matrix.of fun i j =>
    match i, j with
    | none, none => 1
    | none, some j => if j.val + 1 = n then 3 else 2
    | some i, none => if i.val + 1 = n then 3 else 2
    | some i, some j => CoxeterMatrix.A (n + 1) i j
  isSymm := by
    apply Matrix.IsSymm.ext
    intro i j
    cases i <;> cases j <;> first | rfl | simpa only [Matrix.of_apply] using (CoxeterMatrix.A (n + 1)).symmetric _ _
  diagonal := by intro i; cases i <;> simp
  off_diagonal := by
    intro i j hij
    cases i <;> cases j
    · exact (hij rfl).elim
    · change (if _ then 3 else 2) ≠ 1
      split <;> decide
    · change (if _ then 3 else 2) ≠ 1
      split <;> decide
    · exact (CoxeterMatrix.A (n + 1)).off_diagonal _ _ (fun h => hij (congrArg some h))

theorem main :
    (∀ (I : Type u) (J : Type v) (M : CoxeterMatrix I) (N : CoxeterMatrix J),
      HasReflectionSubgroup M N ↔ WordCriterion M N) ∧
    (∀ (I : Type u) [DecidableEq I] (M : CoxeterMatrix (Option I))
      (a : I) (k : ℕ) (hk : k ≠ 1),
      M none (some a) = 2 * k →
      (∀ i, i ≠ a → M none (some i) = 2) →
      HasReflectionSubgroup M (half M a k hk)) ∧
    (∀ n, HasReflectionSubgroup (typeB n) (typeD n)) := by sorry

end OMA.S_mo_350656
