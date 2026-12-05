import Mathlib

namespace OMA.S_mo_447117

universe u

abbrev Space (K : Type u) [Field K] (n : ℕ) := Fin n → AlgebraicClosure K

structure FullFlag (K : Type u) [Field K] (n : ℕ) where
  space : Fin (n + 1) → Submodule (AlgebraicClosure K) (Space K n)
  increasing : Monotone space
  dimension : ∀ i, Module.finrank (AlgebraicClosure K) (space i) = i.val

def InRelativePosition {K : Type u} [Field K] {n : ℕ}
    (F₁ F₂ : FullFlag K n) (w : Equiv.Perm (Fin n)) : Prop :=
  ∀ i j : Fin (n + 1),
    Module.finrank (AlgebraicClosure K) ↥(F₁.space i ⊓ F₂.space j) =
      (Finset.univ.filter (fun p : Fin n => p.val < j.val ∧ (w p).val < i.val)).card

abbrev Tableau := List (List ℕ)

def IsStandard (n : ℕ) (T : Tableau) : Prop :=
  (∀ row ∈ T, row ≠ [] ∧ row.Pairwise (· < ·)) ∧
  T.Pairwise (fun upper lower =>
    ∀ (j : ℕ) (h : j < lower.length), ∃ h' : j < upper.length, upper[j] < lower[j]) ∧
  T.flatten.Nodup ∧
  ∀ a : ℕ, a ∈ T.flatten ↔ 1 ≤ a ∧ a ≤ n

def FixedBy {K : Type u} [Field K] {n : ℕ} (F : FullFlag K n)
    (g : Space K n ≃ₗ[AlgebraicClosure K] Space K n) : Prop :=
  ∀ i, (F.space i).map g.toLinearMap = F.space i

def HasTableau {K : Type u} [Field K] {n : ℕ} (F : FullFlag K n)
    (N : Module.End (AlgebraicClosure K) (Space K n)) (T : Tableau) : Prop :=
  IsStandard n T ∧
  ∀ (i : Fin (n + 1)) (k : ℕ),
    Module.finrank (AlgebraicClosure K) ↥(F.space i ⊓ LinearMap.ker (N ^ k)) =
      ((T.map (fun row => min k (row.countP (fun a => a ≤ i.val)))).sum)

def insertInRow (a : ℕ) : List ℕ → List ℕ × Option ℕ
  | [] => ([a], none)
  | b :: row =>
    if a < b then (a :: row, some b)
    else
      let (rowAfter, bumped) := insertInRow a row
      (b :: rowAfter, bumped)

def rowInsert (a : ℕ) : Tableau → Tableau × ℕ
  | [] => ([[a]], 0)
  | row :: rows =>
    match insertInRow a row with
    | (rowAfter, none) => (rowAfter :: rows, 0)
    | (rowAfter, some bumped) =>
      let (rowsAfter, addedRow) := rowInsert bumped rows
      (rowAfter :: rowsAfter, addedRow + 1)

def robinsonSchensted {n : ℕ} (w : Equiv.Perm (Fin n)) : Tableau × Tableau :=
  (List.finRange n).foldl (fun (P, Q) j =>
    let (PAfter, row) := rowInsert ((w j).val + 1) P
    let QAfter :=
      if row = Q.length then Q ++ [[j.val + 1]]
      else Q.modify row (fun entries => entries ++ [j.val + 1])
    (PAfter, QAfter)) ([], [])

/--
Source is EJB's question at https://mathoverflow.net/questions/447117.

The first question asks whether two Borels have relative position w exactly when
Steinberg's Robinson–Schensted permutation for their tableaux is w.

The setup specifies GL_n over the algebraic closure of a finite field and gives its
Weyl group as S₃. The statement retains the parameter n and the stated isomorphism,
which forces n = 3, consistent with EJB's linked example.
https://mathoverflow.net/questions/447030

The Borel subgroups in X are represented by their complete flags. The orbit of
(B⁺, w B⁺ w⁻¹) is expressed by the dimensions of intersections between flag subspaces.
For a basis adapted to this pair, the second flag takes the basis vectors of the first
in the order w(1), …, w(n). Permutation indices are zero-based in Lean and tableau
entries start at 1.

EJB invokes Steinberg's article for the tableaux and describes the flags fixed by u.
Following the point-to-tableau assignment in §1 of the article, u is a common unipotent
fixing both flags. Its nilpotent part is N = u − 1. The subtableau on entries at most i
has the Jordan shape of N on the i-th flag subspace. The dimensions of the kernels of
the powers on that subspace specify the Jordan shape. For the article's permutation
w(T₁,T₂), forward row insertion on the word of w yields the insertion tableau T₁
and the recording tableau T₂, the inverse of the reverse insertion in the article.
https://doi.org/10.1016/0021-8693(88)90177-9

Not stated here: the follow-up about identifying generic points of irreducible
components with Borels asks for an explanation of the correspondence.

Controls. The Lean insertion outputs were compared with independent reverse
insertion for all six permutations of size 3 and Steinberg's example 45132.
Over F₂, with N(e₂) = e₁ and N(e₁) = N(e₃) = 0, take the flags with common line
⟨e₁⟩ and planes ⟨e₁,e₂⟩ and ⟨e₁,e₂+e₃⟩. Their subspace kernel dimensions give
rows [1,2] and [3] for both. The intersection dimensions give the permutation
132 for the distinct pair and 123 for the first flag paired with itself.
Both Robinson–Schensted outputs have rows [1,2] and [3] for 132 and a single
row [1,2,3] for 123. All dimensions used in this comparison are preserved
over the algebraic closure.
-/
theorem main :
    ∀ (K : Type u) [Field K] [Finite K] (n : ℕ)
      (hW : Nonempty (Equiv.Perm (Fin n) ≃* Equiv.Perm (Fin 3)))
      (g : Space K n ≃ₗ[AlgebraicClosure K] Space K n) (hg : IsNilpotent (g.toLinearMap - 1))
      (F₁ F₂ : FullFlag K n) (h₁ : FixedBy F₁ g) (h₂ : FixedBy F₂ g)
      (T₁ T₂ : Tableau) (hT₁ : HasTableau F₁ (g.toLinearMap - 1) T₁)
      (hT₂ : HasTableau F₂ (g.toLinearMap - 1) T₂) (w : Equiv.Perm (Fin n)),
      InRelativePosition F₁ F₂ w ↔ robinsonSchensted w = (T₁, T₂) := by
  sorry

end OMA.S_mo_447117
