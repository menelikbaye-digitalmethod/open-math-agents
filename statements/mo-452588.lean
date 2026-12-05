import Mathlib.Algebra.Category.ModuleCat.ProjectiveDimension
import Mathlib.RingTheory.Ideal.Span
import Mathlib.Algebra.MvPolynomial.Variables
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.List.Sublists

/-!
# Projective dimension and restriction to a set of variables

Source: https://mathoverflow.net/questions/452588
Credit: @tewald2024

The first question uses variable support: every variable occurring in a
retained generator belongs to S. The second asks about proper induced
subgraphs, first for all graphs and then for forests. We use the ideal
as a module, so its Taylor basis in homological degree p has p+1 edges.
-/

namespace OMA.S_mo_452588

open CategoryTheory

abbrev Poly (K : Type) [Field K] (n : ℕ) := MvPolynomial (Fin n) K

def supportQuestion : Prop :=
  ∀ (K : Type) [Field K] (n r : ℕ) (f : Fin r → Poly K n) (S : Finset (Fin n)),
    (∀ i, f i ∉ Ideal.span (f '' {j | j ≠ i})) →
      projectiveDimension (ModuleCat.of (Poly K n)
        (Ideal.span (f '' {i | (f i).vars ⊆ S}))) ≤
      projectiveDimension (ModuleCat.of (Poly K n) (Ideal.span (Set.range f)))

abbrev Edge (n : ℕ) := Fin n × Fin n

def asGraph {n} (E : List (Edge n)) : SimpleGraph (Fin n) where
  Adj a b := a ≠ b ∧ ((a,b) ∈ E ∨ (b,a) ∈ E)
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

def support {n} (s : List (Edge n)) : Finset (Fin n) :=
  s.foldr (fun e t => insert e.1 (insert e.2 t)) ∅

def strand {n} (E : List (Edge n)) (W : Finset (Fin n)) (k : ℕ) :=
  E.sublists.filter (fun s => s.length == k && support s == W)

/-- A face of a Taylor simplex contributes its alternating sign when
its multidegree is unchanged after the deletion. The row and column
bases below have already been restricted to the same multidegree. -/
def coefficient {n} (K : Type) [Field K] (row col : List (Edge n)) : K :=
  let i := col.findIdx (fun e => e ∉ row)
  if i < col.length ∧ col.eraseIdx i = row then (-1 : K)^i else 0

/-- Gaussian elimination, recursing on the number of remaining columns.
After a pivot, its own row becomes zero and can remain in the matrix. -/
def rowRank {K : Type} [Field K] [DecidableEq K] : ℕ → List (List K) → ℕ
  | 0, _ => 0
  | k+1, rows =>
    match rows.find? (fun row => row.headD 0 != 0) with
    | none => rowRank k (rows.map List.tail)
    | some pivot =>
      1 + rowRank k (rows.map (fun row => List.zipWith
        (fun a b => a - (row.headD 0 / pivot.headD 0) * b) row.tail pivot.tail))

def boundaryRank {n} (K : Type) [Field K] [DecidableEq K]
    (rows cols : List (List (Edge n))) : ℕ :=
  rowRank cols.length (rows.map (fun row => cols.map (coefficient K row)))

/-- Nonvanishing in multidegree W after tensoring the Taylor resolution
with the residue field. Its three consecutive bases have sizes p, p+1
and p+2 in numbers of edges. -/
def betti {n} (K : Type) [Field K] [DecidableEq K]
    (E : List (Edge n)) (W : Finset (Fin n)) (p : ℕ) : Bool :=
  let mid := strand E W (p+1)
  decide (boundaryRank K (strand E W p) mid +
    boundaryRank K mid (strand E W (p+2)) < mid.length)

/-- The Taylor resolution bounds the ideal's homological degrees by
the number of generators minus one. All multidegrees are squarefree. -/
def topAtFull {n} (K : Type) [Field K] [DecidableEq K] (E : List (Edge n)) (p : ℕ) : Bool :=
  betti K E Finset.univ p &&
    (List.range E.length).all (fun q => q ≤ p ||
      decide (∀ W : Finset (Fin n), betti K E W q = false))

/-- Restricting to the variables W preserves precisely the Taylor strands
whose multidegrees are contained in W. Thus strict decrease for every
proper induced subgraph excludes every proper top-degree support. -/
def graphQuestion (forestsOnly : Bool) : Prop :=
  ∀ (K : Type) [Field K] [DecidableEq K] (n : ℕ) (E : List (Edge n)),
    E.Nodup → (∀ e ∈ E, e.1 < e.2) → (forestsOnly = true → (asGraph E).IsAcyclic) →
    ∀ p, topAtFull K E p = true →
      ∀ W : Finset (Fin n), W ≠ Finset.univ → betti K E W p = false

theorem main : supportQuestion ∧ graphQuestion false ∧ graphQuestion true := by
  sorry

end OMA.S_mo_452588
