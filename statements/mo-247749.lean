import Mathlib.Data.Fin.Embedding
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Sym.Sym2
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.GroupAction.SubMulAction
import Mathlib.Logic.Equiv.Fintype
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Counting graphs according to recursion depth

Source: https://mathoverflow.net/questions/247749

The general counting technique uses Burnside's lemma on each level of a finitely branching
recursion. The seed set and the successor rule are invariant under relabeling by a finite group.
A level is computed by taking the union of the successors at the previous level. Averaging the
numbers of fixed states over the relabeling group gives the number of unlabeled states.

In the example, an edge is an unordered pair, with equal endpoints allowed, and a graph is a
multiset of edges. Its vertices are the endpoints that occur. No isolated vertices arise in the
construction. A split removes one copy of the chosen edge, joins both old endpoints to a fresh
vertex, and adds one edge from the fresh vertex to any vertex, including itself.
The starting loop is at depth zero. At depth `n` a palette of `n + 1` labels suffices.
Permutations of the palette implement isomorphism on the vertices in use.
-/

namespace OMA.S_mo_247749

open scoped BigOperators
open Sym2

/-- Reachability in exactly the specified number of operations. -/
def Reach {X : Type*} (seed : X → Prop) (step : X → X → Prop) : ℕ → X → Prop
  | 0, x => seed x
  | n + 1, x => ∃ y, Reach seed step n y ∧ step y x

/-- The relabeling classes of the states reached at a given depth. -/
def Classes (G : Type*) {X : Type*} [Group G] [MulAction G X]
    (seed : X → Prop) (step : X → X → Prop) (n : ℕ) :=
  {q : Quotient (MulAction.orbitRel G X) //
    ∃ x, Reach seed step n x ∧ Quotient.mk (MulAction.orbitRel G X) x = q}

/-- Compute the finite set of states at a level by taking a union of successor sets. -/
def level {X : Type*} [DecidableEq X] (seed : Finset X) (next : X → Finset X) :
    ℕ → Finset X
  | 0 => seed
  | n + 1 => (level seed next n).biUnion next

/-- Average the fixed-state counts of the permutations. -/
def orbitCount (G : Type*) {X : Type*} [Group G] [Fintype G] [MulAction G X]
    [DecidableEq X] (seed : Finset X) (next : X → Finset X) (n : ℕ) : ℕ :=
  (∑ g : G, ((level seed next n).filter fun x => g • x = x).card) / Fintype.card G

/-- Parallel edges are represented by repeated occurrences in the multiset. -/
abbrev Graph (V : Type*) := Multiset (Sym2 V)

def Incident {V : Type*} (M : Graph V) (v : V) : Prop :=
  ∃ e ∈ M, v ∈ e

def vertices {V : Type*} [DecidableEq V] (M : Graph V) : Finset V :=
  M.toFinset.biUnion Sym2.toFinset

def Loop {V : Type*} (M : Graph V) : Prop :=
  ∃ v : V, M = {s(v, v)}

def split {V : Type*} [DecidableEq V] (M : Graph V) (e : Sym2 V) (v w : V) : Graph V :=
  s(v, w) ::ₘ (e.toMultiset.map (fun u => s(u, v)) + M.erase e)

def GraphStep {V : Type*} [DecidableEq V] (M H : Graph V) : Prop :=
  (∃ u v, Incident M u ∧ Incident M v ∧ H = s(u, v) ::ₘ M) ∨
  ∃ e ∈ M, ∃ v w, ¬ Incident M v ∧ (Incident M w ∨ w = v) ∧ H = split M e v w

def relabel {V W : Type*} (f : V → W) (M : Graph V) : Graph W :=
  M.map (Sym2.map f)

instance {V : Type*} : MulAction (Equiv.Perm V) (Graph V) where
  smul g M := relabel g M
  one_smul M := by
    change M.map (Sym2.map id) = M
    simp
  mul_smul g h M := by
    change M.map (Sym2.map (g ∘ h)) = (M.map (Sym2.map h)).map (Sym2.map g)
    rw [Multiset.map_map, Sym2.map_comp]

/-- Enumerate the starting loop at each possible label. -/
def graphSeed (V : Type*) [Fintype V] [DecidableEq V] : Finset (Graph V) :=
  Finset.univ.image fun v => {s(v, v)}

/-- Enumerate one-step successors with the given finite palette of labels. -/
def graphNext {V : Type*} [Fintype V] [DecidableEq V] (M : Graph V) : Finset (Graph V) :=
  ((vertices M).biUnion fun u => (vertices M).image fun v => s(u, v) ::ₘ M) ∪
    (M.toFinset.biUnion fun e =>
      (Finset.univ \ vertices M).biUnion fun v =>
        (insert v (vertices M)).image (split M e v))

/-- The general fixed-state formula, its application, and sufficiency of the finite palette. -/
theorem main :
    (∀ (G : Type*) (X : Type*) [Group G] [Fintype G] [MulAction G X] [DecidableEq X]
      (seed : Finset X) (next : X → Finset X),
      (∀ (g : G) x, x ∈ seed → g • x ∈ seed) →
      (∀ (g : G) x y, y ∈ next x → g • y ∈ next (g • x)) →
      ∀ n, Nat.card (Classes G (fun x => x ∈ seed) (fun x y => y ∈ next x) n) =
        orbitCount G seed next n) ∧
    (∀ n, Nat.card (Classes (Equiv.Perm (Fin (n + 1)))
      (X := Graph (Fin (n + 1))) Loop GraphStep n) =
      orbitCount (Equiv.Perm (Fin (n + 1))) (graphSeed (Fin (n + 1))) graphNext n) ∧
    (∀ (V : Type*) [DecidableEq V] n (M : Graph V), Reach Loop GraphStep n M →
      ∃ f : V → Fin (n + 1), Set.InjOn f {v | Incident M v} ∧
        Reach Loop GraphStep n (relabel f M)) ∧
    (∀ (V : Type*) [Fintype V] [DecidableEq V] (M H : Graph V),
      (∃ f : V → V, Set.InjOn f {v | Incident M v} ∧ relabel f M = H) ↔
        ∃ g : Equiv.Perm V, g • M = H) := by sorry

end OMA.S_mo_247749
