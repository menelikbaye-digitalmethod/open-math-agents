import Mathlib

/-!
# Finding survivable paths with a set of vulnerable edges

Source: https://mathoverflow.net/questions/473158
Credit: @leyanpan

The question. Consider a graph `G = (V, E)` and a source-destination pair `(s, t)`. A set of
edges `E' ⊆ E` are vulnerable in the sense that at most `k` of them may fail. The problem is to
find a set of `(s, t)` paths of minimum total cost such that no matter which subset of `k` edges
in `E'` fail, at least one of the chosen paths is still functional. Question (1): is this
problem NP-hard? (Question (2), on approximation algorithms, is not a precise statement and is
not formalized.)

Conventions, each stated because the source leaves it implicit.
* Graphs are finite simple undirected graphs (the source writes `G = (V, E)` and speaks of
  edges); `(s, t)` paths are paths in Mathlib's sense (`SimpleGraph.Walk.IsPath`), and a
  "set of paths" is a finite set of distinct paths.
* Edges carry nonnegative integer costs (rational costs can be scaled), given by a symmetric
  cost matrix; the cost of a path is the sum of the costs of its edges, and the total cost of
  a set of paths is the sum of the costs of its paths (the reading used in the only answer on
  the page).
* A path is functional after a failure set `S ⊆ E'` with `|S| ≤ k` when it uses no edge of
  `S`. Requiring this for all failure sets of size at most `k` is the same as for those of
  size exactly `min k |E'|`, since a path avoiding a set avoids its subsets.
* `k` is part of the input. NP-hardness refers to the decision version of the optimisation
  problem: given the instance and a budget `B`, is there a feasible set of paths of total cost
  at most `B`? It is NP-hardness under polynomial-time many-one reductions on binary strings,
  with Mathlib's `Turing.TM2ComputableInPolyTime` and finite stack alphabets.
* Instances are encoded as binary strings: the order `n`, then the adjacency matrix and the
  vulnerability matrix (row-major, diagonal included), then the cost matrix, then `s`, `t`,
  `k` and `B`. Every number is written in binary as a self-delimiting block (each payload bit
  is preceded by `true`, the block ends with `false`). A string that encodes no instance is a
  NO instance.
* `main` is the affirmative answer to question (1).
-/

namespace OMA.S_mo_473158

/-- An instance: a graph on `Fin n`, its vulnerable edges (marked by a symmetric Boolean matrix,
read only on edges), symmetric nonnegative integer edge costs, the terminals, the number `k` of
failures and the budget. -/
structure Instance where
  n : ℕ
  G : SimpleGraph (Fin n)
  vulnerable : Fin n → Fin n → Bool
  vulnerable_symm : ∀ u v, vulnerable u v = vulnerable v u
  cost : Fin n → Fin n → ℕ
  cost_symm : ∀ u v, cost u v = cost v u
  s : Fin n
  t : Fin n
  k : ℕ
  budget : ℕ

/-- The cost of a walk: the sum of the costs of its edges. -/
def walkCost (I : Instance) {u v : Fin I.n} (p : I.G.Walk u v) : ℕ :=
  (p.darts.map fun d => I.cost d.fst d.snd).sum

/-- A set of failing edges: at most `k` vulnerable edges of `G`. -/
def IsFailureSet (I : Instance) (S : Finset (Sym2 (Fin I.n))) : Prop :=
  S.card ≤ I.k ∧ ∀ u v : Fin I.n, s(u, v) ∈ S → I.G.Adj u v ∧ I.vulnerable u v = true

/-- YES instances of the decision version: a set of `(s, t)` paths of total cost at most the
budget such that every failure set leaves one of the paths intact. -/
def Feasible (I : Instance) : Prop :=
  ∃ P : Finset (I.G.Walk I.s I.t),
    (∀ p ∈ P, p.IsPath) ∧
    (∑ p ∈ P, walkCost I p) ≤ I.budget ∧
    ∀ S : Finset (Sym2 (Fin I.n)), IsFailureSet I S →
      ∃ p ∈ P, ∀ e ∈ p.edges, e ∉ S

/-- A self-delimiting block: each payload bit `b` becomes `true, b`, and the block ends with
`false`. -/
def delimit (bits : List Bool) : List Bool :=
  bits.flatMap (fun b => [true, b]) ++ [false]

/-- A natural number in binary, as a self-delimiting block. -/
def encodeNat (m : ℕ) : List Bool := delimit m.bits

/-- The binary encoding of an instance. -/
noncomputable def encode (I : Instance) : List Bool := by
  classical
  exact encodeNat I.n ++
    ((List.finRange I.n).flatMap fun u => (List.finRange I.n).map fun v => decide (I.G.Adj u v)) ++
    ((List.finRange I.n).flatMap fun u => (List.finRange I.n).map fun v => I.vulnerable u v) ++
    ((List.finRange I.n).flatMap fun u => (List.finRange I.n).flatMap fun v =>
      encodeNat (I.cost u v)) ++
    encodeNat I.s.val ++ encodeNat I.t.val ++ encodeNat I.k ++ encodeNat I.budget

/-- The decision language. -/
def SurvivablePaths (input : List Bool) : Prop :=
  ∃ I : Instance, encode I = input ∧ Feasible I

/-- Polynomial-time computation using only finite stack alphabets. -/
def PolyTime {α β : Type} (input : α → List Bool) (output : β → List Bool)
    (f : α → β) : Prop :=
  ∃ machine : Turing.TM2ComputableInPolyTime input output f,
    ∀ s, Finite (machine.tm.Γ s)

/-- Prefix the input with a unary length so the following witness can be decoded. -/
def encodePair (p : List Bool × List Bool) : List Bool :=
  List.replicate p.1.length true ++ [false] ++ p.1 ++ p.2

/-- A language has polynomial-length witnesses and a polynomial-time verifier. -/
def InNP (L : List Bool → Prop) : Prop :=
  ∃ (bound : Polynomial ℕ) (verify : List Bool × List Bool → Bool),
    PolyTime encodePair (fun b => [b]) verify ∧
    ∀ x, L x ↔ ∃ w : List Bool, w.length ≤ bound.eval x.length ∧ verify (x, w) = true

/-- Every NP language has a polynomial-time many-one reduction to this language. -/
def NPHard (L : List Bool → Prop) : Prop :=
  ∀ P : List Bool → Prop, InNP P →
    ∃ reduce : List Bool → List Bool, PolyTime id id reduce ∧
      ∀ input, P input ↔ L (reduce input)

/-- The affirmative answer to question (1): the survivable paths problem is NP-hard. -/
theorem main : NPHard SurvivablePaths := by
  sorry

end OMA.S_mo_473158
