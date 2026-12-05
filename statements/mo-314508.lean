import Mathlib

/-!
# Karp hardness of two cycles whose lengths differ by one

Source: https://mathoverflow.net/questions/314508
Credit: @leyanpan

T. D. Nguyen asks whether the following decision problem is NP-complete.

NEARLY-EQUAL-CYCLE-PAIR. Input: an undirected graph `G`. Output: YES if `G` has two (simple)
cycles whose lengths differ by `1`, otherwise NO.

Conventions.
* Graphs are finite simple graphs. A simple cycle is a closed walk with at least three edges
  that repeats no vertex except its endpoints (Mathlib's `SimpleGraph.Walk.IsCycle`). Two
  cycles whose lengths differ by one are automatically distinct, and they may share vertices
  and edges, since the source puts no further restriction on them.
* The input is an explicit row-major binary adjacency matrix, diagonal included, so its
  length is the square of the order. A string that encodes no graph is a NO instance.
* NP-completeness ("Karp hardness" in the title) is membership in NP, with a polynomial-length
  witness checked by a polynomial-time verifier, together with NP-hardness under
  polynomial-time many-one reductions on binary strings. Polynomial time is Mathlib's
  `Turing.TM2ComputableInPolyTime` with finite stack alphabets.
* `main` is the affirmative answer to the source's question. Whether it is true is open.
-/

namespace OMA.S_mo_314508

/-- `G` has two simple cycles whose lengths differ by one. -/
def HasNearlyEqualCyclePair {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∃ (u v : Fin n) (c : G.Walk u u) (d : G.Walk v v),
    c.IsCycle ∧ d.IsCycle ∧ d.length = c.length + 1

/-- Include every entry of the adjacency matrix, including its diagonal. -/
noncomputable def encodeGraph {n : ℕ} (G : SimpleGraph (Fin n)) : List Bool := by
  classical
  exact (List.finRange n).flatMap fun u =>
    (List.finRange n).map fun v => decide (G.Adj u v)

/-- The language NEARLY-EQUAL-CYCLE-PAIR. -/
def NearlyEqualCyclePair (input : List Bool) : Prop :=
  ∃ (n : ℕ) (G : SimpleGraph (Fin n)), encodeGraph G = input ∧ HasNearlyEqualCyclePair G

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

/-- The affirmative answer: NEARLY-EQUAL-CYCLE-PAIR is NP-complete. -/
theorem main : InNP NearlyEqualCyclePair ∧ NPHard NearlyEqualCyclePair := by
  sorry

end OMA.S_mo_314508
