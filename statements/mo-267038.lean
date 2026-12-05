import Mathlib

/-!
# Extending a partition into three-edge paths in a bridgeless cubic graph

Source: https://mathoverflow.net/questions/267038
Credit: @leyanpan

Each prescribed path has four distinct vertices. The partition uses their
unordered edge sets, so reversing a path or repeating it has no effect.
The binary encoding consists of the vertex count in unary, a separator,
the adjacency matrix, and four one-hot vertex labels per prescribed path.
-/

namespace OMA.S_mo_267038

def pathEdges {n : ℕ} (a : Fin 4 → Fin n) : Finset (Sym2 (Fin n)) :=
  {s(a 0, a 1), s(a 1, a 2), s(a 2, a 3)}

def IsPath {n : ℕ} (G : SimpleGraph (Fin n)) (a : Fin 4 → Fin n) : Prop :=
  Function.Injective a ∧ G.Adj (a 0) (a 1) ∧ G.Adj (a 1) (a 2) ∧ G.Adj (a 2) (a 3)

def Extends {n : ℕ} (G : SimpleGraph (Fin n)) (paths : List (Fin 4 → Fin n)) : Prop :=
  ∃ parts : Finset (Finset (Sym2 (Fin n))),
    (∀ a ∈ paths, IsPath G a ∧ pathEdges a ∈ parts) ∧
    (∀ P ∈ parts, ∃ a, IsPath G a ∧ P = pathEdges a) ∧
    (∀ e ∈ G.edgeSet, ∃! P, P ∈ parts ∧ e ∈ P)

noncomputable def encode {n : ℕ} (G : SimpleGraph (Fin n))
    (paths : List (Fin 4 → Fin n)) : List Bool := by
  classical
  exact List.replicate n true ++ [false] ++
    ((List.finRange n).flatMap fun u => (List.finRange n).map fun v => decide (G.Adj u v)) ++
    (paths.flatMap fun a => (List.finRange 4).flatMap fun i =>
      (List.finRange n).map fun v => decide (v = a i))

def Recognition (input : List Bool) : Prop :=
  ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (paths : List (Fin 4 → Fin n)),
    encode G paths = input ∧ (∀ v, (G.neighborSet v).ncard = 3) ∧
    (∀ e ∈ G.edgeSet, ¬G.IsBridge e) ∧ Extends G paths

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

/-- The affirmative answer to the NP-completeness question. -/
theorem main : InNP Recognition ∧ NPHard Recognition := by
  sorry

end OMA.S_mo_267038
