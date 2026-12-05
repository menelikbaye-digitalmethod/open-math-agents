import Mathlib

/-!
# The edge-triple partition problem on cubic graphs

Source: https://mathoverflow.net/questions/43679
Credit: @SantaDemolisher

The decision threshold is inclusive, as in the displayed input/question and the term
"upper bound". The question asks whether this restricted decision problem is NP-complete.
Graphs are finite, simple and undirected. Each edge is stored once, smaller endpoint first.
A triple costs the number of vertices incident to its three edges, including when disconnected.
-/

namespace OMA.S_mo_43679

abbrev Bits := List Bool

abbrev Edge (n : ℕ) := Fin n × Fin n

def incidentVertices {n : ℕ} (part : Finset (Edge n)) : Finset (Fin n) :=
  part.image Prod.fst ∪ part.image Prod.snd

def cubic {n : ℕ} (edges : Finset (Edge n)) : Prop :=
  (∀ e ∈ edges, e.1 < e.2) ∧
  ∀ v : Fin n, (edges.filter (fun e => e.1 = v ∨ e.2 = v)).card = 3

def admitsPartition {n : ℕ} (edges : Finset (Edge n)) (t : ℕ) : Prop :=
  ∃ parts : Finset (Finset (Edge n)),
    (∀ p ∈ parts, p.card = 3) ∧
    (∀ p ∈ parts, ∀ q ∈ parts, p ≠ q → Disjoint p q) ∧
    parts.biUnion id = edges ∧ (∑ p ∈ parts, (incidentVertices p).card) ≤ t

/-- A self-delimiting length prefix for the first of two bit strings. -/
def frame (x : Bits) : Bits := List.replicate x.length true ++ [false] ++ x

/-- Dimension, row-major adjacency bits (upper triangle), and binary threshold. -/
def encode (n : ℕ) (edges : Finset (Edge n)) (t : ℕ) : Bits :=
  frame n.bits ++ (List.ofFn (fun i : Fin n =>
    List.ofFn (fun j : Fin n => decide ((i, j) ∈ edges)))).flatten ++ t.bits

def yesInstances : Set Bits :=
  {x | ∃ (n : ℕ) (edges : Finset (Edge n)) (t : ℕ),
    x = encode n edges t ∧ cubic edges ∧ admitsPartition edges t}

def poly {α β : Type} (a : α → Bits) (b : β → Bits) (f : α → β) : Prop :=
  Nonempty (Turing.TM2ComputableInPolyTime a b f)

def inNP (L : Set Bits) : Prop :=
  ∃ (verify : Bits × Bits → Bool) (c k : ℕ),
    poly (fun p => frame p.1 ++ p.2) (fun b => [b]) verify ∧
    ∀ x, x ∈ L ↔ ∃ w : Bits, w.length ≤ c * (x.length + 1) ^ k ∧ verify (x, w) = true

theorem main : inNP yesInstances ∧
    ∀ L : Set Bits, inNP L → ∃ f : Bits → Bits,
      poly id id f ∧ ∀ x, x ∈ L ↔ f x ∈ yesInstances := by
  sorry

end OMA.S_mo_43679
