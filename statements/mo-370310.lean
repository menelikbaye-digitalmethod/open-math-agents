import Mathlib

/-!
# Two internally disjoint paths covering two time periods

Source: https://mathoverflow.net/questions/370310
Credit: @romechenko

The two endpoints are shared and all other vertices must be disjoint.
An explicit reduction from 3-SAT uses variable chains in the first
period and clause chains in the second. The two paths can intersect
only at literal occurrences, apart from their required endpoints.
-/

namespace OMA.S_mo_370310

inductive Vertex (v c : ℕ)
  | start
  | finish
  | variable (i : Fin (v + 1))
  | clause (j : Fin (c + 1))
  | occurrence (j : Fin c) (i : Fin 3)
  deriving DecidableEq

abbrev Formula (v c : ℕ) := Fin c → Fin 3 → Fin v × Bool

def HasEdge {V : Type*} (path : List V) (x y : V) : Prop :=
  x ≠ y ∧ ((x, y) ∈ path.zip path.tail ∨ (y, x) ∈ path.zip path.tail)

def variableChain {v c : ℕ} (F : Formula v c) (i : Fin v) (b : Bool) :
    List (Vertex v c) :=
  let occurrences := (List.finRange c).flatMap (fun j =>
    ((List.finRange 3).filter fun k => F j k == (i, b)).map (Vertex.occurrence j))
  [Vertex.variable i.castSucc] ++ occurrences ++ [Vertex.variable i.succ]

def clauseChain {v c : ℕ} (j : Fin c) (k : Fin 3) : List (Vertex v c) :=
  [Vertex.clause j.castSucc, Vertex.occurrence j k, Vertex.clause j.succ]

def available {v c : ℕ} (F : Formula v c) (period : Bool)
    (x y : Vertex v c) : Prop :=
  if period then
    HasEdge [Vertex.start, Vertex.clause 0] x y ∨
    HasEdge [Vertex.clause (Fin.last c), Vertex.finish] x y ∨
    ∃ j k, HasEdge (clauseChain j k) x y
  else
    HasEdge [Vertex.start, Vertex.variable 0] x y ∨
    HasEdge [Vertex.variable (Fin.last v), Vertex.finish] x y ∨
    ∃ i b, HasEdge (variableChain F i b) x y

def Valid {v c : ℕ} (F : Formula v c) (period : Bool) (p : List (Vertex v c)) : Prop :=
  p.Nodup ∧ p.head? = some Vertex.start ∧ p.getLast? = some Vertex.finish ∧
    ∀ e ∈ p.zip p.tail, available F period e.1 e.2

def DisjointInside {v c : ℕ} (p q : List (Vertex v c)) : Prop :=
  ∀ x ∈ p, x ∈ q → x = Vertex.start ∨ x = Vertex.finish

def Satisfiable {v c : ℕ} (F : Formula v c) : Prop :=
  ∃ assignment : Fin v → Bool, ∀ j, ∃ k, assignment (F j k).1 = (F j k).2

theorem main :
    ∀ (v c : ℕ) (F : Formula v c),
      (¬ ∃ p, ∀ period : Bool, Valid F period p) ∧
      (Satisfiable F ↔
        ∃ p q, DisjointInside p q ∧ ∀ period : Bool, Valid F period p ∨ Valid F period q) := by
  sorry

end OMA.S_mo_370310
