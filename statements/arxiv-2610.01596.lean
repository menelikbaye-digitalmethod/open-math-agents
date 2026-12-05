import Mathlib

/-!
# Monotone simplification of petal diagrams of the unknot

Source: https://arxiv.org/abs/2610.01596
Credit: @marcusbuffett

Words are represented up to cyclic rotation by starting at the unique zero.
Following Sections 2 and 3, the one-petal word represents the unknot, and
reachability by the petal moves characterizes equality of knot types. The
allowed moves include both height symmetries R and S. We state the question
using the paper's bounded-length notion of simplification, which
allows an increase after a decrease provided the initial length is never
exceeded.
-/

namespace OMA.S_arxiv_2610_01596

abbrev Word := List ℕ

def normalized (p : Word) : Word := p.rotate (p.idxOf 0)

def valid (p : Word) : Prop :=
  p.length % 2 = 1 ∧ p.head? = some 0 ∧ p.Perm (List.range p.length)

def deletions (p : Word) : List Word :=
  (List.range p.length).filterMap fun i =>
    match p.rotate i with
    | a :: b :: t =>
      if a+1 = b ∨ b+1 = a then
        some (normalized (t.map fun x => if x > min a b then x-2 else x))
      else none
    | _ => none

def pairs (s : Word) : List (ℕ × ℕ) :=
  match s with
  | a :: b :: t => (min a b, max a b) :: pairs t
  | _ => []

def swap (x a : ℕ) : ℕ := if x = a then a+1 else if x = a+1 then a else x

def exchanges (p : Word) : List Word :=
  (List.range p.length).flatMap fun b =>
    let ps := pairs ((p.rotate (b+1)).take (p.length-1))
    ps.filterMap fun outer =>
      let m := outer.1
      let w := outer.2 - 1
      if m+2 ≤ w ∧ (m+1,w) ∈ ps ∧
          ps.all (fun e => decide (m+2 ≤ e.1 ∧ e.1 < w) == decide (m+2 ≤ e.2 ∧ e.2 < w)) then
        some (normalized (p.map fun x => swap (swap x m) w))
      else none

def sameOrSmaller (p : Word) : List Word :=
  deletions p ++ exchanges p ++
    [normalized (p.map fun x => (x+1) % p.length),
     normalized (p.reverse.map fun x => p.length-1-x)]

def step (p q : Word) : Prop :=
  valid q ∧ (q ∈ sameOrSmaller p ∨ (q.length = p.length+2 ∧ p ∈ deletions q))

theorem main : ∀ p : Word, valid p → Relation.ReflTransGen step p [0] →
    Relation.ReflTransGen (fun a b => step a b ∧ b.length ≤ p.length) p [0] := by sorry

end OMA.S_arxiv_2610_01596
