import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fin.Basic

/-!
# Deciding existence of an f-factor by reduction to perfect matching

Source: Morteza, https://mathoverflow.net/questions/186131 (3 November 2014).
Credit: @DanielSiwecki

The source asks for a polynomial-time decision algorithm for existence of
an f-factor in a finite graph. The answers point to polynomial-time
matching algorithms (including Hell and Kirkpatrick). We formalize the
explicit incidence-and-slot reduction to perfect matching, giving a
polynomial-size instance of that known polynomial-time problem.

For every oriented edge (u,v) create an incidence vertex. Join opposite
incidences of each edge. At each u create f(u) slot vertices, and join
all those slots to the incidences at u. An unused edge matches its two
incidences to each other; a selected edge matches both incidences to
slots at the respective endpoints. Thus perfect matchings correspond to
f-factors, with arbitrary bijections between selected incidences and slots.

The Boolean adjacency matrix represents a simple undirected graph.
There are at most 2*n^2 positions in the gadget; inactive positions are
ignored (or represented as fixed points of the matching involution).
The gadget adjacency matrix is constructible by scanning at most 4*n^4
pairs of positions, and f(u)>n can immediately be rejected. This is a
polynomial-size explicit reduction; the matching runtime theorem itself
is not formalized here. The theorem is left for verification after review.
-/

namespace OMA.S_mo_186131

abbrev Graph (n : Nat) := Fin n -> Fin n -> Bool
abbrev Vertex (n : Nat) := Fin n × Fin n × Bool

def simple (n : Nat) (G : Graph n) : Prop :=
  (forall u v, G u v = G v u) /\ (forall u, G u u = false)

def hasFactor (n : Nat) (G : Graph n) (f : Fin n -> Nat) : Prop :=
  exists H : Graph n, simple n H /\
    (forall u v, H u v = true -> G u v = true) /\
    forall u, (Finset.univ.filter (fun v => H u v = true)).card = f u

def active (n : Nat) (G : Graph n) (f : Fin n -> Nat) : Vertex n -> Bool
  | (u, v, false) => G u v
  | (u, i, true) => decide (i.val < f u)

def gadgetAdj (n : Nat) (G : Graph n) (f : Fin n -> Nat)
    (a b : Vertex n) : Bool :=
  active n G f a && active n G f b &&
    (match a, b with
     | (u, v, false), (w, z, false) => decide (u = z /\ v = w)
     | (u, _, false), (w, _, true) => decide (u = w)
     | (u, _, true), (w, _, false) => decide (u = w)
     | (_, _, true), (_, _, true) => false)

def gadgetHasMatching (n : Nat) (G : Graph n) (f : Fin n -> Nat) : Prop :=
  exists mate : Vertex n -> Vertex n,
    (forall a, mate (mate a) = a) /\
    forall a, if active n G f a then
      gadgetAdj n G f a (mate a) = true
    else mate a = a

theorem main : forall (n : Nat) (G : Graph n) (f : Fin n -> Nat),
    simple n G ->
    (hasFactor n G f <->
      (forall u, f u <= n) /\ gadgetHasMatching n G f) := by
  sorry

end OMA.S_mo_186131