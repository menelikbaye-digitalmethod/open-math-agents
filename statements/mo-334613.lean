import Mathlib

/-! # Implicit edge weights and minimum spanning trees
Source: https://mathoverflow.net/questions/334613
Credit: @Venkat-RJ (Venkateshwar Reddy Jambula, with Codex assistance).

Manfred Weis asks about computing an MST without storing the complete graph and
suggests that a degree bound licenses truncation to that many nearest neighbors.
We state existence and optimality for the implicit-weight Prim construction, the
sharp general threshold for retaining nearest-neighbor lists, and the concrete
failure of the proposed six-neighbor cutoff on fourteen collinear points.
All edge weights in the algorithm may be signed or tied. Undirected edges have
arbitrarily oriented stored representatives. A tree is a spanning edge set of
least cardinality, and an MST minimizes total weight among such sets.
-/

namespace OMA.S_mo_334613
open Finset

/-- At each vertex, choose k distinct other vertices of smallest weight.
Equal weights may be resolved independently at different vertices. -/
def Nearest {V W : Type*} [LE W] (w : V → V → W) (k : ℕ) (N : V → Finset V) : Prop :=
  ∀ x, x ∉ N x ∧ (N x).card = k ∧
    ∀ y ∈ N x, ∀ z, z ≠ x → z ∉ N x → w x y ≤ w x z

def Kept {V : Type*} (N : V → Finset V) (x y : V) : Prop := y ∈ N x ∨ x ∈ N y


/-- Coordinates of an edge in this finite set may be listed in either order. -/
def Closed {V : Type*} (E : Finset (V × V)) (P : V → Prop) :=
  ∀ x y, (x,y) ∈ E → (P x ↔ P y)

def Linked {V : Type*} (E : Finset (V × V)) (x y : V) :=
  ∀ P, Closed E P → (P x ↔ P y)

def Spans {V : Type*} (E : Finset (V × V)) := ∀ x y, Linked E x y

/-- Weight of a finite set of undirected edges as stored with arbitrary orientations. -/
noncomputable def cost {V : Type*} (w : V → V → ℝ) (E : Finset (V × V)) :=
  ∑ e ∈ E, w e.1 e.2


/-- A Prim trace records only the chosen edges and the vertices already visited. -/
inductive Prim {V : Type*} [DecidableEq V] (w : V → V → ℝ) (root : V) :
    Finset V → Finset (V × V) → Prop
  | start : Prim w root {root} ∅
  | step {S F a b} (prev : Prim w root S F) (ha : a ∈ S) (hb : b ∉ S)
      (light : ∀ x ∈ S, ∀ y ∉ S, w a b ≤ w x y) : Prim w root (insert b S) (insert (a,b) F)


/-- Tree edge sets have the least cardinality needed to span. Among these,
compare total weights. This characterization also handles negative weights. -/
def MST {V : Type*} (w : V → V → ℝ) (T : Finset (V × V)) : Prop :=
  Spans T ∧ (∀ E : Finset (V × V), Spans E → T.card ≤ E.card) ∧
  ∀ E, Spans E → E.card = T.card → cost w T ≤ cost w E


abbrev TwoClouds (l r : ℕ) := Fin l ⊕ Fin r

def bank {l r : ℕ} : TwoClouds l r → Bool
  | .inl _ => false
  | .inr _ => true

def line {l r : ℕ} : TwoClouds l r → ℤ
  | .inl a => a.val
  | .inr a => 3 * ((l : ℤ) + r) + a.val

def lineWeight {l r : ℕ} (a b : TwoClouds l r) : ℕ := (line a - line b).natAbs


namespace Fourteen
abbrev V := Fin 14

def position (v : V) : ℕ := if v.val < 7 then v.val else v.val + 14

def d (a b : V) := Nat.dist (position a) (position b)
noncomputable def w (a b : V) : ℝ := d a b

def initial (j : ℕ) : Finset V := Finset.univ.filter (fun a => a.val ≤ j)
def path (j : ℕ) : Finset (V × V) := Finset.univ.filter (fun e => e.1.val < j ∧ e.2.val = e.1.val+1)
def lower (j : Fin 13) : V := ⟨j.val,by omega⟩
def upper (j : Fin 13) : V := ⟨j.val+1,by omega⟩


def six (x : V) : Finset V := Finset.univ.filter (fun y => y ≠ x ∧ (x.val < 7 ↔ y.val < 7))


end Fourteen

/-- Solve the implicit-weight problem and test its proposed sparsification. The
first two clauses use arbitrary symmetric real weights, including ties. The
last gives the planar counterexample with exactly the six neighbors in the source. -/
theorem main :
    (∀ n (root : Fin n) (w : Fin n → Fin n → ℝ), (∀ x y, w x y = w y x) →
      ∃ T, Prim w root Finset.univ T ∧ MST w T) ∧
    (∀ n (_root : Fin n) (w : Fin n → Fin n → ℝ), (∀ x y, w x y = w y x) →
      ∀ k (N : Fin n → Finset (Fin n)), Nearest w k N → n / 2 ≤ k →
      ∃ T, MST w T ∧ ∀ e ∈ T, Kept N e.1 e.2) ∧
    (∀ k l r, k < l → k < r → Function.Injective (@line l r) ∧
      ∀ N : TwoClouds l r → Finset (TwoClouds l r), Nearest lineWeight k N →
      ¬∃ E : Finset (TwoClouds l r × TwoClouds l r), Spans E ∧ ∀ e ∈ E, Kept N e.1 e.2) ∧
    (MST Fourteen.w (Fourteen.path 13) ∧
      (∀ v : Fourteen.V, (Finset.univ.filter (fun u : Fourteen.V =>
        (v,u) ∈ Fourteen.path 13 ∨ (u,v) ∈ Fourteen.path 13)).card ≤ 2) ∧
      Nearest Fourteen.d 6 Fourteen.six ∧
      ¬∃ E : Finset (Fourteen.V × Fourteen.V), Spans E ∧ ∀ e ∈ E, Kept Fourteen.six e.1 e.2) := by
  sorry

end OMA.S_mo_334613
