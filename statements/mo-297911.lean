import Mathlib

/-!
# Longest simple polygonal path through the unit cube vertices

Source: https://mathoverflow.net/questions/297911, by Joseph O'Rourke.
Credit: @strickvl

Segments and their lengths are taken in actual Euclidean space. A longest-path
witness visits every vertex and is compared with every simple competitor, even
ones that omit vertices. The finite recurrence also permits any prescribed
number of segments and any initial vertex.
-/

namespace OMA.S_mo_297911

namespace CubeUpper
open Finset

abbrev Vertex (d : ℕ) := Fin d → Bool

abbrev Face (d : ℕ) := Fin d → Option Bool

def face {d : ℕ} (v w : Vertex d) : Face d :=
  fun i => if v i = w i then some (v i) else none

def free {d : ℕ} (f : Face d) : Finset (Fin d) := univ.filter (fun i => f i = none)

def dim {d : ℕ} (f : Face d) : ℕ := (free f).card

def edgeFaces {d m : ℕ} (p : Fin (m+1) → Vertex d) (i : Fin m) : Face d :=
  face (p i.castSucc) (p i.succ)

noncomputable def extra (t k : ℕ) : ℝ :=
  if t < k then Real.sqrt k - Real.sqrt t else 0

noncomputable def budget (d t : ℕ) : ℝ :=
  ((2^d-1:ℕ):ℝ) * Real.sqrt t +
  ∑ k ∈ range (d+1), ((d.choose k * 2^(d-k) : ℕ):ℝ) * extra t k
end CubeUpper

namespace CubeGeometry
open CubeUpper
variable {d m : ℕ}

noncomputable def point (v : Vertex d) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i => if v i then 1 else 0)

def Simple (p : Fin (m+1) → Vertex d) : Prop :=
  ∀ i j : Fin m, i ≠ j → ∀ z,
    z ∈ segment ℝ (point (p i.castSucc)) (point (p i.succ)) →
    z ∈ segment ℝ (point (p j.castSucc)) (point (p j.succ)) →
    ∃ k : Fin (m+1), (k = i.castSucc ∨ k = i.succ) ∧
      (k = j.castSucc ∨ k = j.succ) ∧ z = point (p k)
end CubeGeometry

namespace CubeDP
variable {V F : Type*} [DecidableEq V] [DecidableEq F]

def weight (dist : V → V → ℝ) (x : V) : List V → ℝ
  | [] => 0
  | y::p => dist x y + weight dist y p

noncomputable def best (face : V → V → F) (dist : V → V → ℝ) :
    ℕ → V → Finset V → Finset F → Option (List V)
  | 0, _, _, _ => some []
  | n+1, x, U, S =>
    (U.toList.filterMap (fun y => if face x y ∈ S then none else
      (best face dist n y (U.erase y) (insert (face x y) S)).map (y :: ·))).argmax (weight dist x)
end CubeDP

namespace CubeDP
variable {V F : Type*} [DecidableEq V] [DecidableEq F]

def faces (face : V → V → F) (x : V) : List V → List F
  | [] => []
  | y::p => face x y :: faces face y p
end CubeDP

open CubeUpper CubeGeometry

noncomputable def euclideanLength {d m : ℕ} (p : Fin (m+1) → Vertex d) : ℝ :=
  ∑ i : Fin m, dist (point (p i.castSucc)) (point (p i.succ))

def attained (d : ℕ) (L : ℝ) : Prop :=
  ∃ (m : ℕ) (p : Fin (m+1) → Vertex d), m+1=2^d ∧ Function.Injective p ∧ Simple p ∧
    euclideanLength p=L ∧ ∀ (j : ℕ) (q : Fin (j+1) → Vertex d),
      Function.Injective q → Simple q → euclideanLength q ≤ L

def legalTail {d : ℕ} (n : ℕ) (x : Vertex d) (p : List (Vertex d)) : Prop :=
  p.length=n ∧ (x::p).Nodup ∧ (CubeDP.faces face x p).Nodup

noncomputable def bestTail {d : ℕ} (n : ℕ) (x : Vertex d) : Option (List (Vertex d)) :=
  CubeDP.best face (fun a b => dist (point a) (point b)) n x (Finset.univ.erase x) ∅

noncomputable def tailLength {d : ℕ} (x : Vertex d) (p : List (Vertex d)) : ℝ :=
  CubeDP.weight (fun a b => dist (point a) (point b)) x p

theorem main :
  (∀ (d m : ℕ) (p : Fin (m+1) → Vertex d), Function.Injective p →
    (Simple p ↔ Function.Injective (edgeFaces p))) ∧
  (∀ (d m : ℕ) (p : Fin (m+1) → Vertex d), Function.Injective p → Simple p →
    ∀ t : ℕ, euclideanLength p ≤ budget d t) ∧
  (∀ (d n : ℕ) (x : Vertex d),
    (∀ w, bestTail n x = some w → legalTail n x w ∧
      ∀ v, legalTail n x v → tailLength x v ≤ tailLength x w) ∧
    (bestTail n x = none ↔ ¬ ∃ v, legalTail n x v)) ∧
  (∀ d : ℕ, ∃ p : Fin ((2^d-1)+1) → Vertex d, Function.Injective p ∧ Simple p ∧
    (∀ k : ℕ, 0 < k → (Finset.univ.filter (fun i => dim (edgeFaces p i)=k)).card = d.choose k) ∧
    euclideanLength p = ∑ k ∈ Finset.range (d+1), (d.choose k:ℝ)*Real.sqrt k) ∧
  attained 5 (Real.sqrt 5 + 20 + 20*Real.sqrt 3) ∧
  attained 6 (Real.sqrt 6 + 12*Real.sqrt 5 + 100) ∧
  attained 7 (Real.sqrt 7 + 14*Real.sqrt 6 + 84*Real.sqrt 5 + 56) ∧
  attained 8 (Real.sqrt 8 + 16*Real.sqrt 7 + 112*Real.sqrt 6 + 126*Real.sqrt 5) ∧
  attained 9 (3 + 18*Real.sqrt 8 + 144*Real.sqrt 7 + 348*Real.sqrt 6) := by
  sorry

end OMA.S_mo_297911
