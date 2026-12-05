import Mathlib

/-!
# Exact counting for Newman's edge and triangle configuration model

Source: https://mathoverflow.net/questions/383913
Credit: @pq321

An ordered array of edge endpoints and triangle corners of prescribed vertex
counts is uniform. Each array has the same number of labelled-stub lifts.
The state records both input histograms and every output edge multiplicity.
Coefficient extraction gives all simple realizations, with an optional exact
triangle constraint, and the expectation of every natural-valued statistic.
-/

namespace OMA.S_mo_383913

abbrev V (n : ℕ) := Fin n
abbrev Pair (n : ℕ) := V n × V n
abbrev Triple (n : ℕ) := V n × V n × V n
abbrev Edges (n : ℕ) := Pair n → ℕ
abbrev State (n : ℕ) := (V n → ℕ) × (V n → ℕ) × Edges n
abbrev EdgeSlots (n m : ℕ) := Fin m → Pair n
abbrev TriangleSlots (n t : ℕ) := Fin t → Triple n

def unitAt {α : Type*} [DecidableEq α] (i j : α) : ℕ := if i = j then 1 else 0

def link {n : ℕ} (i j : V n) : Edges n := unitAt (min i j, max i j)

def edge {n : ℕ} (u : Pair n) : State n :=
  (unitAt u.1 + unitAt u.2, 0, link u.1 u.2)

def triangle {n : ℕ} (u : Triple n) : State n :=
  let (i,j,k) := u
  (0, unitAt i + unitAt j + unitAt k, link i j + link j k + link k i)

def tally {n m t : ℕ} (u : EdgeSlots n m) (v : TriangleSlots n t) : State n :=
  (∑ i, edge (u i)) + ∑ j, triangle (v j)

noncomputable def inventory (n m t : ℕ) : AddMonoidAlgebra ℕ (State n) :=
  (∑ u : Pair n, AddMonoidAlgebra.single (edge u) 1)^m *
  (∑ v : Triple n, AddMonoidAlgebra.single (triangle v) 1)^t

def simple {n : ℕ} (g : Edges n) : Prop :=
  (∀ i, g (i,i) = 0) ∧ ∀ ij, g ij ≤ 1

/-- A triangle uses three distinct vertices. The optional vertex restricts the
count to triangles meeting that vertex. Parallel edges are counted once here. -/
def trianglesAt {n : ℕ} (g : Edges n) (atVertex : Option (V n)) : ℕ :=
  (Finset.univ.filter fun u : Triple n =>
    u.1 < u.2.1 ∧ u.2.1 < u.2.2 ∧
    0 < g (u.1,u.2.1) ∧ 0 < g (u.2.1,u.2.2) ∧ 0 < g (u.1,u.2.2) ∧
    (atVertex = none ∨ atVertex = some u.1 ∨ atVertex = some u.2.1 ∨
      atVertex = some u.2.2)).card

noncomputable def graphs {n : ℕ} (m t : ℕ) (a b : V n → ℕ) (exactCounts : Bool) :
    Finset (Edges n) := by
  classical
  exact (((inventory n m t).coeff.support.filter fun s =>
    s.1 = a ∧ s.2.1 = b ∧ simple s.2.2 ∧
      (exactCounts = true → ∀ i, trianglesAt s.2.2 (some i) = b i)).image
        fun s => s.2.2)

def weighted {n : ℕ} (a b : V n → ℕ) (score : Edges n → ℕ) (s : State n) : ℕ :=
  if s.1 = a ∧ s.2.1 = b then score s.2.2 else 0

noncomputable def coeffTotal {n : ℕ} (m t : ℕ) (a b : V n → ℕ) (score : Edges n → ℕ) : ℕ :=
  (inventory n m t).coeff.sum (fun s c => c * weighted a b score s)

def slotTotal {n : ℕ} (m t : ℕ) (a b : V n → ℕ) (score : Edges n → ℕ) : ℕ :=
  ∑ u : EdgeSlots n m, ∑ v : TriangleSlots n t, weighted a b score (tally u v)

theorem main : ∀ (n m t : ℕ) (a b : V n → ℕ),
    (∀ (flag : Bool) (g : Edges n), g ∈ graphs m t a b flag ↔
      (∃ (u : EdgeSlots n m) (v : TriangleSlots n t), tally u v = (a,b,g)) ∧
      simple g ∧ (flag = true → ∀ i, trianglesAt g (some i) = b i)) ∧
    (∀ score : Edges n → ℕ, coeffTotal m t a b score = slotTotal m t a b score) ∧
    (∀ i : Option (V n), 0 < slotTotal m t a b (fun _ => 1) →
      (coeffTotal m t a b (fun g => trianglesAt g i) : ℚ) / coeffTotal m t a b (fun _ => 1) =
      (slotTotal m t a b (fun g => trianglesAt g i) : ℚ) / slotTotal m t a b (fun _ => 1)) := by
  sorry

end OMA.S_mo_383913
