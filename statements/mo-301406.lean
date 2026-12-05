import Mathlib

namespace OMA.S_mo_301406

open Finset

abbrev Edge (n : ℕ) := {e : Finset (Fin n) // e.card = 2}
abbrev Graph (n : ℕ) := Finset (Edge n)

def star {n : ℕ} (S : Finset (Fin n)) (v : Fin n) : Graph n :=
  univ.filter fun e => v ∈ e.val ∧ e.val ⊆ S

/-- The largest size of an induced subgraph with minimum degree at least k.
The union of all such vertex sets is the k-core. -/
def coreSize {n : ℕ} (G : Graph n) (k : ℕ) : ℕ :=
  (univ.filter (fun S : Finset (Fin n) => ∀ v ∈ S, k ≤ (G ∩ star S v).card)).sup card

def lastOrder {n : ℕ} (G : Graph n) : ℕ :=
  ((range (Fintype.card (Edge n) + 1)).filter (fun k => 0 < coreSize G k)).sup id

def weight {n : ℕ} (p : ℝ) (G : Graph n) : ℝ :=
  p^G.card * (1-p)^(Fintype.card (Edge n) - G.card)

/-- Select k internal incident edges at every vertex of a set of at least a vertices. -/
def patterns (n k a : ℕ) : Finset (Graph n) :=
  (univ.filter (fun S : Finset (Fin n) => a ≤ S.card)).biUnion fun S =>
    (Fintype.piFinset (fun v : Fin n =>
      if v ∈ S then (star S v).powersetCard k else {∅})).image (fun f => S.biUnion f)

noncomputable def avoid {n : ℕ} (p : ℝ) (F : Graph n) : List (Graph n) → ℝ
  | [] => p^F.card
  | W :: W' => avoid p F W' - avoid p (F ∪ W) W'

noncomputable def levelMass (n : ℕ) (p : ℝ) (k m : ℕ) : ℝ :=
  let bad := ((patterns n k (m+1)) ∪ patterns n (k+1) 1).toList
  avoid p ∅ bad - avoid p ∅ (bad ++ (patterns n k m).toList)

/-- For c outside the last nonempty core, take m = n − c. -/
theorem main : ∀ (n : ℕ) (p : ℝ), 0 ≤ p → p ≤ 1 → ∀ m : ℕ, 0 < m →
    (∑ G : Graph n, if coreSize G (lastOrder G) = m then weight p G else 0) =
    ∑ k ∈ range (Fintype.card (Edge n) + 1), levelMass n p k m := by sorry

end OMA.S_mo_301406
