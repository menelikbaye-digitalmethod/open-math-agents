import Mathlib

/-!
# Automorphisms of the subdivision of the complete graph

Source: https://mathoverflow.net/questions/177927

Question 3 asks how to compute the automorphism group of the subdivision of (K_n).
The author specifies in the comments that each edge is subdivided once and asks for
explicit generators. Dima Pasechnik describes the induced action on unordered pairs
and identifies the hexagon as the exceptional case.

Formalization notes:
* The original vertices are `Fin n`. Each unordered pair of distinct vertices is
  represented by a two-element finset and gives one new vertex.
* The only adjacencies are between a new vertex and its two original endpoints.
* The explicit generators for (n \ne 3) are induced by transpositions of original
  vertices. For (n=3) there is also the involution exchanging each original vertex
  with the new vertex corresponding to the opposite edge.
* The last clause gives the order prediction for every (n), including the small
  cases. A disproof would refute the proposed generators or the order formula.
-/

namespace OMA.S_mo_177927

abbrev Edge (n : ℕ) := {s : Finset (Fin n) // s.card = 2}

abbrev Vertex (n : ℕ) := Fin n ⊕ Edge n

def subdivision (n : ℕ) : SimpleGraph (Vertex n) where
  Adj x y := match x, y with
    | .inl i, .inr e => i ∈ e.val
    | .inr e, .inl i => i ∈ e.val
    | _, _ => False
  symm.symm := by intro x y h; cases x <;> cases y <;> exact h
  loopless.irrefl := by intro x h; cases x <;> exact h

def automorphisms (n : ℕ) : Subgroup (Equiv.Perm (Vertex n)) where
  carrier := {f | ∀ x y, (subdivision n).Adj (f x) (f y) ↔ (subdivision n).Adj x y}
  one_mem' := by intro x y; rfl
  mul_mem' := by
    intro a b ha hb x y
    exact (ha (b x) (b y)).trans (hb x y)
  inv_mem' := by
    intro a ha x y
    change (subdivision n).Adj (a.symm x) (a.symm y) ↔ (subdivision n).Adj x y
    simpa only [Equiv.apply_symm_apply] using (ha (a.symm x) (a.symm y)).symm

def edgePerm {n : ℕ} (p : Equiv.Perm (Fin n)) : Equiv.Perm (Edge n) where
  toFun e := ⟨e.val.map p.toEmbedding, (Finset.card_map _).trans e.prop⟩
  invFun e := ⟨e.val.map p.symm.toEmbedding, (Finset.card_map _).trans e.prop⟩
  left_inv e := by
    apply Subtype.ext
    ext i
    simp [Finset.mem_map_equiv]
  right_inv e := by
    apply Subtype.ext
    ext i
    simp [Finset.mem_map_equiv]

def lift {n : ℕ} (p : Equiv.Perm (Fin n)) : Equiv.Perm (Vertex n) :=
  Equiv.sumCongr p (edgePerm p)

def swaps (n : ℕ) : Set (Equiv.Perm (Vertex n)) :=
  Set.range fun p : Fin n × Fin n => lift (Equiv.swap p.1 p.2)

theorem main :
    (∀ n : ℕ, n ≠ 3 → automorphisms n = Subgroup.closure (swaps n)) ∧
    (∃ f : Equiv.Perm (Vertex 3),
      (∀ i : Fin 3, ∃ h : (Finset.univ.erase i).card = 2,
        f (Sum.inl i) = Sum.inr ⟨Finset.univ.erase i, h⟩) ∧
      f * f = 1 ∧ automorphisms 3 = Subgroup.closure (insert f (swaps 3))) ∧
    ∀ n : ℕ, Nat.card ↥(automorphisms n) = if n = 3 then 12 else n.factorial := by
  sorry

end OMA.S_mo_177927
