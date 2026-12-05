import Mathlib

/-!
# A finite distributive lattice which may be represented as the normal subgroup lattice of a supersolvable group

Source: https://mathoverflow.net/questions/221704
Asker: Minimus Heximus
Credit: @evnsnclr

Does a supersolvable group exist whose normal subgroup lattice is order-isomorphic
to the lattice of down-sets of the six-point poset in the question?

The question's poset diagram labels the lower vertices 1, 2, 3 and the upper
vertices 4, 5, 6. Its strict relations are precisely 1 < 4, 2 < 4, 1 < 5,
3 < 5, 2 < 6, and 3 < 6. The down-sets are ordered by inclusion, as in the
linked 18-element lattice. All normal subgroups of the group, including the
trivial subgroup and the whole group, are likewise ordered by inclusion.

The question links to the definition of supersolvability by a finite ascending
series from the trivial subgroup to the whole group, with every term normal in
the whole group and every successive quotient cyclic. The definition uses a
monotone series, since repeated terms can be deleted, and permits infinite
cyclic factors as in the linked definition.

Numerical controls: Enumerated all 64 subsets of the vertices and compared
the 18 down-sets obtained with the labels in the linked lattice diagram.
For the semidirect product in the answer thread, checked that the action
multiplier 8194 has orders 15, 21, and 35 modulo 31, 43, and 71, respectively.
Among the 64 pairs of subgroups of its two cyclic factors, the 18 pairs for
which the acting subgroup acts trivially on the quotient by the chosen kernel
subgroup match the same down-sets under the prime labels 31, 43, 71, 3, 5, 7.
-/

namespace OMA.S_mo_221704

universe u

inductive DiagramVertex
  | v1 | v2 | v3 | v4 | v5 | v6

def diagramBelow : DiagramVertex → DiagramVertex → Prop
  | .v1, .v4 | .v2, .v4 | .v1, .v5 | .v3, .v5 | .v2, .v6 | .v3, .v6 => True
  | _, _ => False

instance : PartialOrder DiagramVertex where
  le x y := x = y ∨ diagramBelow x y
  le_refl _ := Or.inl rfl
  le_trans x y z hxy hyz := by
    change x = y ∨ diagramBelow x y at hxy
    change y = z ∨ diagramBelow y z at hyz
    rcases hxy with rfl | hxy
    · exact hyz
    rcases hyz with rfl | hyz
    · exact Or.inr hxy
    cases x <;> cases y <;> cases z <;> simp_all [diagramBelow]
  le_antisymm x y hxy hyx := by
    change x = y ∨ diagramBelow x y at hxy
    change y = x ∨ diagramBelow y x at hyx
    rcases hxy with rfl | hxy
    · rfl
    rcases hyx with rfl | hyx
    · rfl
    cases x <;> cases y <;> simp_all [diagramBelow]

def IsSupersolvable (G : Type u) [Group G] : Prop :=
  ∃ (n : ℕ) (H : Fin (n + 1) → Subgroup G),
    Monotone H ∧ H 0 = ⊥ ∧ H (Fin.last n) = ⊤ ∧
      ∃ hNormal : ∀ i, (H i).Normal,
        ∀ i : Fin n,
          letI : ((H i.castSucc).subgroupOf (H i.succ)).Normal :=
            (hNormal i.castSucc).comap (H i.succ).subtype
          IsCyclic ((H i.succ) ⧸ (H i.castSucc).subgroupOf (H i.succ))

theorem main :
    ∃ (G : Type u) (group : Group G),
      letI := group
      IsSupersolvable G ∧
        Nonempty ({H : Subgroup G // H.Normal} ≃o LowerSet DiagramVertex) := by
  sorry

end OMA.S_mo_221704
