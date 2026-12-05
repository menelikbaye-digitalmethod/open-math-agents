import Mathlib.GroupTheory.GroupAction.Defs
import Mathlib.GroupTheory.Perm.Cycle.Type

namespace OMA.S_mo_325460

/-- Each pair gives a cycle length and its multiplicity. -/
abbrev CycleProfile := List (ℕ × ℕ)

/-- Expand a profile into the multiset of all its cycle lengths. -/
def expandProfile (L : CycleProfile) : Multiset ℕ :=
  (L.flatMap (fun (d, m) => List.replicate m d) : List ℕ)

/-- The cycle lengths of a face symmetry include its fixed points as cycles of length one. -/
noncomputable def faceCycles {n : ℕ} (s : Equiv.Perm (Fin n)) : Multiset ℕ :=
  s.partition.parts

/-- The unnormalized cycle index specified for the 60 rotations of the regular dodecahedron. -/
def rotations : List (ℕ × CycleProfile) :=
  [(1, [(1, 12)]), (15, [(2, 6)]), (20, [(3, 4)]), (24, [(1, 2), (5, 2)])]

/-- The unnormalized cycle index of all 120 face symmetries, including reflections. -/
def fullSymmetries : List (ℕ × CycleProfile) :=
  rotations ++ [(1, [(2, 6)]), (15, [(1, 4), (2, 4)]), (20, [(6, 2)]),
    (24, [(2, 1), (10, 1)])]

/-- Equality of cycle indices, tested against all functions of the multiset of cycle lengths. -/
def hasFaceCycleIndex {G : Type*} [Group G] [Fintype G]
    (ρ : G →* Equiv.Perm (Fin 12)) (C : List (ℕ × CycleProfile)) : Prop :=
  ∀ F : Multiset ℕ → ℕ, (∑ g : G, F (faceCycles (ρ g))) =
    (C.map (fun (m, L) => m * F (expandProfile L))).sum

/-- Simultaneously permute the faces and rename the colors. -/
abbrev coloringAction {G : Type*} [Group G] (ρ : G →* Equiv.Perm (Fin 12)) (k : ℕ) :
    MulAction (G × Equiv.Perm (Fin k)) (Fin 12 → Fin k) where
  smul q f x := q.2 (f ((ρ q.1).symm x))
  one_smul f := by
    funext x
    change f ((ρ 1).symm x) = f x
    rw [map_one]
    rfl
  mul_smul a b f := by
    funext x
    change (a.2 * b.2) (f ((ρ (a.1 * b.1)).symm x)) = _
    rw [map_mul]
    rfl

/-- The number of orbits of partitions into at most k blocks. Fibers of a labeling are its
blocks, and permuting color names identifies exactly the labelings with the same partition. -/
noncomputable def atMost {G : Type*} [Group G] (ρ : G →* Equiv.Perm (Fin 12)) (k : ℕ) : ℕ :=
  letI := coloringAction ρ k
  Nat.card (Quotient (MulAction.orbitRel (G × Equiv.Perm (Fin k)) (Fin 12 → Fin k)))

/-- Successive differences give the orbit counts for exactly 1 through 12 nonempty blocks. -/
noncomputable def partitionCounts {G : Type*} [Group G] (ρ : G →* Equiv.Perm (Fin 12)) :
    List ℕ :=
  (List.range 12).map (fun i => atMost ρ (i + 1) - atMost ρ i)

/-- The two cycle indices in MathOverflow 325460 determine the sequences of partition counts,
first up to rotations, then up to all symmetries of the regular dodecahedron. -/
theorem main :
    ∀ (G : Type) [Group G] [Fintype G] (ρ : G →* Equiv.Perm (Fin 12)),
    (hasFaceCycleIndex ρ rotations →
      partitionCounts ρ = [1, 55, 1561, 10517, 23425, 22510, 10729, 2782, 416, 41, 3, 1]) ∧
    (hasFaceCycleIndex ρ fullSymmetries →
      partitionCounts ρ = [1, 45, 911, 5597, 12207, 11690, 5637, 1508, 246, 29, 3, 1]) := by
  sorry

end OMA.S_mo_325460
