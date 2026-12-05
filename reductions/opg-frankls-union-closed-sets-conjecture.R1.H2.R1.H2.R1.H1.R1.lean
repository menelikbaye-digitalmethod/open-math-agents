import OMAReductions.R_opg_frankls_union_closed_sets_conjecture_R1_H2_R1_H2_R1

-- Reduction opg-frankls-union-closed-sets-conjecture.R1.H2.R1.H2.R1.H1.R1 of step opg-frankls-union-closed-sets-conjecture.R1.H2.R1.H2.R1.H1

/-!
# `S₃`-Symmetry and Fibre-Structure Normalization for Low-Average Triples

Reduces `opg-frankls-union-closed-sets-conjecture.R1.H2.R1.H2.R1.H1` (union-closed families
without singletons or pairs having a three-element member with a classified low-average fibre
`insert univ J.powerset` for some `J : Finset (Fin 3)` of cardinality `1` or `2`) by normalizing
the triple coordinates via `S₃`-symmetry and extracting explicit fibre structure:

* `H1`: for any `F` with no members of cardinality `1` or `2` and any classified fibre `(Y, J)`,
  re-indexing `x : Fin 3 ↪ α` by a transposition in `Equiv.Perm (Fin 3)` fixes `J` canonically to
  `{0}` or `{0, 1}` while preserving `univ.map x`, and yields `Y ∈ F`, `3 ≤ Y.card`,
  `Disjoint Y (univ.map x')`, `insert (x' 0) Y ∈ F`, and `insert (x' 2) Y ∉ F`.
* `H2`: eliminates the existential `J : Finset (Fin 3)` and exposes the explicit structural
  witnesses `Y ∈ F`, `3 ≤ Y.card`, `Disjoint Y (univ.map x)`, `insert (x 0) Y ∈ F`,
  `insert (x 2) Y ∉ F`, with canonical trace image over `{0}` or `{0, 1}`.
-/

namespace OMA.R_opg_frankls_union_closed_sets_conjecture_R1_H2_R1_H2_R1_H1_R1

/-- `S₃`-symmetry and fibre-structure normalization: rotates `J` to `{0}` or `{0, 1}` and extracts
`Y ∈ F`, `3 ≤ Y.card`, `Disjoint Y (univ.map x')`, `insert (x' 0) Y ∈ F`, and
`insert (x' 2) Y ∉ F`. -/
def H1 : Prop :=
  ∀ (α : Type) [DecidableEq α] (F : Finset (Finset α)),
    (∀ A ∈ F, A.card ≠ 1 ∧ A.card ≠ 2) →
    ∀ (x : Fin 3 ↪ α) (Y : Finset α) (J : Finset (Fin 3)),
      (J.card = 1 ∨ J.card = 2) →
      ((F.filter (fun S => S \ Finset.univ.map x = Y)).image
        (fun S => Finset.univ.filter (fun i => x i ∈ S))) = insert Finset.univ J.powerset →
      ∃ x' : Fin 3 ↪ α, Finset.univ.map x' = Finset.univ.map x ∧
        Y ∈ F ∧ 3 ≤ Y.card ∧ Disjoint Y (Finset.univ.map x') ∧
        insert (x' 0) Y ∈ F ∧ insert (x' 2) Y ∉ F ∧
        (((F.filter (fun S => S \ Finset.univ.map x' = Y)).image
          (fun S => Finset.univ.filter (fun i => x' i ∈ S))) =
            insert Finset.univ ({0} : Finset (Fin 3)).powerset ∨
         ((F.filter (fun S => S \ Finset.univ.map x' = Y)).image
          (fun S => Finset.univ.filter (fun i => x' i ∈ S))) =
            insert Finset.univ ({0, 1} : Finset (Fin 3)).powerset)

/-- Canonically oriented low-average triple case: `J` is normalized to `{0}` or `{0, 1}` with
explicit base member `Y ∈ F` of size `≥ 3` disjoint from the triple, `insert (x 0) Y ∈ F`, and
`insert (x 2) Y ∉ F`. -/
def H2 : Prop :=
  ∀ (α : Type) [DecidableEq α] (F : Finset (Finset α)),
    (∃ A ∈ F, A.Nonempty) → (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) →
    (∀ A ∈ F, A.card ≠ 1 ∧ A.card ≠ 2) → (∃ A ∈ F, ∃ B ∈ F, A ∩ B ∉ F) →
    ∀ (x : Fin 3 ↪ α), Finset.univ.map x ∈ F →
    ∀ Y : Finset α, Y ∈ F → 3 ≤ Y.card → Disjoint Y (Finset.univ.map x) →
      insert (x 0) Y ∈ F → insert (x 2) Y ∉ F →
      (((F.filter (fun S => S \ Finset.univ.map x = Y)).image
        (fun S => Finset.univ.filter (fun i => x i ∈ S))) =
          insert Finset.univ ({0} : Finset (Fin 3)).powerset ∨
       ((F.filter (fun S => S \ Finset.univ.map x = Y)).image
        (fun S => Finset.univ.filter (fun i => x i ∈ S))) =
          insert Finset.univ ({0, 1} : Finset (Fin 3)).powerset) →
      ∃ z : α, F.card ≤ 2 * (F.filter (fun S => z ∈ S)).card

theorem main :
    H1 → H2 → OMA.R_opg_frankls_union_closed_sets_conjecture_R1_H2_R1_H2_R1.H1 := by
  intro hnorm hcase α _ F hF hU hs hm x hx hfib
  obtain ⟨Y, J, hJ, htr⟩ := hfib
  obtain ⟨x', hmap, hY, hY3, hdisj, hin0, hnot2, hcanon⟩ := hnorm α F hs x Y J hJ htr
  exact hcase α F hF hU hs hm x' (hmap.symm ▸ hx) Y hY hY3 hdisj hin0 hnot2 hcanon

end OMA.R_opg_frankls_union_closed_sets_conjecture_R1_H2_R1_H2_R1_H1_R1
