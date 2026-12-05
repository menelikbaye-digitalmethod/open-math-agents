import OMAStatements.S_mo_447117

-- Crux. For every field K and every i : Fin 4, the span in
-- Fin 3 → AlgebraicClosure K of the standard coordinate vectors indexed by
-- p : Fin 3 with p.val < i.val has dimension i.val over AlgebraicClosure K.

open OMA.S_mo_447117

universe u

private noncomputable def coordinatePrefix (K : Type u) [Field K] (i : Fin 4) :
    Submodule (AlgebraicClosure K) (Space K 3) :=
  Submodule.span _ (Set.range
    (Pi.basisFun (AlgebraicClosure K) (Fin 3) ∘ Fin.castLE (Nat.le_of_lt_succ i.isLt)))

private theorem coordinatePrefix_dimension (K : Type u) [Field K] (i : Fin 4) :
    Module.finrank (AlgebraicClosure K) (coordinatePrefix K i) = i.val := by
  unfold coordinatePrefix
  rw [finrank_span_eq_card ((Pi.basisFun (AlgebraicClosure K) (Fin 3)).linearIndependent.comp
    _ (Fin.castLE_injective _))]
  exact Fintype.card_fin _

private noncomputable def coordinateFlag (K : Type u) [Field K] : FullFlag K 3 where
  space := coordinatePrefix K
  increasing := by
    intro i j hij
    apply Submodule.span_mono
    rintro _ ⟨p, rfl⟩
    exact ⟨⟨p.val, lt_of_lt_of_le p.isLt hij⟩, rfl⟩
  dimension := coordinatePrefix_dimension K

private theorem prefix_card (i : Fin 4) :
    (Finset.univ.filter (fun p : Fin 3 => p.val < i.val)).card = i.val := by
  fin_cases i <;> decide

private theorem self_position (K : Type u) [Field K] :
    InRelativePosition (coordinateFlag K) (coordinateFlag K) 1 := by
  let F := coordinateFlag K
  intro i j
  change Module.finrank _ ↥(F.space i ⊓ F.space j) =
    (Finset.univ.filter (fun p : Fin 3 => p.val < j.val ∧ p.val < i.val)).card
  have hinf : F.space i ⊓ F.space j = F.space (min i j) := by
    rcases le_total i j with hij | hji
    · rw [inf_of_le_left (F.increasing hij), min_eq_left hij]
    · rw [inf_of_le_right (F.increasing hji), min_eq_right hji]
  have hfilter :
      Finset.univ.filter (fun p : Fin 3 => p.val < j.val ∧ p.val < i.val) =
      Finset.univ.filter (fun p : Fin 3 => p.val < (min i j).val) := by
    apply Finset.filter_congr
    intro p _
    rcases le_total i j with hij | hji
    · rw [min_eq_left hij]
      exact ⟨And.right, fun h => ⟨lt_of_lt_of_le h hij, h⟩⟩
    · rw [min_eq_right hji]
      exact ⟨And.left, fun h => ⟨h, lt_of_lt_of_le h hji⟩⟩
  rw [hinf, F.dimension, hfilter, prefix_card]

private def column : Tableau := [[1], [2], [3]]

private theorem column_standard : IsStandard 3 column := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [column]
  · simp [column, List.pairwise_cons]
  · decide
  · intro a
    simp [column]
    omega

private theorem zero_tableau (K : Type u) [Field K] :
    HasTableau (coordinateFlag K) 0 column := by
  refine ⟨column_standard, ?_⟩
  intro i k
  cases k with
  | zero => simp [column, Module.End.one_eq_id]
  | succ k =>
    rw [zero_pow (Nat.succ_ne_zero _), LinearMap.ker_zero, inf_top_eq,
      (coordinateFlag K).dimension]
    fin_cases i <;> simp [column]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_447117.main) := by
  intro h
  let K := ULift (ZMod 2)
  let g : Space K 3 ≃ₗ[AlgebraicClosure K] Space K 3 := LinearEquiv.refl _ _
  let F := coordinateFlag K
  have hN : g.toLinearMap - 1 = 0 := by
    change (1 : Module.End (AlgebraicClosure K) (Space K 3)) - 1 = 0
    exact sub_self _
  have hg : IsNilpotent (g.toLinearMap - 1) := ⟨1, by rw [hN, pow_one]⟩
  have hF : FixedBy F g := by
    intro i
    simp [g]
  have hT : HasTableau F (g.toLinearMap - 1) column := by
    rw [hN]
    exact zero_tableau K
  have heq := (h K 3 ⟨MulEquiv.refl _⟩ g hg F F hF hF column column hT hT 1).mp
    (self_position K)
  have hne : robinsonSchensted (1 : Equiv.Perm (Fin 3)) ≠ (column, column) := by decide
  exact hne heq
