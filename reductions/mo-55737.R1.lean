import OMAStatements.S_mo_55737
import Mathlib.Data.Set.Finite.List
import Mathlib.Order.SuccPred.Archimedean
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic

namespace OMA.R_mo_55737_R1

open OMA.S_mo_55737 Classical Filter

-- A strict majority of samples have a bounded-area witness for any short relation
-- in any subpresentation. Area counts conjugates of defining relators or inverses.
def H1 : Prop := ∀ δ : ℝ, 0 < δ → δ < 1 / 2 → ∃ A : ℕ, ∀ᶠ n : ℕ in atTop,
    let pool := ((List.finite_length_eq (Fin 2 × Bool) (n + 1)).preimage
      FreeGroup.toWord_injective.injOn).toFinset.filter fun w : F =>
        FreeGroup.norm (w * w) = 2 * (n + 1)
    let samples := pool.powersetCard ⌈(3 : ℝ) ^ (((1 : ℝ) / 2 - δ) * n)⌉₊
    let shortProduct := fun T : Finset F =>
      ∃ l : List F, l.length ≤ A ∧ l.prod ≠ 1 ∧ FreeGroup.norm l.prod ≤ n ∧
        ∀ x ∈ l, ∃ r ∈ T, ∃ g : F, x = g * r * g⁻¹ ∨ x = g * r⁻¹ * g⁻¹
    samples.card < 2 * (samples.filter (fun R : Finset F => ∀ T ⊆ R,
      ¬ noShort (Subgroup.normalClosure (T : Set F)) n → shortProduct T)).card

-- For fixed area, a strict majority of samples can eliminate every short witness
-- of that area or less by deleting at most half of their defining relators.
def H2 : Prop := ∀ δ : ℝ, 0 < δ → δ < 1 / 2 → ∀ A : ℕ, ∀ᶠ n : ℕ in atTop,
    let pool := ((List.finite_length_eq (Fin 2 × Bool) (n + 1)).preimage
      FreeGroup.toWord_injective.injOn).toFinset.filter fun w : F =>
        FreeGroup.norm (w * w) = 2 * (n + 1)
    let samples := pool.powersetCard ⌈(3 : ℝ) ^ (((1 : ℝ) / 2 - δ) * n)⌉₊
    let shortProduct := fun T : Finset F =>
      ∃ l : List F, l.length ≤ A ∧ l.prod ≠ 1 ∧ FreeGroup.norm l.prod ≤ n ∧
        ∀ x ∈ l, ∃ r ∈ T, ∃ g : F, x = g * r * g⁻¹ ∨ x = g * r⁻¹ * g⁻¹
    samples.card < 2 * (samples.filter (fun R : Finset F => ∃ D ⊆ R,
      2 * D.card ≤ R.card ∧ ¬ shortProduct (R \ D))).card


lemma finite_maximizer (n : ℕ) : ∃ K : Subgroup F, K.Normal ∧ noShort K n ∧
    IsGreatest (attainable n) (relationCount K n) := by
  have hsphere : {w : F | FreeGroup.norm w = n + 1}.Finite :=
    (List.finite_length_eq (Fin 2 × Bool) (n + 1)).preimage FreeGroup.toWord_injective.injOn
  have hbounded : BddAbove (attainable n) := by
    refine ⟨{w : F | FreeGroup.norm w = n + 1}.ncard, ?_⟩
    rintro _ ⟨K, _, _, rfl⟩
    exact Set.ncard_le_ncard (fun _ hw => hw.2) hsphere
  have hne : (attainable n).Nonempty := by
    refine ⟨_, ⊥, inferInstance, ?_, rfl⟩
    intro w hw _
    exact Subgroup.mem_bot.mp hw
  obtain ⟨_, hgreatest⟩ := hbounded.exists_isGreatest_of_nonempty hne
  obtain ⟨K, hK, hshort, heq⟩ := hgreatest.1
  exact ⟨K, hK, hshort, heq.symm ▸ hgreatest⟩


lemma relators_le_relationCount (n : ℕ) (T : Finset F)
    (hlen : ∀ w ∈ T, FreeGroup.norm w = n + 1) :
    T.card ≤ relationCount (Subgroup.normalClosure (T : Set F)) n := by
  have hsphere : {w : F | FreeGroup.norm w = n + 1}.Finite :=
    (List.finite_length_eq (Fin 2 × Bool) (n + 1)).preimage FreeGroup.toWord_injective.injOn
  rw [← Set.ncard_coe_finset, relationCount]
  apply Set.ncard_le_ncard _ (hsphere.subset fun _ hw => hw.2)
  exact fun w hw => ⟨Subgroup.subset_normalClosure hw, hlen w hw⟩

lemma intersecting_majorities {α : Type*} {s u v : Finset α}
    (hu : s.card < 2 * u.card) (hv : s.card < 2 * v.card) (hus : u ⊆ s) (hvs : v ⊆ s) :
    ∃ x ∈ u, x ∈ v := by
  classical
  have hUnion := Finset.card_le_card (Finset.union_subset hus hvs)
  have hSum := Finset.card_union_add_card_inter u v
  have hNonempty : 0 < (u ∩ v).card := by omega
  obtain ⟨x, hx⟩ := Finset.card_pos.mp hNonempty
  exact ⟨x, Finset.mem_inter.mp hx⟩


lemma growth_of_eventual_bounds (f : ℕ → ℕ)
    (h : ∀ δ : ℝ, 0 < δ → δ < 1 / 2 → ∀ᶠ n : ℕ in atTop,
      (3 : ℝ) ^ (((1 : ℝ) / 2 - δ) * n) ≤ 2 * (f n : ℝ)) :
    ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ => (f n : ℝ) /
      (3 : ℝ) ^ (((1 : ℝ) / 2 - ε) * n)) atTop atTop := by
  intro ε hε
  let δ := min (ε / 2) (1 / 4)
  have hdpos : 0 < δ := lt_min (by positivity) (by norm_num)
  have hde : δ < ε := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hdh : δ < 1 / 2 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have harg : Tendsto (fun n : ℕ => (ε - δ) * (n : ℝ)) atTop atTop :=
    Tendsto.const_mul_atTop (sub_pos.mpr hde) tendsto_natCast_atTop_atTop
  have hexp : Tendsto (fun n : ℕ => (3 : ℝ) ^ ((ε - δ) * n)) atTop atTop :=
    (tendsto_rpow_atTop_of_base_gt_one 3 (by norm_num)).comp harg
  apply tendsto_atTop_mono' _ _ (hexp.atTop_div_const (by norm_num : (0 : ℝ) < 2))
  filter_upwards [h δ hdpos hdh] with n hn
  change (3 : ℝ) ^ ((ε - δ) * n) / 2 ≤ (f n : ℝ) / _
  apply (le_div_iff₀ (by positivity)).2
  rw [div_mul_eq_mul_div, ← Real.rpow_add (by norm_num : (0 : ℝ) < 3)]
  apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).2
  rw [show (ε - δ) * (n : ℝ) + (1 / 2 - ε) * n = (1 / 2 - δ) * n by ring]
  linarith

theorem main : H1 → H2 → type_of% @OMA.S_mo_55737.main := by
  intro localBound deletion
  choose K hK using finite_maximizer
  refine ⟨K, hK, growth_of_eventual_bounds _ ?_⟩
  intro δ hδ hhalf
  obtain ⟨A, hA⟩ := localBound δ hδ hhalf
  filter_upwards [hA, deletion δ hδ hhalf A] with n hlocal hdelete
  obtain ⟨R, hleft, hright⟩ := intersecting_majorities hlocal hdelete
    (Finset.filter_subset ..) (Finset.filter_subset ..)
  obtain ⟨hin, witness⟩ := Finset.mem_filter.mp hleft
  obtain ⟨_, D, hDR, hcost, hclear⟩ := Finset.mem_filter.mp hright
  have hR := Finset.mem_powersetCard.mp hin
  let T := R \ D
  have hTR : T ⊆ R := Finset.sdiff_subset
  have hshort : noShort (Subgroup.normalClosure (T : Set F)) n := by
    by_contra hbad
    exact hclear (witness T hTR hbad)
  have hlen : ∀ w ∈ T, FreeGroup.norm w = n + 1 := by
    intro w hw
    have hpool := hR.1 (hTR hw)
    have hwLength := (Set.Finite.mem_toFinset (a := w) _).mp (Finset.mem_filter.mp hpool).1
    exact hwLength
  have hcnt := relators_le_relationCount n T hlen
  have hmax := (hK n).2.2.2 (show relationCount (Subgroup.normalClosure (T : Set F)) n ∈
    attainable n from ⟨_, inferInstance, hshort, rfl⟩)
  have hsum : T.card + D.card = R.card := Finset.card_sdiff_add_card_eq_card hDR
  have hnat : R.card ≤ 2 * relationCount (K n) n := by omega
  rw [hR.2] at hnat
  exact (Nat.le_ceil _).trans (by exact_mod_cast hnat)

end OMA.R_mo_55737_R1
