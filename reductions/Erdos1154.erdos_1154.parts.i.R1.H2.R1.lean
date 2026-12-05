import OMAReductions.R_Erdos1154_erdos_1154_parts_i_R1
import Mathlib.SetTheory.Cardinal.Subfield

-- Reduction Erdos1154.erdos_1154.parts.i.R1.H2.R1 of step Erdos1154.erdos_1154.parts.i.R1.H2
-- Credit: @Alewawa

namespace OMA.R_Erdos1154_erdos_1154_parts_i_R1_H2_R1

open Set MeasureTheory
open scoped Cardinal ENNReal

/-- A small ambient set with many choices for adjoining a generator. -/
def H1 : Prop :=
  ∀ x : ℝ, 0 < x → x < 1 →
    ∃ D : Set ℝ, dimH D ≤ ENNReal.ofReal x ∧
      ((⊥ : Subring ℝ) : Set ℝ) ⊆ D ∧
      ∀ R : Subring ℝ, (R : Set ℝ).Countable → (R : Set ℝ) ⊆ D →
        ENNReal.ofReal x ≤ dimH {y : ℝ | (Subring.closure (insert y (R : Set ℝ)) : Set ℝ) ⊆ D}

/-- Sets of dimension below the threshold have a cofinal family indexed by a
well-order with countable initial segments. -/
def H2 : Prop :=
  ∀ x : ℝ, 0 < x → x < 1 →
    ∃ (ι : Type) (_ : LinearOrder ι) (_ : WellFoundedLT ι) (B : ι → Set ℝ),
      (∀ i : ι, (Iio i).Countable) ∧
      (∀ i, dimH (B i) < ENNReal.ofReal x) ∧
      ∀ E : Set ℝ, dimH E < ENNReal.ofReal x → ∃ i, E ⊆ B i

private theorem countable_ringClosure {s : Set ℝ} (hs : s.Countable) :
    (Subring.closure s : Set ℝ).Countable := by
  have hF : (Subfield.closure s : Set ℝ).Countable :=
    Cardinal.le_aleph0_iff_set_countable.mp
      ((Subfield.cardinalMk_closure_le_max s).trans
        (max_le (Cardinal.le_aleph0_iff_set_countable.mpr hs) le_rfl))
  have hle : Subring.closure s ≤ (Subfield.closure s).toSubring :=
    Subring.closure_le.mpr fun _ hz => Subfield.subset_closure hz
  exact hF.mono hle

private theorem iSup_subset_ambient {ι : Type} [LinearOrder ι]
    {D : Set ℝ} (hbot : ((⊥ : Subring ℝ) : Set ℝ) ⊆ D)
    {F : ι → Subring ℝ} (hF : Monotone F) (hD : ∀ i, (F i : Set ℝ) ⊆ D) :
    ((⨆ i, F i : Subring ℝ) : Set ℝ) ⊆ D := by
  cases isEmpty_or_nonempty ι
  · simpa only [iSup_of_empty] using hbot
  · rw [Subring.coe_iSup_of_directed hF.directed_le]
    exact iUnion_subset hD

private theorem countable_iSup_ring {ι : Type} [Countable ι] {F : ι → Subring ℝ}
    (hF : ∀ i, (F i : Set ℝ).Countable) :
    ((⨆ i, F i : Subring ℝ) : Set ℝ).Countable := by
  refine (countable_ringClosure (countable_iUnion hF)).mono ?_
  exact show (⨆ i, F i) ≤ Subring.closure (⋃ i, (F i : Set ℝ)) from
    iSup_le fun i _ hz => Subring.subset_closure (mem_iUnion.mpr ⟨i, hz⟩)

theorem main : H1 → H2 → OMA.R_Erdos1154_erdos_1154_parts_i_R1.H2 := by
  classical
  intro hGeo hCover x hx hx'
  obtain ⟨D, hD, hbot, hAdjoin⟩ := hGeo x hx hx'
  obtain ⟨ι, hι, hw, B, hCount, hSmall, hCofinal⟩ := hCover x hx hx'
  let Good (R : Subring ℝ) := (R : Set ℝ).Countable ∧ (R : Set ℝ) ⊆ D
  have extend (i : ι) (R : Subring ℝ) (hR : Good R) :
      ∃ S : Subring ℝ, R ≤ S ∧ Good S ∧ ¬ (S : Set ℝ) ⊆ B i := by
    have hA := hAdjoin R hR.1 hR.2
    have hAB :
        ¬ {y : ℝ | (Subring.closure (insert y (R : Set ℝ)) : Set ℝ) ⊆ D} ⊆ B i :=
      fun h => (hSmall i).not_ge (hA.trans (dimH_mono h))
    obtain ⟨y, hy, hyB⟩ := not_subset.mp hAB
    refine ⟨Subring.closure (insert y (R : Set ℝ)), ?_, ?_, ?_⟩
    · exact fun _ hz => Subring.subset_closure (Or.inr hz)
    · exact ⟨countable_ringClosure (hR.1.insert y), hy⟩
    · exact fun h => hyB (h (Subring.subset_closure (mem_insert y _)))
  choose grow hGrow using extend
  let prior (i : ι) (prev : ∀ j : ι, j < i → Subring ℝ) :=
    ⨆ j : Iio i, prev j.val j.property
  let step (i : ι) (prev : ∀ j : ι, j < i → Subring ℝ) :=
    if h : Good (prior i prev) then grow i (prior i prev) h else prior i prev
  let F : ι → Subring ℝ := wellFounded_lt.fix step
  have hStep (i : ι) : F i = step i (fun j _ => F j) :=
    WellFounded.fix_eq _ _ _
  have hMono : Monotone F := by
    apply monotone_iff_forall_lt.mpr
    intro j i hji
    have hle : F j ≤ prior i (fun k _ => F k) :=
      le_iSup (fun k : Iio i => F k) ⟨j, hji⟩
    apply hle.trans
    rw [hStep i]
    unfold step
    split
    · exact (hGrow _ _ _).1
    · exact le_rfl
  have hStages (i : ι) : Good (F i) ∧ ¬ (F i : Set ℝ) ⊆ B i := by
    induction i using WellFoundedLT.induction with
    | ind i ih =>
      let : Countable (Iio i) := (hCount i).to_subtype
      have hPrior : Good (prior i (fun j _ => F j)) := by
        refine ⟨countable_iSup_ring (fun j : Iio i => (ih j.val j.property).1.1), ?_⟩
        exact iSup_subset_ambient hbot
          (fun j k hjk => hMono (show j.val ≤ k.val from hjk))
          (fun j : Iio i => (ih j.val j.property).1.2)
      rw [hStep i, show step i (fun j _ => F j) =
        grow i (prior i (fun j _ => F j)) hPrior from dif_pos hPrior]
      exact (hGrow _ _ _).2
  let R := ⨆ i, F i
  have hRD : (R : Set ℝ) ⊆ D := iSup_subset_ambient hbot hMono (fun i => (hStages i).1.2)
  refine ⟨R, le_antisymm ((dimH_mono hRD).trans hD) ?_⟩
  by_contra! hDim
  obtain ⟨i, hi⟩ := hCofinal (R : Set ℝ) hDim
  exact (hStages i).2 (fun y hy => hi (le_iSup F i hy))

end OMA.R_Erdos1154_erdos_1154_parts_i_R1_H2_R1
