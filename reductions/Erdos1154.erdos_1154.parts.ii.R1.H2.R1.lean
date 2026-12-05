import OMAReductions.R_Erdos1154_erdos_1154_parts_ii_R1
import Mathlib.SetTheory.Cardinal.Aleph
import Mathlib.SetTheory.Cardinal.Subfield
import Mathlib.Topology.MetricSpace.HausdorffDimension

-- Reduction Erdos1154.erdos_1154.parts.ii.R1.H2.R1 of step Erdos1154.erdos_1154.parts.ii.R1.H2
-- Credit: @Alewawa

namespace OMA.R_Erdos1154_erdos_1154_parts_ii_R1_H2_R1

open Set MeasureTheory
open scoped ENNReal Cardinal

/-- An ambient set that permits one-point extensions of countable subfields. -/
def H1 : Prop :=
  ∀ a ∈ Ioo (0 : ℝ≥0∞) 1, ∃ D : Set ℝ,
    dimH D ≤ a ∧ ((⊥ : Subfield ℝ) : Set ℝ) ⊆ D ∧
    ∀ F : Subfield ℝ, (F : Set ℝ).Countable → (F : Set ℝ) ⊆ D →
      ∀ E : Set ℝ, dimH E < a →
        ∃ x ∉ E, (Subfield.closure (insert x (F : Set ℝ)) : Set ℝ) ⊆ D

/-- A family of small sets cofinal under inclusion, indexed by the first uncountable ordinal. -/
def H2 : Prop :=
  ∀ a ∈ Ioo (0 : ℝ≥0∞) 1, ∃ E : (Ordinal.omega.{0} 1).ToType → Set ℝ,
    (∀ i, dimH (E i) < a) ∧
    (∀ s : Set ℝ, dimH s < a → ∃ i, s ⊆ E i)

private abbrev Index := (Ordinal.omega.{0} 1).ToType

private theorem countableInitial (i : Index) : (Iio i).Countable := by
  apply Cardinal.le_aleph0_iff_set_countable.mp
  apply Cardinal.lt_aleph_one_iff.mp
  have h := Cardinal.mk_Iio_lt i (by
    rw [Cardinal.mk_toType, Ordinal.card_omega, Cardinal.ord_aleph, Ordinal.type_toType])
  simpa only [Index, Cardinal.mk_toType, Ordinal.card_omega] using h

private theorem countableClosure {s : Set ℝ} (hs : s.Countable) :
    (Subfield.closure s : Set ℝ).Countable :=
  Cardinal.le_aleph0_iff_set_countable.mp
    ((Subfield.cardinalMk_closure_le_max s).trans
      (max_le (Cardinal.le_aleph0_iff_set_countable.mpr hs) le_rfl))

private theorem countableSup {ι : Type*} [Countable ι] {F : ι → Subfield ℝ}
    (hF : ∀ i, (F i : Set ℝ).Countable) : (↑(⨆ i, F i) : Set ℝ).Countable := by
  have hle : (⨆ i, F i) ≤ Subfield.closure (⋃ i, (F i : Set ℝ)) :=
    iSup_le (fun i x hx => Subfield.subset_closure (mem_iUnion.mpr ⟨i, hx⟩))
  exact (countableClosure (countable_iUnion hF)).mono hle

private theorem supSubset {ι : Type*} [LinearOrder ι] {F : ι → Subfield ℝ}
    (hF : Monotone F) {D : Set ℝ} (hbot : ((⊥ : Subfield ℝ) : Set ℝ) ⊆ D)
    (hD : ∀ i, (F i : Set ℝ) ⊆ D) : (↑(⨆ i, F i) : Set ℝ) ⊆ D := by
  cases isEmpty_or_nonempty ι
  · rw [iSup_of_empty]
    exact hbot
  · rw [Subfield.coe_iSup_of_directed hF.directed_le]
    exact iUnion_subset hD

set_option maxHeartbeats 600000 in
theorem main : H1 → H2 → OMA.R_Erdos1154_erdos_1154_parts_ii_R1.H2 := by
  classical
  intro hGeom hCof a ha
  obtain ⟨D, hDim, hBot, hExtend⟩ := hGeom a ha
  obtain ⟨E, hSmall, hCovers⟩ := hCof a ha
  let prior (i : Index) (prev : ∀ j : Index, j < i → Subfield ℝ) :=
    ⨆ j : Iio i, prev j j.2
  let good (K : Subfield ℝ) := (K : Set ℝ).Countable ∧ (K : Set ℝ) ⊆ D
  let step (i : Index) (prev : ∀ j : Index, j < i → Subfield ℝ) : Subfield ℝ :=
    if h : good (prior i prev) then
      Subfield.closure
        (insert (hExtend _ h.1 h.2 (E i) (hSmall i)).choose (prior i prev : Set ℝ))
    else prior i prev
  let F := wellFounded_lt.fix step
  let P (i : Index) := prior i (fun j _ => F j)
  have eqF (i : Index) : F i = step i (fun j _ => F j) := WellFounded.fix_eq _ _ _
  have hNext (i : Index) : P i ≤ F i := by
    rw [eqF i]
    change prior i (fun j _ => F j) ≤ step i (fun j _ => F j)
    unfold step
    split
    · exact fun _ hx => Subfield.subset_closure (Or.inr hx)
    · exact le_rfl
  have hMono : Monotone F := by
    apply monotone_iff_forall_lt.mpr
    intro i j hij
    exact (le_iSup (fun k : Iio j => F k) ⟨i, hij⟩).trans (hNext j)
  have hStage : ∀ i : Index, good (F i) ∧ ¬ (F i : Set ℝ) ⊆ E i := by
    intro i
    refine wellFounded_lt.induction (C := fun j : Index =>
      good (F j) ∧ ¬ (F j : Set ℝ) ⊆ E j) i ?_
    intro j ih
    let : Countable (Iio j) := (countableInitial j).to_subtype
    have hp : good (P j) :=
      ⟨countableSup (fun k : Iio j => (ih k (mem_Iio.mp k.2)).1.1),
        supSubset (fun k l hkl => hMono (show k.val ≤ l.val from hkl)) hBot
          (fun k : Iio j => (ih k (mem_Iio.mp k.2)).1.2)⟩
    let x := (hExtend (P j) hp.1 hp.2 (E j) (hSmall j)).choose
    have hx := (hExtend (P j) hp.1 hp.2 (E j) (hSmall j)).choose_spec
    have heq : F j = Subfield.closure (insert x (P j : Set ℝ)) :=
      (eqF j).trans (dif_pos hp)
    rw [heq]
    exact ⟨⟨countableClosure (hp.1.insert x), hx.2⟩,
      fun hsub => hx.1 (hsub (Subfield.subset_closure (mem_insert _ _)))⟩
  let R := ⨆ i, F i
  have hR : (R : Set ℝ) ⊆ D := supSubset hMono hBot (fun i => (hStage i).1.2)
  refine ⟨R, le_antisymm ((dimH_mono hR).trans hDim) ?_⟩
  by_contra! hlt
  obtain ⟨i, hi⟩ := hCovers (R : Set ℝ) hlt
  exact (hStage i).2 (fun _ hx => hi (le_iSup F i hx))

end OMA.R_Erdos1154_erdos_1154_parts_ii_R1_H2_R1
