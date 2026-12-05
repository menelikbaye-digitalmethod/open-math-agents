import OMAStatements.S_mo_351565
import Mathlib

open MeasureTheory Set OMA.S_mo_351565
open scoped ENNReal

namespace LTS351565

def R : Set ℝ := Set.range (fun q : ℚ => (q : ℝ))
def S : Set ℝ := Set.Icc (0 : ℝ) 1 \ R

lemma hRcnt : R.Countable := Set.countable_range _
lemma hRnull : (volume : Measure ℝ) R = 0 := hRcnt.measure_zero _
lemma hSmeas : MeasurableSet S := measurableSet_Icc.diff hRcnt.measurableSet
lemma hSvol : (volume : Measure ℝ) S = 1 := by
  have hh : (volume : Measure ℝ) (Set.Icc 0 1 \ R) = volume (Set.Icc (0 : ℝ) 1) :=
    measure_sdiff_null hRnull
  simpa [S, Real.volume_Icc] using hh
lemma hSfinite : (volume : Measure ℝ) S ≠ ∞ := by
  rw [hSvol]
  exact ENNReal.one_ne_top
lemma hexists : ∃ K : Set ℝ, K ⊆ S ∧ IsCompact K ∧ 0 < (volume : Measure ℝ) K := by
  have hpositive : (0 : ENNReal) < (volume : Measure ℝ) S := by rw [hSvol]; norm_num
  exact hSmeas.exists_lt_isCompact_of_ne_top hSfinite hpositive

end LTS351565

open LTS351565

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_351565.main) := by
  classical
  intro h
  obtain ⟨K, hKS, hKcompact, hKpos⟩ := hexists
  have hKclosed : IsClosed K := hKcompact.isClosed
  let f : ℝ → ℝ := fun x => if x ∈ K then (1 : ℝ) else 0
  have hf : Measurable f := by
    exact Measurable.ite hKclosed.measurableSet measurable_const measurable_const
  obtain ⟨A, hA, hleft⟩ := h 1 (by norm_num) f hf
  have hnull : (volume : Measure ℝ) ((A ∩ Set.Icc 0 1) ∪ {0}) = 0 := by
    apply le_antisymm
    · calc
        (volume : Measure ℝ) ((A ∩ Set.Icc 0 1) ∪ {0}) ≤ volume (A ∩ Set.Icc 0 1) + volume ({0} : Set ℝ) := measure_union_le _ _
        _ = 0 := by simp [hA]
    · exact bot_le
  have hnot : ¬ K ⊆ A ∪ {0} := by
    intro hh
    have hksub : K ⊆ (A ∩ Set.Icc (0 : ℝ) 1) ∪ {0} := by
      intro x hx
      rcases hh hx with ha | he
      · exact Or.inl ⟨ha, (hKS hx).1⟩
      · exact Or.inr he
    have hkzero : (volume : Measure ℝ) K = 0 := measure_mono_null hksub hnull
    exact (ne_of_gt hKpos) hkzero
  obtain ⟨t, htK, htNot⟩ := Set.not_subset.mp hnot
  have ht01 : t ∈ Set.Icc (0 : ℝ) 1 := (hKS htK).1
  have htNotA : t ∉ A := by
    intro ha
    exact htNot (Or.inl ha)
  have htNeZero : t ≠ 0 := by
    intro he
    exact htNot (Or.inr he)
  have htPos : 0 < t := lt_of_le_of_ne ht01.1 (Ne.symm htNeZero)
  obtain ⟨δ, hδ, N, hN, hnear⟩ := hleft t ht01 htNotA (1 / 2) (by norm_num)
  have hlow : max (0 : ℝ) (t - δ) < t := max_lt htPos (sub_lt_self t hδ)
  obtain ⟨q, hqlo, hqhi⟩ := exists_rat_btwn hlow
  have hqNotK : (q : ℝ) ∉ K := by
    intro hqK
    exact (hKS hqK).2 ⟨q, rfl⟩
  let U : Set ℝ := Set.Ioo (max 0 (t - δ)) t ∩ Kᶜ
  have hUopen : IsOpen U := isOpen_Ioo.inter hKclosed.isOpen_compl
  have hUne : U.Nonempty := ⟨(q : ℝ), ⟨hqlo, hqhi⟩, hqNotK⟩
  have hUpos : (0 : ENNReal) < (volume : Measure ℝ) U :=
    hUopen.measure_pos _ hUne
  have hUnotSub : ¬ U ⊆ N := by
    intro hSub
    have hh : U ⊆ N ∩ Set.Icc (0 : ℝ) 1 := by
      intro s hs
      have hsI := hs.1
      refine ⟨hSub hs, ?_⟩
      constructor
      · exact le_trans (le_max_left _ _) (le_of_lt hsI.1)
      · exact le_trans (le_of_lt hsI.2) ht01.2
    have hUz : (volume : Measure ℝ) U = 0 := measure_mono_null hh hN
    exact (ne_of_gt hUpos) hUz
  obtain ⟨s, hsU, hsNotN⟩ := Set.not_subset.mp hUnotSub
  have hs01 : s ∈ Set.Icc (0 : ℝ) 1 := by
    constructor
    · exact le_trans (le_max_left _ _) (le_of_lt hsU.1.1)
    · exact le_trans (le_of_lt hsU.1.2) ht01.2
  have hsδ : t - δ < s :=
    lt_of_le_of_lt (le_max_right _ _) hsU.1.1
  have hst : s ≤ t := le_of_lt hsU.1.2
  have bad := hnear s hs01 hsδ hst hsNotN
  have hft : f t = 1 := by simp [f, htK]
  have hfs : f s = 0 := by
    simp [f, show s ∉ K from hsU.2]
  rw [hft, hfs] at bad
  norm_num at bad

