import OMAStatements.S_mo_289832
import Mathlib

/-!
# Proof for mo-289832: every null class is the class of negligible sets of a measure

AI-assisted (Claude). Credit: @timlantin. Statement credit: @faddat.

Take the measure which is `0` on measurable members of the class and `∞` on the other
measurable sets. It is countably additive because the class is a down set closed under
countable unions. A member `N` of the class is contained in the measurable member `N ∪ N'`
given by complementation; conversely a subset of a measurable member is a member.
-/

namespace OMA.P289832

open MeasureTheory

theorem exists_measure {α : Type} [MeasurableSpace α] (X : Set (Set α))
    (hempty : (∅ : Set α) ∈ X)
    (hdown : ∀ A ∈ X, ∀ B : Set α, B ⊆ A → B ∈ X)
    (hunion : ∀ f : ℕ → Set α, (∀ n, f n ∈ X) → (⋃ n, f n) ∈ X) :
    ∃ μ : Measure α, ∀ s, MeasurableSet s → (μ s = 0 ↔ s ∈ X) := by
  classical
  refine ⟨Measure.ofMeasurable (fun s _ => if s ∈ X then 0 else ⊤) (by simp [hempty]) ?_, ?_⟩
  · intro f hf _
    by_cases h : ∀ n, f n ∈ X
    · simp [h, hunion f h]
    · push_neg at h
      obtain ⟨n, hn⟩ := h
      have hU : (⋃ i, f i) ∉ X := fun hU => hn (hdown _ hU _ (Set.subset_iUnion f n))
      rw [if_neg hU]
      symm
      apply ENNReal.tsum_eq_top_of_eq_top
      exact ⟨n, by simp [hn]⟩
  · intro s hs
    rw [Measure.ofMeasurable_apply s hs]
    simp

end OMA.P289832

theorem OMA.solution : type_of% @OMA.S_mo_289832.main := by
  intro α _ X hne hdown hunion hcomp
  have hempty : (∅ : Set α) ∈ X := by
    obtain ⟨A, hA⟩ := hne
    exact hdown A hA ∅ (Set.empty_subset _)
  obtain ⟨μ, key⟩ := OMA.P289832.exists_measure X hempty hdown hunion
  refine ⟨μ, ?_⟩
  ext N
  constructor
  · intro hN
    obtain ⟨A', hA', -, hm⟩ := hcomp N hN
    refine ⟨N ∪ A', hm, Set.subset_union_left, (key _ hm).2 ?_⟩
    have hU := hunion (fun n => if n = 0 then N else A') (by intro n; split_ifs <;> assumption)
    refine hdown _ hU _ ?_
    intro x hx
    rcases hx with hx | hx
    · exact Set.mem_iUnion.2 ⟨0, by simpa using hx⟩
    · exact Set.mem_iUnion.2 ⟨1, by simpa using hx⟩
  · rintro ⟨N', hm, hsub, h0⟩
    exact hdown _ ((key _ hm).1 h0) _ hsub
