import OMAReductions.R_VizingConjecture_vizing_conjecture_R1_H2_R1_H2_R1
import Mathlib

/-!
# Brešar's normal form for graphs with domination number three

Credit: @mht77

Observations 3 and 4 of Brešar (Electron. J. Combin. 22(3), 2015, P3.38); a known result.
Take `G'` maximal among the graphs above `G` with domination number three. No single vertex
dominates `G'`, so some `p` misses some `q`. Adding the edge `p q` gives a graph with domination
number at most two, hence with a dominating set `D` of size at most two. `D` does not dominate
`G'`, and the only vertex it can fail to dominate there is an endpoint of the new edge whose
other endpoint lies in `D`. Naming that endpoint in `D` again `p` and the undominated one `q`,
and the other element of `D` (or `p` again) `b`, the closed neighbourhoods of `p` and `b` in
`G'` are everything except `q`.
-/

open SimpleGraph Finset

namespace OMA

variable {α : Type} [Fintype α] [DecidableEq α]

lemma vz3_mono (G₁ G₂ : SimpleGraph α) (hle : G₁ ≤ G₂) :
    G₂.dominationNumber ≤ G₁.dominationNumber := by
  obtain ⟨D, hD, hDc⟩ := exists_isNDominatingSet_dominationNumber G₁
  exact hDc ▸ dominationNumber_le_of_isDominating _ D fun v =>
    (hD v).imp id fun ⟨w, hw, h⟩ => ⟨w, hw, hle h⟩

end OMA

theorem OMA.solution : OMA.R_VizingConjecture_vizing_conjecture_R1_H2_R1_H2_R1.H1 := by
  intro α _ _ G hG
  obtain ⟨G', hGG', hmax⟩ :=
    Finite.exists_le_maximal (p := fun K : SimpleGraph α => K.dominationNumber = 3) hG
  have hG' : G'.dominationNumber = 3 := hmax.1
  refine ⟨G', fun x y h => hGG' h, hG', ?_⟩
  have hne : Nonempty α := by
    by_contra h
    rw [not_nonempty_iff] at h
    have := dominationNumber_le_of_isDominating G' ∅ fun v => (IsEmpty.false v).elim
    simp at this
    omega
  obtain ⟨a⟩ := hne
  obtain ⟨c, hca, hnac⟩ : ∃ c, c ≠ a ∧ ¬ G'.Adj c a := by
    by_contra hcon
    push Not at hcon
    have hdom : G'.IsDominating (({a} : Finset α) : Set α) := fun y => by
      by_cases hya : y = a
      · exact .inl (by simp [hya])
      · exact .inr ⟨a, by simp, hcon y hya⟩
    have := dominationNumber_le_of_isDominating G' _ hdom
    simp at this
    omega
  set G'' := SimpleGraph.fromRel fun x y => G'.Adj x y ∨ (x = a ∧ y = c)
  have hle : G' ≤ G'' := fun x y h => (fromRel_adj _ x y).2 ⟨h.ne, .inl (.inl h)⟩
  have hac'' : G''.Adj a c := (fromRel_adj _ a c).2 ⟨hca.symm, .inl (.inr ⟨rfl, rfl⟩)⟩
  have h2 : G''.dominationNumber ≤ 2 := by
    have h3 := OMA.vz3_mono G' G'' hle
    by_contra hlt
    have heq : G''.dominationNumber = 3 := by omega
    exact hnac (hmax.2 heq hle hac'').symm
  obtain ⟨D, hD, hDc⟩ := exists_isNDominatingSet_dominationNumber G''
  have hDnot : ¬ G'.IsDominating (D : Set α) := fun h => by
    have := dominationNumber_le_of_isDominating G' D h
    omega
  obtain ⟨q, hq⟩ : ∃ q, ¬ (q ∈ (D : Set α) ∨ ∃ w ∈ (D : Set α), G'.Adj q w) := by
    by_contra h
    push Not at h
    exact hDnot h
  push Not at hq
  obtain ⟨hqD, hqadj⟩ := hq
  obtain ⟨p, hpD, hqp⟩ : ∃ p ∈ D, G''.Adj q p := by
    rcases hD q with h | ⟨w, hw, h⟩
    · exact (hqD h).elim
    · exact ⟨w, hw, h⟩
  have hpq_new : ¬ G'.Adj q p := hqadj p hpD
  have hpq : p ≠ q := (G''.ne_of_adj hqp).symm
  -- every vertex other than `q` is dominated by `D` in `G'`
  have hcov : ∀ x, x ≠ q → x ∈ D ∨ ∃ w ∈ D, G'.Adj x w := by
    intro x hxq
    rcases hD x with h | ⟨w, hw, h⟩
    · exact .inl h
    · rw [fromRel_adj] at h
      have hqp' := (fromRel_adj _ q p).1 hqp
      rcases h with ⟨-, (h | ⟨hxa, hwc⟩) | (h | ⟨hwa, hxc⟩)⟩
      · exact .inr ⟨w, hw, h⟩
      · rcases hqp' with ⟨-, (h' | ⟨hqa, -⟩) | (h' | ⟨-, hqc⟩)⟩
        · exact (hpq_new h').elim
        · exact (hxq (hxa.trans hqa.symm)).elim
        · exact (hpq_new h'.symm).elim
        · exact (hqD (by rw [hqc, ← hwc]; exact hw)).elim
      · exact .inr ⟨w, hw, h.symm⟩
      · rcases hqp' with ⟨-, (h' | ⟨hqa, -⟩) | (h' | ⟨-, hqc⟩)⟩
        · exact (hpq_new h').elim
        · exact (hqD (by rw [hqa, ← hwa]; exact hw)).elim
        · exact (hpq_new h'.symm).elim
        · exact (hxq (hxc.trans hqc.symm)).elim
  have hDcard : D.card ≤ 2 := by omega
  obtain ⟨b, hbD, hDpb⟩ : ∃ b ∈ D, ∀ d ∈ D, d = p ∨ d = b := by
    by_cases hne : (D.erase p).Nonempty
    · obtain ⟨b, hb⟩ := hne
      refine ⟨b, mem_of_mem_erase hb, fun d hd => ?_⟩
      by_cases hdp : d = p
      · exact .inl hdp
      · have hc1 : (D.erase p).card ≤ 1 := by
          rw [card_erase_of_mem hpD]
          omega
        exact .inr (card_le_one.1 hc1 d (mem_erase.2 ⟨hdp, hd⟩) b hb)
    · refine ⟨p, hpD, fun d hd => .inl ?_⟩
      by_contra hdp
      exact hne ⟨d, mem_erase.2 ⟨hdp, hd⟩⟩
  refine ⟨p, b, q, fun x => ⟨?_, ?_⟩⟩
  · rintro (rfl | h | rfl | h) hxq
    · exact hpq hxq
    · exact hqadj p hpD (hxq ▸ h)
    · exact hqD (hxq ▸ hbD)
    · exact hqadj b hbD (hxq ▸ h)
  · intro hxq
    rcases hcov x hxq with h | ⟨w, hw, h⟩
    · rcases hDpb x h with rfl | rfl
      · exact .inl rfl
      · exact .inr (.inr (.inl rfl))
    · rcases hDpb w hw with rfl | rfl
      · exact .inr (.inl h)
      · exact .inr (.inr (.inr h))
