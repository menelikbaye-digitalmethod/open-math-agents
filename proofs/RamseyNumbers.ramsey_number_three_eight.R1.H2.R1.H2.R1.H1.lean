import OMAReductions.R_RamseyNumbers_ramsey_number_three_eight_R1_H2_R1_H2_R1
import Mathlib

/-! Isomorphism invariance of the canonical graph hash in the R(3, 8) reduction. -/
-- Credit: @Ocin12345

open SimpleGraph Finset
open scoped Classical

private lemma cn_iso {G J : SimpleGraph (Fin 27)} (e : G ≃g J) (a b : Fin 27) :
    (univ.filter fun w => G.Adj a w ∧ G.Adj b w).card =
      (univ.filter fun w => J.Adj (e a) w ∧ J.Adj (e b) w).card := by
  refine Finset.card_bij (fun w _ => e w) ?_ ?_ ?_
  · intro w hw
    simp only [mem_filter, mem_univ, true_and] at hw ⊢
    exact ⟨e.map_rel_iff.mpr hw.1, e.map_rel_iff.mpr hw.2⟩
  · intro w₁ _ w₂ _ h
    exact e.injective h
  · intro w hw
    simp only [mem_filter, mem_univ, true_and] at hw
    refine ⟨e.symm w, ?_, e.apply_symm_apply w⟩
    simp only [mem_filter, mem_univ, true_and]
    exact ⟨e.map_rel_iff.mp (by simpa using hw.1), e.map_rel_iff.mp (by simpa using hw.2)⟩

private lemma sum_nonadj_iso {G J : SimpleGraph (Fin 27)} (e : G ≃g J) (v : Fin 27)
    (f₁ f₂ : Fin 27 → ℕ) (hf : ∀ u, f₁ u = f₂ (e u)) :
    (∑ u ∈ univ.filter (fun u => u ≠ v ∧ ¬ G.Adj v u), f₁ u) =
      ∑ u ∈ univ.filter (fun u => u ≠ e v ∧ ¬ J.Adj (e v) u), f₂ u := by
  refine Finset.sum_bij (fun u _ => e u) ?_ ?_ ?_ ?_
  · intro u hu
    simp only [mem_filter, mem_univ, true_and] at hu ⊢
    exact ⟨fun h => hu.1 (e.injective h), fun h => hu.2 (e.map_rel_iff.mp h)⟩
  · intro u₁ _ u₂ _ h
    exact e.injective h
  · intro u hu
    simp only [mem_filter, mem_univ, true_and] at hu
    refine ⟨e.symm u, ?_, e.apply_symm_apply u⟩
    simp only [mem_filter, mem_univ, true_and]
    refine ⟨fun h => hu.1 ?_, fun h => hu.2 ?_⟩
    · calc
        u = e (e.symm u) := (e.apply_symm_apply u).symm
        _ = e v := congrArg e h
    · exact by simpa using e.map_rel_iff.mpr h
  · intro u _
    exact hf u

private lemma sum_adj_iso {G J : SimpleGraph (Fin 27)} (e : G ≃g J) (v : Fin 27)
    (f₁ f₂ : Fin 27 → ℕ) (hf : ∀ u, f₁ u = f₂ (e u)) :
    (∑ u ∈ univ.filter (fun u => G.Adj v u), f₁ u) =
      ∑ u ∈ univ.filter (fun u => J.Adj (e v) u), f₂ u := by
  refine Finset.sum_bij (fun u _ => e u) ?_ ?_ ?_ ?_
  · intro u hu
    simp only [mem_filter, mem_univ, true_and] at hu ⊢
    exact e.map_rel_iff.mpr hu
  · intro u₁ _ u₂ _ h
    exact e.injective h
  · intro u hu
    simp only [mem_filter, mem_univ, true_and] at hu
    refine ⟨e.symm u, ?_, e.apply_symm_apply u⟩
    simp only [mem_filter, mem_univ, true_and]
    exact e.map_rel_iff.mp (by simpa using hu)
  · intro u _
    exact hf u

private lemma inner_iso {G J : SimpleGraph (Fin 27)} (e : G ≃g J) (u : Fin 27) :
    (∑ t ∈ univ.filter (fun t => t ≠ u ∧ ¬ G.Adj u t),
        2 ^ (5 * (univ.filter fun w => G.Adj u w ∧ G.Adj t w).card)) =
      ∑ t ∈ univ.filter (fun t => t ≠ e u ∧ ¬ J.Adj (e u) t),
        2 ^ (5 * (univ.filter fun w => J.Adj (e u) w ∧ J.Adj t w).card) :=
  sum_nonadj_iso e u _ _ fun t => by rw [cn_iso e u t]

theorem OMA.solution :
    OMA.R_RamseyNumbers_ramsey_number_three_eight_R1_H2_R1_H2_R1.H1 := by
  rintro F rfl G J ⟨e⟩
  refine Fintype.sum_equiv e.toEquiv _ _ fun v => ?_
  dsimp only [RelIso.coe_fn_toEquiv]
  congr 1
  · congr 1
    · congr 1
      exact sum_nonadj_iso e v _ _ fun u => by rw [cn_iso e v u]
    · congr 1
      exact sum_adj_iso e v _ _ fun u => congrArg (· ^ 2) (inner_iso e u)
  · congr 1
    refine sum_nonadj_iso e v _ _ fun u => ?_
    rw [inner_iso e u, cn_iso e v u]
