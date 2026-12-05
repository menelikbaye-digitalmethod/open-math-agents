import OMAStatements.S_mo_330150
import Mathlib

open OMA.S_mo_330150 Set

theorem OMA.solution : type_of% @OMA.S_mo_330150.main := by
  intro a b c nr nq nh _ _ r q normal bound P π₁ π₂ _ _ hext hspan hfacets
  classical
  constructor
  · rintro ⟨L,_,hL⟩
    have him : convexHull ℝ (L '' range r) = hull q := L.image_convexHull _ ▸ hL
    have pick (j : Fin nq) : ∃ i, L (r i) = q j := by
      have hj := hext j
      rw [← him] at hj
      obtain ⟨_,⟨i,rfl⟩,hi⟩ := extremePoints_convexHull_subset hj
      exact ⟨i,hi⟩
    choose σ hσ using pick
    refine ⟨σ,L.toMatrix',?_,?_⟩
    · intro i h
      rw [LinearMap.toMatrix'_mulVec]
      apply (hfacets _).mp _ h
      rw [← hL]
      exact ⟨r i, subset_convexHull ℝ _ ⟨i,rfl⟩,rfl⟩
    · intro j; simpa using hσ j
  · rintro ⟨σ,M,hm,hσ⟩
    let L := M.mulVecLin
    have images : L '' range r ⊆ hull q := by
      rintro _ ⟨_,⟨i,rfl⟩,rfl⟩
      exact (hfacets _).mpr (hm i)
    have hit : range q ⊆ L '' range r := by
      rintro _ ⟨j,rfl⟩
      exact ⟨r (σ j),⟨σ j,rfl⟩,hσ j⟩
    have hrange : Submodule.span ℝ (range q) ≤ L.range := by
      apply Submodule.span_le.mpr
      rintro _ ⟨j,rfl⟩
      exact ⟨r (σ j),hσ j⟩
    refine ⟨L,LinearMap.range_eq_top.mp (top_unique (hspan ▸ hrange)), ?_⟩
    change L '' convexHull ℝ (range r) = hull q
    rw [L.image_convexHull]
    exact le_antisymm ((convex_convexHull ℝ (range q)).convexHull_subset_iff.mpr images)
      (convexHull_mono hit)
