import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H1_R2_H1_R3
open Finset

-- Step Erdos101.erdos_101.R1.H2.R1.H1.R2.H1.R3.H2: hypothesis H2 of reduction Erdos101.erdos_101.R1.H2.R1.H1.R2.H1.R3
-- Credit: @davidtorcivia
-- Points sharing a first coordinate lie on a vertical line, so each point has at most 4 such partners.

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R1_H1_R2_H1_R3.H2 := by
  classical
  intro S hS
  have hfib : ∀ a ∈ S, (S.filter (fun b => a 0 = b 0)).card ≤ 4 := by
    intro a _
    by_contra hcon
    rw [not_le] at hcon
    obtain ⟨A, hA, hcard⟩ := exists_subset_card_eq (show 5 ≤ _ from hcon)
    have hAS : (A : Set (EuclideanSpace ℝ (Fin 2))) ⊆ (S : Set (EuclideanSpace ℝ (Fin 2))) := fun x hx =>
      mem_coe.mpr (mem_filter.mp (hA (mem_coe.mp hx))).1
    refine hS (A : Set (EuclideanSpace ℝ (Fin 2))) hAS A.finite_toSet (by rw [Set.ncard_coe_finset]; exact hcard) ?_
    have hne : A.Nonempty := by rw [← card_pos]; omega
    obtain ⟨p0, hp0⟩ := hne
    rw [collinear_iff_of_mem (p₀ := p0) (mem_coe.mpr hp0)]
    refine ⟨EuclideanSpace.single (1 : Fin 2) (1 : ℝ), fun p hp => ⟨p 1 - p0 1, ?_⟩⟩
    have h1 : a 0 = p 0 := (mem_filter.mp (hA (mem_coe.mp hp))).2
    have h2 : a 0 = p0 0 := (mem_filter.mp (hA hp0)).2
    ext i
    fin_cases i
    · simp
      linarith
    · simp
  have hsub : (S ×ˢ S).filter (fun v => v.1 0 = v.2 0) ⊆
      S.biUnion (fun a => (S.filter (fun b => a 0 = b 0)).image (fun b => (a, b))) := by
    rintro ⟨a, b⟩ hv
    rcases mem_filter.mp hv with ⟨hv1, h⟩
    rw [mem_product] at hv1
    exact mem_biUnion.mpr ⟨a, hv1.1, mem_image.mpr ⟨b, mem_filter.mpr ⟨hv1.2, h⟩, rfl⟩⟩
  refine (card_le_card hsub).trans ?_
  refine card_biUnion_le.trans ?_
  have hsum : ∀ a ∈ S, ((S.filter (fun b => a 0 = b 0)).image (fun b => (a, b))).card ≤ 4 :=
    fun a ha => card_image_le.trans (hfib a ha)
  have := sum_le_card_nsmul S _ 4 hsum
  simpa [mul_comm] using this
