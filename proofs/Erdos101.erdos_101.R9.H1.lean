import OMAReductions.R_Erdos101_erdos_101_R9
import Mathlib

open EuclideanGeometry in
open scoped Classical in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R9.H1 := fun S hnc => by
  have hfin : (linesWithPointsFor 4 (S : Set ℝ²)).Finite :=
    (S.finite_toSet.image2 (fun p q => line[ℝ, p, q]) S.finite_toSet).subset fun _ h =>
      let ⟨⟨p, hp, q, hq, _, he⟩, _⟩ := h; ⟨p, hp, q, hq, he⟩
  have key : ∀ L : AffineSubspace ℝ ℝ², ∃ w : Fin 3 → ℝ, L ∈ linesWithPointsFor 4 (S : Set ℝ²) →
      w ≠ 0 ∧ ∀ p : ℝ², p ∈ L ↔ w 0 * p 0 + w 1 * p 1 + w 2 = 0 := fun L => by
    by_cases hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)
    · obtain ⟨⟨a, -, b, -, hne, rfl⟩, -⟩ := hL
      exact ⟨_, fun _ => OMA.R_Erdos101_erdos_101_R9.homog_collinear_iff_cross_dot hne⟩
    · exact ⟨0, fun h => (hL h).elim⟩
  choose ν hν using key
  let f : ℝ² → Fin 3 → ℝ := fun p => ![p 0, p 1, 1]
  have hf : Function.Injective f := fun p q h => by
    ext i; fin_cases i <;> [exact congrFun h 0; exact congrFun h 1]
  have hνi : ∀ L1 ∈ hfin.toFinset, ∀ L2 ∈ hfin.toFinset, ∀ t : ℝ, ν L1 = t • ν L2 → L1 = L2 := by
    intro L1 h1 L2 h2 t ht
    have ht0 : t ≠ 0 := by
      rintro rfl; exact (hν L1 (hfin.mem_toFinset.mp h1)).1 (by simp [ht])
    refine SetLike.ext fun p => ?_
    rw [(hν L1 (hfin.mem_toFinset.mp h1)).2, (hν L2 (hfin.mem_toFinset.mp h2)).2, ht]
    simp only [Pi.smul_apply, smul_eq_mul]
    exact ⟨fun h => (mul_eq_zero.mp (by linear_combination h : t * _ = 0)).resolve_left ht0,
      fun h => by linear_combination t * h⟩
  refine ⟨S.image f, hfin.toFinset.image ν, Finset.card_image_of_injective _ hf,
    ?_, ?_, OMA.R_Erdos101_erdos_101_R9.homog_plane_five_free hnc, ?_, ?_, ?_⟩
  · rintro _ hp h0
    obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp hp
    simpa [f] using congrFun h0 2
  · rintro _ hu _ hv huv t ht
    obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨q, -, rfl⟩ := Finset.mem_image.mp hv
    have ht1 : t = 1 := by simpa [f] using (congrFun ht 2).symm
    exact huv (by rw [ht, ht1, one_smul])
  · rintro _ hw
    obtain ⟨L, hL, rfl⟩ := Finset.mem_image.mp hw
    have hL' := hfin.mem_toFinset.mp hL
    refine ⟨(hν L hL').1, ?_⟩
    rw [Finset.filter_image, Finset.card_image_of_injective _ hf]
    have he : ((S.filter (fun x => ν L 0 * f x 0 + ν L 1 * f x 1 + ν L 2 * f x 2 = 0) :
        Finset ℝ²) : Set ℝ²) = (L : Set ℝ²) ∩ S := by
      ext p; simp [f, ← (hν L hL').2 p, and_comm]
    rw [← Set.ncard_coe_finset, he]
    exact hL'.2
  · rintro _ h1 _ h2 hne t ht
    obtain ⟨L1, hL1, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨L2, hL2, rfl⟩ := Finset.mem_image.mp h2
    exact hne (by rw [hνi L1 hL1 L2 hL2 t ht])
  · rw [Set.ncard_eq_toFinset_card _ hfin]
    exact (Finset.card_image_of_injOn fun L1 h1 L2 h2 e =>
      hνi L1 h1 L2 h2 1 (by simpa using e)).ge
