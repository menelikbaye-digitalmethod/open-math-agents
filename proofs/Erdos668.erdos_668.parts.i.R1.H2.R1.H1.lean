import OMAReductions.R_Erdos668_erdos_668_parts_i_R1_H2_R1

namespace A7E668

open Filter
open scoped EuclideanGeometry Classical

noncomputable def toE (p : ℝ × ℝ) : ℝ² := !₂[p.1, p.2]

noncomputable def ofE (x : ℝ²) : ℝ × ℝ := (x 0, x 1)

lemma ofE_toE (p : ℝ × ℝ) : ofE (toE p) = p := by
  simp [ofE, toE]

lemma toE_ofE (x : ℝ²) : toE (ofE x) = x := by
  ext i
  fin_cases i <;> simp [toE, ofE]

lemma toE_injective : Function.Injective toE := fun p q h => by
  rw [← ofE_toE p, ← ofE_toE q, h]

lemma ofE_injective : Function.Injective ofE := fun x y h => by
  rw [← toE_ofE x, ← toE_ofE y, h]

lemma toE_zero : toE (0, 0) = 0 := by
  ext i
  fin_cases i <;> simp [toE]

lemma dist_sq (x y : ℝ²) :
    dist x y ^ 2 = ((ofE x).1 - (ofE y).1) ^ 2 + ((ofE x).2 - (ofE y).2) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two]
  simp [ofE, Real.dist_eq, sq_abs]

lemma dist_one_iff (x y : ℝ²) :
    dist x y = 1 ↔ ((ofE x).1 - (ofE y).1) ^ 2 + ((ofE x).2 - (ofE y).2) ^ 2 = 1 := by
  rw [← dist_sq]
  constructor
  · intro h
    rw [h]
    norm_num
  · intro h
    have h0 := dist_nonneg (x := x) (y := y)
    nlinarith

lemma count_eq (Y : Finset ℝ²) :
    (Y.offDiag.filter (fun p => dist p.1 p.2 = 1)).card =
      (((Y.image ofE) ×ˢ (Y.image ofE)).filter
        (fun pq : (ℝ × ℝ) × (ℝ × ℝ) => (pq.1.1 - pq.2.1) ^ 2 + (pq.1.2 - pq.2.2) ^ 2 = 1)).card := by
  apply Finset.card_nbij' (fun p => (ofE p.1, ofE p.2)) (fun pq => (toE pq.1, toE pq.2))
  · rintro ⟨x, y⟩ h
    simp only [Finset.coe_filter, Finset.mem_offDiag, Set.mem_ofPred_eq] at h
    simp only [Finset.coe_filter, Finset.mem_product, Finset.mem_image, Set.mem_ofPred_eq]
    exact ⟨⟨⟨x, h.1.1, rfl⟩, ⟨y, h.1.2.1, rfl⟩⟩, (dist_one_iff x y).mp h.2⟩
  · rintro ⟨u, v⟩ h
    simp only [Finset.coe_filter, Finset.mem_product, Finset.mem_image, Set.mem_ofPred_eq] at h
    obtain ⟨⟨⟨x, hx, rfl⟩, ⟨y, hy, rfl⟩⟩, hd⟩ := h
    simp only [Finset.coe_filter, Finset.mem_offDiag, Set.mem_ofPred_eq, toE_ofE]
    refine ⟨⟨hx, hy, ?_⟩, (dist_one_iff x y).mpr hd⟩
    rintro rfl
    simp at hd
  · rintro ⟨x, y⟩ _
    simp [toE_ofE]
  · rintro ⟨u, v⟩ _
    simp [ofE_toE]

theorem step : OMA.R_Erdos668_erdos_668_parts_i_R1_H2_R1.H1 := by
  intro hH m
  obtain ⟨N, hN⟩ := hH m
  rw [Filter.eventually_atTop]
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨A, hA, hnoiso⟩ := hN n hn
  have himg : ∀ i, ((A i).image toE).image ofE = A i := by
    intro i
    rw [Finset.image_image]
    have : ofE ∘ toE = id := funext ofE_toE
    rw [this, Finset.image_id]
  refine ⟨fun i => (A i).image toE, fun i => ⟨?_, ?_, ?_⟩, ?_⟩
  · rw [Finset.card_image_of_injective _ toE_injective]
    exact (hA i).1
  · rw [Finset.mem_image]
    exact ⟨(0, 0), (hA i).2.1, toE_zero⟩
  · intro B hB
    rw [count_eq B, count_eq ((A i).image toE), himg i]
    exact (hA i).2.2 (B.image ofE) (by rw [Finset.card_image_of_injective _ ofE_injective]; exact hB)
  · rintro i j hij ⟨F, hF⟩
    apply hnoiso i j hij
    have hmemj : ∀ x, x ∈ ((A j).image toE : Set ℝ²) ↔ x ∈ F '' ((A i).image toE : Set ℝ²) := by
      intro x
      rw [hF]
    refine ⟨fun p => ofE (F (toE p)), ⟨?_, ?_, ?_⟩, ?_⟩
    · intro p hp
      have h1 : F (toE p) ∈ ((A j).image toE : Set ℝ²) := by
        rw [hmemj]
        exact ⟨toE p, by simp only [Finset.coe_image]; exact ⟨p, hp, rfl⟩, rfl⟩
      simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at h1
      obtain ⟨q, hq, hq'⟩ := h1
      show ofE (F (toE p)) ∈ (A j : Set (ℝ × ℝ))
      rw [← hq', ofE_toE]
      exact hq
    · intro p _ q _ h
      exact toE_injective (F.injective (ofE_injective h))
    · intro q hq
      have h1 : toE q ∈ F '' ((A i).image toE : Set ℝ²) := by
        rw [← hmemj]
        simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe]
        exact ⟨q, hq, rfl⟩
      obtain ⟨x, hx, hFx⟩ := h1
      simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hx
      obtain ⟨p, hp, rfl⟩ := hx
      exact ⟨p, hp, by simp only [hFx, ofE_toE]⟩
    · intro p _ q _
      have h1 := dist_sq (F (toE p)) (F (toE q))
      have h2 := dist_sq (toE p) (toE q)
      rw [F.dist_eq, ofE_toE, ofE_toE] at *
      rw [← h1, h2]

end A7E668

theorem OMA.solution : OMA.R_Erdos668_erdos_668_parts_i_R1_H2_R1.H1 := A7E668.step
