import OMAReductions.R_Erdos101_erdos_101_R9_H2_R4

open Finset
open scoped Classical

private lemma unique_plane {u v w1 w2 : Fin 3 → ℝ} (hv0 : v ≠ 0) (huv : ∀ t : ℝ, u ≠ t • v)
    (hw2 : w2 ≠ 0) (h1u : w1 0 * u 0 + w1 1 * u 1 + w1 2 * u 2 = 0)
    (h1v : w1 0 * v 0 + w1 1 * v 1 + w1 2 * v 2 = 0)
    (h2u : w2 0 * u 0 + w2 1 * u 1 + w2 2 * u 2 = 0)
    (h2v : w2 0 * v 0 + w2 1 * v 1 + w2 2 * v 2 = 0) : ∃ t : ℝ, w1 = t • w2 := by
  let c : Fin 3 → ℝ := ![u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0]
  have hc : ∃ k, c k ≠ 0 := by
    by_contra! h
    have e0 : u 1 * v 2 = u 2 * v 1 := sub_eq_zero.1 (h 0)
    have e1 : u 2 * v 0 = u 0 * v 2 := sub_eq_zero.1 (h 1)
    have e2 : u 0 * v 1 = u 1 * v 0 := sub_eq_zero.1 (h 2)
    obtain ⟨k, hk⟩ := Function.ne_iff.1 hv0
    refine huv (u k / v k) (funext fun i => ?_)
    rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hk]
    fin_cases i <;> fin_cases k <;> first | rfl | exact e0 | exact e0.symm | exact e1 | exact e1.symm | exact e2 | exact e2.symm
  obtain ⟨k, hk⟩ := hc
  have hcol (w : Fin 3 → ℝ) (hu : w 0 * u 0 + w 1 * u 1 + w 2 * u 2 = 0)
      (hv : w 0 * v 0 + w 1 * v 1 + w 2 * v 2 = 0) : ∃ t : ℝ, w = t • c := by
    have m01 : w 0 * c 1 = w 1 * c 0 := by dsimp [c]; linear_combination u 2 * hv - v 2 * hu
    have m02 : w 0 * c 2 = w 2 * c 0 := by dsimp [c]; linear_combination v 1 * hu - u 1 * hv
    have m12 : w 1 * c 2 = w 2 * c 1 := by dsimp [c]; linear_combination u 0 * hv - v 0 * hu
    refine ⟨w k / c k, funext fun i => ?_⟩
    rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hk]
    fin_cases i <;> fin_cases k <;> first | rfl | exact m01 | exact m01.symm | exact m02 | exact m02.symm | exact m12 | exact m12.symm
  obtain ⟨t1, e1⟩ := hcol w1 h1u h1v
  obtain ⟨t2, e2⟩ := hcol w2 h2u h2v
  have ht2 : t2 ≠ 0 := fun h0 => hw2 (by simp [e2, h0])
  exact ⟨t1 / t2, by rw [e1, e2, smul_smul, div_mul_cancel₀ _ ht2]⟩

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R9_H2_R4.H1 := fun V W hV0 hVind hW hWind => by
  let I (w v : Fin 3 → ℝ) := w 0 * v 0 + w 1 * v 1 + w 2 * v 2 = 0
  have hdeg : ∀ v ∈ V, 3 * (W.filter (I · v)).card ≤ V.card - 1 := fun v hv => by
    let Wv := W.filter (I · v)
    let S (w : Fin 3 → ℝ) := (V.filter (I w)).erase v
    have hdisj : (Wv : Set (Fin 3 → ℝ)).PairwiseDisjoint S := fun w1 hw1 w2 hw2 hne =>
      disjoint_left.2 fun u hu1 hu2 => by
        obtain ⟨t, ht⟩ := unique_plane (hV0 v hv)
          (hVind u (mem_filter.1 (mem_of_mem_erase hu1)).1 v hv (ne_of_mem_erase hu1))
          (hW w2 (mem_filter.1 hw2).1).1
          (mem_filter.1 (mem_of_mem_erase hu1)).2 (mem_filter.1 hw1).2
          (mem_filter.1 (mem_of_mem_erase hu2)).2 (mem_filter.1 hw2).2
        exact hWind w1 (mem_filter.1 hw1).1 w2 (mem_filter.1 hw2).1 hne t ht
    have hsub : Wv.biUnion S ⊆ V.erase v := fun u hu => by
      obtain ⟨w, -, huw⟩ := mem_biUnion.1 hu
      exact mem_erase.2 ⟨ne_of_mem_erase huw, (mem_filter.1 (mem_of_mem_erase huw)).1⟩
    have hle := card_le_card hsub
    rw [card_biUnion hdisj, card_erase_of_mem hv,
      sum_congr rfl (g := fun _ => 3) fun w hw => by
        rw [card_erase_of_mem (mem_filter.2 ⟨hv, (mem_filter.1 hw).2⟩), (hW w (mem_filter.1 hw).1).2]] at hle
    simpa [mul_comm] using hle
  refine ⟨?_, hdeg⟩
  have h4W : 4 * W.card = ∑ v ∈ V, (W.filter (I · v)).card := calc
    4 * W.card = ∑ w ∈ W, (V.filter (I w)).card := by
      rw [sum_congr rfl fun w hw => (hW w hw).2]; simp [mul_comm]
    _ = _ := by simp only [card_filter]; exact sum_comm
  calc 12 * W.card = ∑ v ∈ V, 3 * (W.filter (I · v)).card := by rw [← mul_sum, ← h4W]; ring
    _ ≤ ∑ _ ∈ V, (V.card - 1) := sum_le_sum hdeg
    _ = V.card * (V.card - 1) := by simp
