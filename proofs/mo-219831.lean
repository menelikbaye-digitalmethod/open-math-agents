import OMAStatements.S_mo_219831
import Mathlib
private theorem gap {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Nontrivial A] (a b : A) (ha : 0 ≤ a) (hb : 0 ≤ b) (hn : ‖a‖ = ‖b‖) (c : ℝ) (hc : 0 < c) (h : algebraMap ℝ A c ≤ a-b) : False := by
 have hu := (CStarAlgebra.norm_le_iff_le_algebraMap a (norm_nonneg a) ha).mp le_rfl
 have hh : b ≤ algebraMap ℝ A (‖a‖ - c) := by
  rw [map_sub]
  exact (le_sub_comm.mp h).trans (sub_le_sub_right hu _)
 have hz : 0 ≤ ‖a‖ - c := by
  by_contra hn'
  have hr : ‖a‖ - c < 0 := lt_of_not_ge hn'
  have hx := algebraMap_nonneg A (neg_nonneg.mpr hr.le)
  rw [map_neg, neg_nonneg] at hx
  have heq := le_antisymm hx (hb.trans hh)
  have hz := (FaithfulSMul.algebraMap_injective ℝ A) (heq.trans (map_zero _).symm)
  linarith
 have := (CStarAlgebra.norm_le_iff_le_algebraMap b hz hb).mpr hh
 linarith

theorem OMA.solution : type_of% @OMA.S_mo_219831.main := by
 intro q hq h1 H _ _ _ _ hex
 obtain ⟨E,K,L,hK,hL,hKL,hLK,he⟩ := hex
 have hs := (hK.sub hL).sq_nonneg
 have hid : (K-L)^2 = K^2+L^2-(1+1) := by noncomm_ring [hKL,hLK]
 rw [hid] at hs
 have hh := le_of_sub_nonneg hs
 have hn : ‖E * star E‖ = ‖star E * E‖ := by rw [CStarRing.norm_self_mul_star, CStarRing.norm_star_mul_self]
 let d := (q-q⁻¹)⁻¹
 have hd : d ≠ 0 := by
  dsimp [d]; apply inv_ne_zero; intro heq
  have h := sub_eq_zero.mp heq
  field_simp at h
  rw [pow_two] at h
  rcases mul_self_eq_one_iff.mp h with h|h
  · exact h1 h
  · linarith
 change E * star E - star E * E = d • _ at he
 rcases lt_or_gt_of_ne hd with hd|hd
 · apply gap (star E * E) (E * star E) (star_mul_self_nonneg _) (mul_star_self_nonneg _) hn.symm ((-d)*2) (mul_pos (neg_pos.mpr hd) (by norm_num))
   rw [← neg_sub, he, ← neg_smul, Algebra.algebraMap_eq_smul_one, mul_smul]
   simpa [two_smul] using smul_le_smul_of_nonneg_left hh (neg_nonneg.mpr hd.le)
 · apply gap (E * star E) (star E * E) (mul_star_self_nonneg _) (star_mul_self_nonneg _) hn (d*2) (mul_pos hd (by norm_num))
   rw [he, Algebra.algebraMap_eq_smul_one, mul_smul]
   simpa [two_smul] using smul_le_smul_of_nonneg_left hh hd.le
