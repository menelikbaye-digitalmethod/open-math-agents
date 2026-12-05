import OMAStatements.S_mo_389328
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

open scoped Matrix.Norms.Operator
open OMA.S_mo_389328

theorem OMA.solution : type_of% @OMA.S_mo_389328.main := by
  intro n m B A C hB hdom
  rw [isUnit_iff_ne_zero]
  intro hdet
  obtain ⟨x, hx_ne, hMx⟩ := (Matrix.exists_mulVec_eq_zero_iff).2 hdet
  let xb : ∀ i : Fin n, Fin (m i) → ℝ := fun i r => x ⟨i, r⟩
  have hne : ∃ i : Fin n, xb i ≠ 0 := by
    by_contra h
    push Not at h
    apply hx_ne
    ext ⟨i, r⟩
    exact congrFun (h i) r
  obtain ⟨i₀, hi₀⟩ := hne
  have hnonempty : (Finset.univ : Finset (Fin n)).Nonempty := ⟨i₀, Finset.mem_univ _⟩
  obtain ⟨i, -, himax⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin n))
    (fun j => ‖xb j‖) hnonempty
  have hi_pos : 0 < ‖xb i‖ := lt_of_lt_of_le (norm_pos_iff.mpr hi₀) (himax i₀ (Finset.mem_univ _))
  have hrow : (B i).mulVec (xb i) =
      -(∑ j : Fin n, if i.val = j.val + 1 then (A i j).mulVec (xb j) else 0) -
        (∑ k : Fin n, if k.val = i.val + 1 then (C i k).mulVec (xb k) else 0) := by
    ext r
    have hr : (blockTridiag m B A C).mulVec x ⟨i, r⟩ = 0 := congrFun hMx ⟨i, r⟩
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_sigma] at hr
    have hterm : ∀ j : Fin n,
        (∑ c : Fin (m j), blockTridiag m B A C ⟨i, r⟩ ⟨j, c⟩ * x ⟨j, c⟩) =
          (if i = j then (B i).mulVec (xb i) r else 0) +
          (if i.val = j.val + 1 then (A i j).mulVec (xb j) r else 0) +
          (if j.val = i.val + 1 then (C i j).mulVec (xb j) r else 0) := by
      intro j
      by_cases h1 : i = j
      · subst h1
        simp [blockTridiag, Matrix.mulVec, dotProduct, xb]
      · by_cases h2 : i.val = j.val + 1
        · have h3 : ¬ j.val = i.val + 1 := by omega
          simp only [blockTridiag, dif_neg h1, if_pos h2, if_neg h3, if_neg h1,
            zero_add, add_zero, Matrix.mulVec, dotProduct, xb]
        · by_cases h3 : j.val = i.val + 1
          · simp only [blockTridiag, dif_neg h1, if_neg h2, if_pos h3, if_neg h1,
              zero_add, add_zero, Matrix.mulVec, dotProduct, xb]
          · simp [blockTridiag, h1, h2, h3]
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true] at hr
    simp only [Pi.sub_apply, Pi.neg_apply, Finset.sum_apply,
      apply_ite (fun v : Fin (m i) → ℝ => v r), Pi.zero_apply]
    linarith
  have hx_eq : xb i =
      -(∑ j : Fin n, if i.val = j.val + 1 then ((B i)⁻¹ * A i j).mulVec (xb j) else 0) -
        (∑ k : Fin n, if k.val = i.val + 1 then ((B i)⁻¹ * C i k).mulVec (xb k) else 0) := by
    calc xb i = (1 : Matrix (Fin (m i)) (Fin (m i)) ℝ).mulVec (xb i) := (Matrix.one_mulVec _).symm
      _ = ((B i)⁻¹ * B i).mulVec (xb i) := by rw [Matrix.nonsing_inv_mul _ (hB i)]
      _ = (B i)⁻¹.mulVec ((B i).mulVec (xb i)) := by rw [Matrix.mulVec_mulVec]
      _ = (Matrix.mulVecLin (B i)⁻¹) ((B i).mulVec (xb i)) := rfl
      _ = _ := by
          rw [hrow, map_sub, map_neg, map_sum, map_sum]
          congr 1
          · congr 1
            exact Finset.sum_congr rfl fun j _ => by
              split_ifs <;> simp [Matrix.mulVec_mulVec]
          · exact Finset.sum_congr rfl fun k _ => by
              split_ifs <;> simp [Matrix.mulVec_mulVec]
  have hnorm : ‖xb i‖ ≤
      (∑ j : Fin n, if i.val = j.val + 1 then ‖(B i)⁻¹ * A i j‖ else 0) * ‖xb i‖ +
      (∑ k : Fin n, if k.val = i.val + 1 then ‖(B i)⁻¹ * C i k‖ else 0) * ‖xb i‖ := by
    calc ‖xb i‖
        = ‖-(∑ j : Fin n, if i.val = j.val + 1 then ((B i)⁻¹ * A i j).mulVec (xb j) else 0) -
            (∑ k : Fin n, if k.val = i.val + 1 then ((B i)⁻¹ * C i k).mulVec (xb k) else 0)‖ := by
          rw [hx_eq]
      _ ≤ ‖-(∑ j : Fin n, if i.val = j.val + 1 then ((B i)⁻¹ * A i j).mulVec (xb j) else 0)‖ +
          ‖∑ k : Fin n, if k.val = i.val + 1 then ((B i)⁻¹ * C i k).mulVec (xb k) else 0‖ :=
          norm_sub_le _ _
      _ ≤ (∑ j : Fin n, ‖if i.val = j.val + 1 then ((B i)⁻¹ * A i j).mulVec (xb j) else 0‖) +
          (∑ k : Fin n, ‖if k.val = i.val + 1 then ((B i)⁻¹ * C i k).mulVec (xb k) else 0‖) := by
          rw [norm_neg]
          exact add_le_add (norm_sum_le _ _) (norm_sum_le _ _)
      _ ≤ (∑ j : Fin n, (if i.val = j.val + 1 then ‖(B i)⁻¹ * A i j‖ else 0) * ‖xb i‖) +
          (∑ k : Fin n, (if k.val = i.val + 1 then ‖(B i)⁻¹ * C i k‖ else 0) * ‖xb i‖) := by
          refine add_le_add (Finset.sum_le_sum fun j _ => ?_) (Finset.sum_le_sum fun k _ => ?_)
          · split_ifs
            · exact (Matrix.linfty_opNorm_mulVec _ _).trans
                (mul_le_mul_of_nonneg_left (himax _ (Finset.mem_univ _)) (norm_nonneg _))
            · simp
          · split_ifs
            · exact (Matrix.linfty_opNorm_mulVec _ _).trans
                (mul_le_mul_of_nonneg_left (himax _ (Finset.mem_univ _)) (norm_nonneg _))
            · simp
      _ = _ := by simp only [Finset.sum_mul]
  nlinarith [hdom i]
