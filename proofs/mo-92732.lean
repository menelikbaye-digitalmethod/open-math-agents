import OMAStatements.S_mo_92732

open Finset Matrix OMA.S_mo_92732

theorem OMA.solution : type_of% @OMA.S_mo_92732.main := by
  classical
  intro n a b c A α M β r hab hca hcb _ hα hβ hr hsmall hneg hpos hrow
  have hcL (i : Fin n) : ¬ exceptional a b i c := by
    simp [exceptional, hca, hcb]
  have hcR (j : Fin n) : ¬ exceptional a b c j := by
    simp [exceptional, hca, hcb]
  have hM : 0 ≤ M := hα.le.trans ((hpos c c (hcL c)).1.trans (hpos c c (hcL c)).2)
  have hprod (i j k : Fin n) : -β * M ≤ A i k * A k j := by
    by_cases h₁ : exceptional a b i k <;> by_cases h₂ : exceptional a b k j
    · rw [hneg _ _ h₁, hneg _ _ h₂]
      nlinarith [mul_nonneg hβ.le hM, sq_nonneg β]
    · rw [hneg _ _ h₁]
      exact mul_le_mul_of_nonpos_left (hpos _ _ h₂).2 (by linarith)
    · rw [hneg _ _ h₂]
      rw [mul_comm (A i k)]
      exact mul_le_mul_of_nonpos_left (hpos _ _ h₁).2 (by linarith)
    · exact (mul_nonpos_of_nonpos_of_nonneg (by linarith) hM).trans
        (mul_nonneg (hα.le.trans (hpos _ _ h₁).1) (hα.le.trans (hpos _ _ h₂).1))
  let B := A * A
  have hB (i j : Fin n) : 0 ≤ B i j := by
    let f : Fin n → ℝ := fun k =>
      (if k = c then α ^ 2 else 0) - (if k = a then β * M else 0) - (if k = b then β * M else 0)
    have hterm (k : Fin n) : f k ≤ A i k * A k j := by
      by_cases hkc : k = c
      · subst k
        simpa [f, hca, hcb, pow_two] using
          mul_le_mul (hpos i c (hcL i)).1 (hpos c j (hcR j)).1 hα.le
            (hα.le.trans (hpos i c (hcL i)).1)
      by_cases hka : k = a
      · subst k
        simpa [f, hca, hca.symm, hab, neg_mul] using hprod i j a
      by_cases hkb : k = b
      · subst k
        simpa [f, hcb, hcb.symm, hab, hab.symm, neg_mul] using hprod i j b
      have hleft : ¬ exceptional a b i k := by simp [exceptional, hka, hkb]
      have hright : ¬ exceptional a b k j := by simp [exceptional, hka, hkb]
      simpa [f, hkc, hka, hkb] using
        mul_nonneg (hα.le.trans (hpos _ _ hleft).1) (hα.le.trans (hpos _ _ hright).1)
    have hs : ∑ k, f k = α ^ 2 - β * M - β * M := by
      simp [f, sum_sub_distrib]
    change 0 ≤ (A * A) i j
    rw [Matrix.mul_apply]
    have hh : ∑ k, f k ≤ ∑ k, A i k * A k j := sum_le_sum fun k _ => hterm k
    rw [hs] at hh
    linarith
  refine ⟨fun _ => 1, fun _ => one_pos, ?_, ?_⟩
  · funext i
    simpa [Matrix.mulVec, dotProduct] using hrow i
  intro μ hμ
  rw [← Matrix.spectrum_toLin', ← Module.End.hasEigenvalue_iff_mem_spectrum] at hμ
  obtain ⟨v, hv⟩ := Module.End.HasEigenvalue.exists_hasEigenvector hμ
  have hvA : A *ᵥ v = μ • v := Module.End.mem_eigenspace_iff.mp hv.1
  have hvB : B *ᵥ v = (μ * μ) • v := by
    rw [show B = A * A by rfl, ← Matrix.mulVec_mulVec, hvA, Matrix.mulVec_smul, hvA, smul_smul]
  have hBr (i : Fin n) : ∑ j, B i j = r * r := by
    simp only [B, Matrix.mul_apply]
    rw [sum_comm]
    simp_rw [← mul_sum, hrow, ← sum_mul]
    rw [hrow]
  obtain ⟨i, _, hi⟩ := univ.exists_max_image (fun k => |v k|) ⟨a, mem_univ a⟩
  have hi' : ∀ k, |v k| ≤ |v i| := fun k => hi k (mem_univ k)
  have hinz : 0 < |v i| := by
    by_contra h
    apply hv.2
    funext k
    exact abs_eq_zero.mp (le_antisymm ((hi' k).trans (le_of_not_gt h)) (abs_nonneg _))
  have he := congrFun hvB i
  change ∑ j, B i j * v j = (μ * μ) * v i at he
  have hbound : (μ * μ) * |v i| ≤ (r * r) * |v i| := calc
    _ = |∑ j, B i j * v j| := by rw [he, abs_mul, abs_of_nonneg (mul_self_nonneg μ)]
    _ ≤ ∑ j, |B i j * v j| := abs_sum_le_sum_abs _ _
    _ = ∑ j, B i j * |v j| := by simp_rw [abs_mul, abs_of_nonneg (hB i _)]
    _ ≤ ∑ j, B i j * |v i| := sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hi' j) (hB i j)
    _ = _ := by rw [← sum_mul, hBr]
  have hsq := (mul_le_mul_iff_of_pos_right hinz).mp hbound
  rw [← sq, ← sq, ← sq_abs μ] at hsq
  exact (sq_le_sq₀ (abs_nonneg _) hr.le).mp hsq
