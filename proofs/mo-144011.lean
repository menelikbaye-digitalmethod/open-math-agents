import OMAStatements.S_mo_144011

open Matrix

private lemma ncol {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (hA : A.det = 0) (j) :
    A *ᵥ (A.adjugate · j) = 0 :=
  funext fun i => by change (A * A.adjugate) i j = 0; simp [mul_adjugate, hA]

private lemma cmag {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (hA : A.det = 0)
    {p q} (hpq : A.adjugate p q ≠ 0) {u} (hu : A *ᵥ u = 0) (h1 : ∀ i, |u i| = 1) (i j k) :
    |A.adjugate i j| = |A.adjugate k j| := by
  have hp : u p ≠ 0 := fun h => by simpa [h] using h1 p
  have he : (A.adjugate · j) = (A.adjugate p j / u p) • u :=
    mulVec_injective_of_det_ne_zero (M := A.updateRow q (Pi.single p 1))
      (by rwa [← adjugate_apply]) <| by
      rw [updateRow_mulVec, updateRow_mulVec, mulVec_smul, ncol A hA j, hu, smul_zero]
      simp [div_mul_cancel₀ _ hp]
  rw [congrFun he i, congrFun he k]; simp [abs_mul, h1]

theorem OMA.solution : type_of% @OMA.S_mo_144011.main := by
  intro n A
  have habs (i j) : |A.adjugate i j| = |(A.submatrix j.succAbove i.succAbove).det| := by
    rw [adjugate_fin_succ_eq_det_submatrix, abs_mul, abs_neg_one_pow, one_mul]
  refine ⟨fun h => ?_, fun h i j k l => ?_⟩
  · by_cases hAz : A.adjugate = 0
    · exact Or.inl hAz
    set c := |A.adjugate 0 0|
    have h0 (i j) : |A.adjugate i j| = c := by rw [habs]; dsimp [c]; rw [habs]; exact h j i 0 0
    have hc : c ≠ 0 := fun hz => hAz <| Matrix.ext fun i j => abs_eq_zero.mp ((h0 i j).trans hz)
    have hn (i j) : |c⁻¹ * A.adjugate i j| = 1 := by
      rw [abs_mul, abs_inv, abs_of_nonneg (abs_nonneg _), h0 i j, inv_mul_cancel₀ hc]
    by_cases hd : A.det = 0
    · refine Or.inr (Or.inr ⟨c⁻¹ • (A.adjugate · 0), c⁻¹ • (Aᵀ.adjugate · 0),
        fun i => hn i 0, fun i => ?_, by simp [mulVec_smul, ncol A hd 0],
        by simp [mulVec_smul, ncol Aᵀ (by simpa using hd) 0]⟩)
      change |c⁻¹ * Aᵀ.adjugate i 0| = 1; rw [← adjugate_transpose]; exact hn 0 i
    · refine Or.inr (Or.inl ⟨c⁻¹ • A.adjugate, c⁻¹ * A.det, mul_ne_zero (inv_ne_zero hc) hd,
        hn, by rw [Matrix.mul_smul, mul_adjugate, smul_smul]⟩)
  · rw [← habs j i, ← habs l k]
    rcases h with hz | ⟨S, c, hc, hS, hm⟩ | ⟨u, v, hu, hv, hU, hV⟩
    · simp [hz]
    · have he : c • A.adjugate = A.det • S := by
        calc c • A.adjugate = A.adjugate * (A * S) := by rw [hm, Matrix.mul_smul, mul_one]
          _ = A.det • S := by rw [← Matrix.mul_assoc, adjugate_mul, Matrix.smul_mul, one_mul]
      have ha (a b) : |c| * |A.adjugate a b| = |A.det| := by
        simpa [abs_mul, hS] using congrArg abs (congrFun (congrFun he a) b)
      exact mul_left_cancel₀ (abs_ne_zero.mpr hc) ((ha j i).trans (ha l k).symm)
    · have hd : A.det = 0 := by
        by_contra hn
        simpa [mulVec_injective_of_det_ne_zero hn (hU.trans A.mulVec_zero.symm)] using hu 0
      by_cases hAz : A.adjugate = 0
      · simp [hAz]
      obtain ⟨p, q, hpq⟩ : ∃ p q, A.adjugate p q ≠ 0 := by
        by_contra! hz; exact hAz (Matrix.ext hz)
      have hh := cmag Aᵀ (by simpa using hd) (by rwa [← adjugate_transpose]) hV hv i j k
      exact (show |A.adjugate j i| = |A.adjugate j k| by simpa [← adjugate_transpose] using hh).trans
        (cmag A hd hpq hU hu j k l)
