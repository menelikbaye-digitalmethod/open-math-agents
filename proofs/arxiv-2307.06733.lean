import OMAStatements.S_arxiv_2307_06733
import Mathlib

open OMA.S_arxiv_2307_06733

theorem OMA.opt_scaled {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (c x : Fin n → ℝ) (hx : x ∈ feasible A b)
    (hmin : ∀ y ∈ feasible A b, dotProduct c x ≤ dotProduct c y) (α : ℝ) (hα : 0 ≤ α) :
    optimalValue A b ((1 + α) • c) = (((1 + α) * dotProduct c x : ℝ) : EReal) := by
  unfold optimalValue
  apply IsLeast.csInf_eq
  constructor
  · exact ⟨x, hx, by simp [smul_dotProduct]⟩
  · rintro _ ⟨y, hy, rfl⟩
    simp only [smul_dotProduct, smul_eq_mul]
    exact EReal.coe_le_coe_iff.mpr (mul_le_mul_of_nonneg_left (hmin y hy) (by linarith))

theorem OMA.worst_eq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (c x : Fin n → ℝ) (hc : ∀ i, 0 ≤ c i) (hx : x ∈ feasible A b)
    (hmin : ∀ y ∈ feasible A b, dotProduct c x ≤ dotProduct c y) (α : ℝ) (hα : 0 ≤ α) :
    worstValue A b c α = (((1 + α) * dotProduct c x : ℝ) : EReal) := by
  unfold worstValue
  apply le_antisymm
  · apply sSup_le
    rintro _ ⟨d, hd, rfl⟩
    have h1 : optimalValue A b d ≤ ((dotProduct d x : ℝ) : EReal) := by
      unfold optimalValue
      exact sInf_le ⟨x, hx, rfl⟩
    refine h1.trans (EReal.coe_le_coe_iff.mpr ?_)
    have : dotProduct d x ≤ dotProduct ((1 + α) • c) x := by
      unfold dotProduct
      apply Finset.sum_le_sum
      intro i _
      apply mul_le_mul_of_nonneg_right _ (hx.2 i)
      simp only [Pi.smul_apply, smul_eq_mul]
      linarith [(hd i).2]
    simpa [smul_dotProduct] using this
  · rw [← OMA.opt_scaled A b c x hx hmin α hα]
    apply le_sSup
    refine ⟨(1 + α) • c, ?_, rfl⟩
    intro i
    simp only [Pi.smul_apply, smul_eq_mul]
    have := mul_nonneg hα (hc i)
    constructor <;> nlinarith

theorem OMA.solution : type_of% @OMA.S_arxiv_2307_06733.main := by
  intro m n A b c x hc hx hmin
  refine ⟨fun α hα => ⟨?_, OMA.worst_eq A b c x hc hx hmin α hα⟩, ?_⟩
  · rw [OMA.worst_eq A b c x hc hx hmin α hα, OMA.opt_scaled A b c x hx hmin α hα]
  · have hd : HasDerivWithinAt (fun α : ℝ => (1 + α) * dotProduct c x) (dotProduct c x)
        (Set.Ici 0) 0 := by
      have := ((hasDerivAt_id (0:ℝ)).const_add 1).mul_const (dotProduct c x)
      simpa using this.hasDerivWithinAt
    apply hd.congr_of_mem _ (Set.mem_Ici.mpr le_rfl)
    intro α hα
    rw [OMA.worst_eq A b c x hc hx hmin α hα, EReal.toReal_coe]
