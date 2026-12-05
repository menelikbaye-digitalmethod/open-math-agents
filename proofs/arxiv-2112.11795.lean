import OMAStatements.S_arxiv_2112_11795
import Mathlib

namespace OMA.S_arxiv_2112_11795.Proof

open OMA.S_arxiv_2112_11795

/-- In a strictly convex space, if a convex combination of vectors of norm at most `‖y‖`
equals `y`, then every vector with positive weight equals `y`. -/
lemma strict_aux {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [StrictConvexSpace ℝ X]
    {ι : Type*} (t : Finset ι) (w : ι → ℝ) (v : ι → X) (y : X)
    (hw : ∀ i ∈ t, 0 ≤ w i) (hsum : ∑ i ∈ t, w i = 1) (hv : ∀ i ∈ t, ‖v i‖ ≤ ‖y‖)
    (hy : ∑ i ∈ t, w i • v i = y) : ∀ i ∈ t, 0 < w i → v i = y := by
  classical
  intro i hi hwi
  set r := ∑ j ∈ t.erase i, w j • v j with hr
  have hsplit : w i • v i + r = y := by
    rw [← hy, hr, Finset.add_sum_erase t (fun j => w j • v j) hi]
  have hsumw : w i + ∑ j ∈ t.erase i, w j = 1 := by
    rw [← hsum, Finset.add_sum_erase t w hi]
  have hrn : ‖r‖ ≤ (1 - w i) * ‖y‖ := by
    calc ‖r‖ ≤ ∑ j ∈ t.erase i, ‖w j • v j‖ := norm_sum_le _ _
      _ ≤ ∑ j ∈ t.erase i, w j * ‖y‖ := Finset.sum_le_sum (fun j hj => by
          rw [norm_smul, Real.norm_of_nonneg (hw j (Finset.mem_of_mem_erase hj))]
          exact mul_le_mul_of_nonneg_left (hv j (Finset.mem_of_mem_erase hj))
            (hw j (Finset.mem_of_mem_erase hj)))
      _ = (1 - w i) * ‖y‖ := by
          rw [← Finset.sum_mul]; congr 1; linarith
  have hle1 : w i ≤ 1 := by
    have : 0 ≤ ∑ j ∈ t.erase i, w j :=
      Finset.sum_nonneg (fun j hj => hw j (Finset.mem_of_mem_erase hj))
    linarith
  rcases eq_or_lt_of_le hle1 with h1 | h1
  · have hr0 : r = 0 := by
      have : ‖r‖ ≤ 0 := by rw [h1] at hrn; simpa using hrn
      exact norm_le_zero_iff.1 this
    rw [hr0, h1, one_smul, add_zero] at hsplit
    exact hsplit
  · have hpos : 0 < 1 - w i := by linarith
    have hun : ‖(1 - w i)⁻¹ • r‖ ≤ ‖y‖ := by
      rw [norm_smul, norm_inv, Real.norm_of_nonneg hpos.le]
      calc (1 - w i)⁻¹ * ‖r‖ ≤ (1 - w i)⁻¹ * ((1 - w i) * ‖y‖) :=
            mul_le_mul_of_nonneg_left hrn (inv_nonneg.2 hpos.le)
        _ = ‖y‖ := by field_simp
    have hy2 : w i • v i + (1 - w i) • ((1 - w i)⁻¹ • r) = y := by
      rw [smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]; exact hsplit
    by_contra hne
    have hvu : v i ≠ (1 - w i)⁻¹ • r := by
      intro h
      apply hne
      rw [← hy2, ← h, ← add_smul]
      simp
    have := norm_combo_lt_of_ne (hv i hi) hun hvu hwi hpos (by ring)
    rw [hy2] at this
    exact lt_irrefl _ this

lemma convex_fix {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (x : X) :
    Convex ℝ {T : X →L[ℝ] X | T x = x} := by
  intro T₁ h₁ T₂ h₂ a b _ _ hab
  have h₁' : T₁ x = x := h₁
  have h₂' : T₂ x = x := h₂
  show (a • T₁ + b • T₂) x = x
  calc (a • T₁ + b • T₂) x = a • T₁ x + b • T₂ x := rfl
    _ = x := by rw [h₁', h₂', ← add_smul, hab, one_smul]

end OMA.S_arxiv_2112_11795.Proof

open OMA.S_arxiv_2112_11795 OMA.S_arxiv_2112_11795.Proof in
theorem OMA.solution : type_of% @OMA.S_arxiv_2112_11795.main := by
  intro X _ _ _ S Y hS
  have key : stabilizer (convexHull ℝ S) Y = convexHull ℝ (stabilizer S Y) := by
    apply Set.Subset.antisymm
    · rintro T ⟨hT, hfix⟩
      rw [convexHull_eq] at hT
      obtain ⟨ι, t, w, z, hw, hsum, hz, rfl⟩ := hT
      classical
      rw [← Finset.centerMass_filter_ne_zero]
      have hsum' : ∑ i ∈ t.filter (fun i => w i ≠ 0), w i = 1 := by
        rw [Finset.sum_filter_ne_zero]; exact hsum
      apply Finset.centerMass_mem_convexHull
      · intro i hi; exact hw i (Finset.mem_filter.1 hi).1
      · rw [hsum']; exact one_pos
      · intro i hi
        obtain ⟨hit, hne⟩ := Finset.mem_filter.1 hi
        refine ⟨hz i hit, fun y hy => ?_⟩
        have hpos : 0 < w i := lt_of_le_of_ne (hw i hit) (Ne.symm hne)
        refine strict_aux t w (fun j => z j y) y hw hsum (fun j hj => hS _ (hz j hj) y) ?_ i hit hpos
        have := hfix y hy
        rw [Finset.centerMass_eq_of_sum_1 _ _ hsum] at this
        have e : (∑ i ∈ t, w i • z i) y = ∑ i ∈ t, w i • z i y := by simp
        rw [← e]; exact this
    · have h1 : convexHull ℝ (stabilizer S Y) ⊆ convexHull ℝ S :=
        convexHull_mono (fun T hT => hT.1)
      intro T hT
      refine ⟨h1 hT, fun y hy => ?_⟩
      have : convexHull ℝ (stabilizer S Y) ⊆ {T : X →L[ℝ] X | T y = y} :=
        convexHull_min (fun T hT => hT.2 y hy) (convex_fix y)
      exact this hT
  refine ⟨key, ?_⟩
  ext x
  show (∀ T ∈ stabilizer S Y, T x = x) ↔ (∀ T ∈ stabilizer (convexHull ℝ S) Y, T x = x)
  rw [key]
  constructor
  · intro h T hT
    have : convexHull ℝ (stabilizer S Y) ⊆ {T : X →L[ℝ] X | T x = x} :=
      convexHull_min (fun T hT => h T hT) (convex_fix x)
    exact this hT
  · intro h T hT
    exact h T (subset_convexHull ℝ _ hT)
