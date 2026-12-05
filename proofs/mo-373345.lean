import OMAStatements.S_mo_373345

-- Counterexample with n = 2, d = 1: S = diag(1_A, -1_B) with A = [0,1], B = [2,3].
-- Every S x has the eigenvalues S 0 0 x ≥ 0 and S 1 1 x ≤ 0, but u = 1_A - 1_B gives
-- the identity matrix as the matrix of integrals.

namespace OMA.P_mo_373345

open MeasureTheory OMA.S_mo_373345

def A : Set (Fin 1 → ℝ) := Set.Icc 0 1

def B : Set (Fin 1 → ℝ) := Set.Icc 2 3

noncomputable def f : (Fin 1 → ℝ) → ℝ := A.indicator 1

noncomputable def g : (Fin 1 → ℝ) → ℝ := -(B.indicator 1)

noncomputable def S : Fin 2 → Fin 2 → (Fin 1 → ℝ) → ℝ := fun i j =>
  if i = j then (if i = 0 then f else g) else 0

noncomputable def u : (Fin 1 → ℝ) → ℝ := A.indicator 1 - B.indicator 1

lemma mA : MeasurableSet A := measurableSet_Icc

lemma mB : MeasurableSet B := measurableSet_Icc

lemma volA : volume.real A = 1 := by
  simp [A, measureReal_def, Real.volume_Icc_pi]

lemma volB : volume.real B = 1 := by
  simp only [B, measureReal_def, Real.volume_Icc_pi]
  norm_num

lemma notB_of_A {x : Fin 1 → ℝ} (h : x ∈ A) : x ∉ B := by
  intro hb
  have h1 := h.2 0
  have h2 := hb.1 0
  simp at h1 h2
  linarith

lemma intA : Integrable (A.indicator (1 : (Fin 1 → ℝ) → ℝ)) := by
  refine (integrableOn_const ?_).integrable_indicator mA
  simp [A, Real.volume_Icc_pi]

lemma intB : Integrable (B.indicator (1 : (Fin 1 → ℝ) → ℝ)) := by
  refine (integrableOn_const ?_).integrable_indicator mB
  simp [B, Real.volume_Icc_pi]

lemma uf : (fun x => u x * f x) = A.indicator 1 := by
  funext x
  by_cases h : x ∈ A
  · simp [u, f, h, notB_of_A h]
  · simp [u, f, h]

lemma ug : (fun x => u x * g x) = B.indicator 1 := by
  funext x
  by_cases h : x ∈ B
  · have : x ∉ A := fun ha => notB_of_A ha h
    simp [u, g, h, this]
  · simp [u, g, h]

lemma If : ∫ x, u x * f x = 1 := by
  rw [uf, integral_indicator_one mA, volA]

lemma Ig : ∫ x, u x * g x = 1 := by
  rw [ug, integral_indicator_one mB, volB]

lemma S00 : S 0 0 = f := by simp [S]

lemma S11 : S 1 1 = g := by simp [S]

lemma S01 : S 0 1 = 0 := by simp [S]

lemma S10 : S 1 0 = 0 := by simp [S]

lemma intMat_eq : intMat u S = 1 := by
  ext i j
  fin_cases i <;> fin_cases j
  · simp [intMat, S00, If]
  · simp [intMat, S01]
  · simp [intMat, S10]
  · simp [intMat, S11, Ig]

end OMA.P_mo_373345

open OMA.P_mo_373345 MeasureTheory in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_373345.main) := by
  intro H
  have hsym : ∀ i j, S i j = S j i := by
    intro i j
    by_cases h : i = j
    · subst h; rfl
    · simp [S, h, Ne.symm h]
  have hint : ∀ i j, Integrable (S i j) := by
    intro i j
    fin_cases i <;> fin_cases j
    · simpa [S, f] using intA
    · simp [S]
    · simp [S]
    · simpa [S, g] using intB.neg
  have hae : ∀ᵐ x, (∃ v : Fin 2 → ℝ, v ≠ 0 ∧
          dotProduct v (Matrix.mulVec (Matrix.of fun i j => S i j x) v) ≤ 0) ∧
        (∃ w : Fin 2 → ℝ, w ≠ 0 ∧
          0 ≤ dotProduct w (Matrix.mulVec (Matrix.of fun i j => S i j x) w)) := by
    refine Filter.Eventually.of_forall fun x => ⟨⟨Pi.single 1 1, ?_, ?_⟩, ⟨Pi.single 0 1, ?_, ?_⟩⟩
    · intro h; simpa using congrFun h 1
    · rw [Matrix.mulVec_single_one, single_one_dotProduct]
      change -(B.indicator 1 x) ≤ (0 : ℝ); rw [neg_nonpos]
      exact Set.indicator_nonneg (fun _ _ => zero_le_one) x
    · intro h; simpa using congrFun h 0
    · rw [Matrix.mulVec_single_one, single_one_dotProduct]
      change (0 : ℝ) ≤ A.indicator 1 x
      exact Set.indicator_nonneg (fun _ _ => zero_le_one) x
  have hu : MemLp u ⊤ := by
    have hm : Measurable u :=
      (measurable_const.indicator mA).sub (measurable_const.indicator mB)
    refine memLp_top_of_bound hm.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun x => ?_)
    by_cases ha : x ∈ A
    · simp [u, ha, notB_of_A ha]
    · by_cases hb : x ∈ B
      · simp [u, ha, hb]
      · simp [u, ha, hb]
  obtain ⟨v, hv, hle⟩ := H 2 1 S hsym hint hae u hu
  rw [intMat_eq, Matrix.one_mulVec] at hle
  have h0 : dotProduct v v = 0 := le_antisymm hle (Finset.sum_nonneg fun i _ => mul_self_nonneg _)
  exact hv (dotProduct_self_eq_zero.mp h0)
