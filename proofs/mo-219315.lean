import OMAStatements.S_mo_219315

open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_219315.main := by
  intro k n hk hn w hw
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hw0 : w ≠ 0 := by
    rintro rfl
    rw [zero_pow (by omega)] at hw
    exact zero_ne_one hw
  set θ : ℕ → ℝ := fun j => (2 * j + 1) * Real.pi / (2 * k) with hθdef
  have hθ : ∀ j, j < k → 0 < θ j ∧ θ j < Real.pi := by
    intro j hj
    have hjR : (j : ℝ) + 1 ≤ k := by exact_mod_cast hj
    constructor
    · simp only [hθdef]; positivity
    · simp only [hθdef]
      rw [div_lt_iff₀ (by positivity)]
      nlinarith [Real.pi_pos]
  set c : ℕ → ℝ := fun j => Real.cos (θ j) with hcdef
  have hc : ∀ j, j < k → -1 < c j := by
    intro j hj
    have := Real.cos_lt_cos_of_nonneg_of_le_pi (hθ j hj).1.le le_rfl (hθ j hj).2
    rw [Real.cos_pi] at this
    exact this
  set r : ℕ → ℝ := fun j => (1 + c j) ^ ((n : ℝ)⁻¹) with hrdef
  have hrpos : ∀ j, j < k → 0 < r j := fun j hj => by
    simp only [hrdef]
    exact Real.rpow_pos_of_pos (by linarith [hc j hj]) _
  have hrn : ∀ j, j < k → r j ^ n = 1 + c j := fun j hj => by
    simp only [hrdef]
    exact Real.rpow_inv_natCast_pow (by linarith [hc j hj]) (by omega)
  refine ⟨(Finset.range k).image (fun j => ((r j : ℝ) : ℂ) * w), ?_, ?_⟩
  · rw [Finset.card_image_of_injOn, Finset.card_range]
    intro i hi j hj hij
    simp only [Finset.coe_range, Set.mem_Iio] at hi hj
    have h1 : (r i : ℂ) = r j := mul_right_cancel₀ hw0 hij
    have h2 : r i = r j := by exact_mod_cast h1
    have h3 : c i = c j := by
      have : r i ^ n = r j ^ n := by rw [h2]
      rw [hrn i hi, hrn j hj] at this
      linarith
    have h4 : θ i = θ j := Real.injOn_cos ⟨(hθ i hi).1.le, (hθ i hi).2.le⟩
      ⟨(hθ j hj).1.le, (hθ j hj).2.le⟩ h3
    simp only [hθdef] at h4
    have h5 : (2 * (i : ℝ) + 1) = 2 * j + 1 := by
      have hpi := Real.pi_pos
      field_simp at h4
      nlinarith [h4]
    have : (i : ℝ) = j := by linarith
    exact_mod_cast this
  · intro z hz
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hz
    rw [Finset.mem_range] at hj
    refine ⟨?_, r j, hrpos j hj, rfl⟩
    rw [eval_comp]
    simp only [eval_sub, eval_pow, eval_X, eval_one]
    rw [mul_pow, hw, mul_one, ← Complex.ofReal_pow, hrn j hj]
    have : ((1 + c j : ℝ) : ℂ) - 1 = Complex.cos (θ j : ℂ) := by
      rw [← Complex.ofReal_cos]; push_cast; simp [hcdef]
    rw [this, Polynomial.Chebyshev.T_complex_cos]
    have hk0 : ((k : ℤ) : ℂ) * (θ j : ℂ) = ((k * θ j : ℝ) : ℂ) := by push_cast; ring
    rw [hk0, ← Complex.ofReal_cos]
    have : Real.cos (k * θ j) = 0 := by
      rw [Real.cos_eq_zero_iff]
      refine ⟨j, ?_⟩
      simp only [hθdef]
      field_simp
      push_cast
      ring
    rw [this, Complex.ofReal_zero]
