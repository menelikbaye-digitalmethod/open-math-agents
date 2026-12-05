import OMAStatements.S_mo_220348

open scoped BigOperators
open OMA.S_mo_220348
def axis (i : Fin 2) : Plane := PiLp.single 2 i 1

def locations : Fin 6 → Plane :=
  ![0, axis 0, -(axis 0), axis 1, -(axis 1), axis 0 + axis 1]

theorem two_norm_le (p a : Plane) : 2 * ‖p‖ ≤ ‖p - a‖ + ‖p + a‖ := by
  have h := norm_add_le (p - a) (p + a)
  have h₂ : p - a + (p + a) = (2 : ℝ) • p := by
    rw [two_smul]
    abel
  calc
    2 * ‖p‖ = ‖(2 : ℝ) • p‖ := by norm_num [norm_smul]
    _ ≤ _ := h₂ ▸ h

theorem zero_coordinate_of_axis_equality (p : Plane) (i j : Fin 2) (hij : j ≠ i)
    (h : 2 * ‖p‖ = ‖p - axis i‖ + ‖p + axis i‖) : p j = 0 := by
  have h₂ : p - axis i + (p + axis i) = (2 : ℝ) • p := by
    rw [two_smul]
    abel
  have heq : ‖p - axis i + (p + axis i)‖ = ‖p - axis i‖ + ‖p + axis i‖ := by
    rw [h₂, norm_smul, show ‖(2 : ℝ)‖ = 2 by norm_num]
    exact h
  have hc := congrArg (fun v : Plane => v j) ((norm_add_eq_iff_real).mp heq)
  simp [axis, hij] at hc
  by_contra hn
  have hnorm : ‖p + axis i‖ = ‖p - axis i‖ := hc.resolve_right hn
  have hvec := eq_of_norm_eq_of_norm_add_eq hnorm.symm heq
  have hv := congrArg (fun v : Plane => v i) hvec
  simp [axis] at hv
  linarith

theorem four_norm_lt (p : Plane) :
    4 * ‖p‖ < (‖p - axis 0‖ + ‖p + axis 0‖) + (‖p - axis 1‖ + ‖p + axis 1‖) := by
  have h₀ := two_norm_le p (axis 0)
  have h₁ := two_norm_le p (axis 1)
  by_contra! h
  have e₀ : 2 * ‖p‖ = ‖p - axis 0‖ + ‖p + axis 0‖ := by linarith
  have e₁ : 2 * ‖p‖ = ‖p - axis 1‖ + ‖p + axis 1‖ := by linarith
  have hy := zero_coordinate_of_axis_equality p 0 1 (by decide) e₀
  have hx := zero_coordinate_of_axis_equality p 1 0 (by decide) e₁
  have hp : p = 0 := by
    ext i
    fin_cases i
    · simpa using hx
    · simpa using hy
  subst p
  have he : axis 0 ≠ 0 := by
    intro hzero
    have hv := congrArg (fun v : Plane => v 0) hzero
    simp [axis] at hv
  have hpos := norm_pos_iff.mpr he
  simp at e₀
  linarith

theorem OMA.solution : type_of% @OMA.S_mo_220348.main := by
  refine ⟨locations, ?_, ?_⟩
  · intro i j hij
    have h₀ := congrArg (fun v : Plane => v 0) hij
    have h₁ := congrArg (fun v : Plane => v 1) hij
    fin_cases i <;> fin_cases j <;>
      first | rfl | (norm_num [locations, axis] at h₀; done) | norm_num [locations, axis] at h₁
  · intro n hn p h
    have h₁ : (∑ k, ‖p k - axis 0‖) = ∑ k, ‖p k‖ := by
      simpa [locations, dist_eq_norm] using h 1 0
    have h₂ : (∑ k, ‖p k + axis 0‖) = ∑ k, ‖p k‖ := by
      simpa [locations, dist_eq_norm, sub_neg_eq_add] using h 2 0
    have h₃ : (∑ k, ‖p k - axis 1‖) = ∑ k, ‖p k‖ := by
      simpa [locations, dist_eq_norm] using h 3 0
    have h₄ : (∑ k, ‖p k + axis 1‖) = ∑ k, ‖p k‖ := by
      simpa [locations, dist_eq_norm, sub_neg_eq_add] using h 4 0
    have hsum :
        (∑ k, 4 * ‖p k‖) <
          ∑ k, ((‖p k - axis 0‖ + ‖p k + axis 0‖) +
            (‖p k - axis 1‖ + ‖p k + axis 1‖)) := by
      apply Finset.sum_lt_sum
      · intro k _
        exact (four_norm_lt (p k)).le
      · exact ⟨⟨0, hn⟩, Finset.mem_univ _, four_norm_lt _⟩
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
    linarith
