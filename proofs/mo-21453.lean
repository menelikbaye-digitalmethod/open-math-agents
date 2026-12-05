import OMAStatements.S_mo_21453
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_21453.main := by
  intro T hT
  have hT0 : (0 : ℝ) < T := hT.out
  have hint : ∀ x : AddCircle T, ∫ t, (fourier 1 : C(AddCircle T, ℂ)) (x - t) = 0 := by
    intro x
    have h1 : ∫ t, (fourier 1 : C(AddCircle T, ℂ)) (x - t)
        = ∫ t, (fourier 1 : C(AddCircle T, ℂ)) t :=
      MeasureTheory.integral_sub_left_eq_self (fun t => (fourier 1 : C(AddCircle T, ℂ)) t) MeasureTheory.volume x
    have h2 : ∫ t, (fourier 1 : C(AddCircle T, ℂ)) t
        = ∫ t, (fourier 1 : C(AddCircle T, ℂ)) (t + ((T / 2 / (1 : ℤ) : ℝ) : AddCircle T)) :=
      (MeasureTheory.integral_add_right_eq_self (fun t => (fourier 1 : C(AddCircle T, ℂ)) t) _).symm
    have h3 : ∀ t : AddCircle T, (fourier 1 : C(AddCircle T, ℂ)) (t + ((T / 2 / (1 : ℤ) : ℝ) : AddCircle T))
        = - (fourier 1 : C(AddCircle T, ℂ)) t := by
      intro t
      exact fourier_add_half_inv_index (by norm_num) hT0 t
    simp_rw [h3] at h2
    rw [MeasureTheory.integral_neg] at h2
    rw [h1]
    have : (2 : ℂ) * ∫ t, (fourier 1 : C(AddCircle T, ℂ)) t = 0 := by linear_combination h2
    simpa using this
  refine ⟨fun _ => 1, fun t => (fourier 1 : C(AddCircle T, ℂ)) t, continuous_const,
    (fourier 1 : C(AddCircle T, ℂ)).continuous, ?_, ?_, ?_, ?_⟩
  · intro p
    constructor
    · exact MeasureTheory.memLp_const 1
    · exact MeasureTheory.MemLp.of_bound
        (fourier 1 : C(AddCircle T, ℂ)).continuous.aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun t => by
          rw [fourier_apply, one_smul]; exact (Circle.norm_coe _).le)
  · intro h
    have h0 : (MeasureTheory.volume : MeasureTheory.Measure (AddCircle T)) Set.univ = 0 := by
      have := h
      rw [Filter.EventuallyEq, MeasureTheory.ae_iff] at this
      simpa using this
    rw [AddCircle.measure_univ] at h0
    simp at h0
    linarith
  · intro h
    have h0 : (MeasureTheory.volume : MeasureTheory.Measure (AddCircle T)) Set.univ = 0 := by
      have := h
      rw [Filter.EventuallyEq, MeasureTheory.ae_iff] at this
      have h2 : {a : AddCircle T | ¬ (fourier 1 : C(AddCircle T, ℂ)) a = (0 : AddCircle T → ℂ) a} = Set.univ := by
        ext a
        simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, Pi.zero_apply]
        intro h0
        have h1 : ‖(fourier 1 : C(AddCircle T, ℂ)) a‖ = 1 := by
          rw [fourier_apply, one_smul]; exact Circle.norm_coe _
        rw [h0] at h1
        simp at h1
      rw [h2] at this
      exact this
    rw [AddCircle.measure_univ] at h0
    simp at h0
    linarith
  · intro x
    simpa using hint x
