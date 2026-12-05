import OMAStatements.S_mo_242227
import Mathlib
open MeasureTheory Set OMA.S_mo_242227
open scoped ENNReal

theorem OMA.solution : type_of% @OMA.S_mo_242227.main := by
  intro d k hd hk a ha ha' μ hprob hpos hop x
  let A := miss x a
  let B := opp ⁻¹' A
  have hc : Continuous (fun y : S d => inner ℝ (x : E d) (y : E d)) := continuous_const.inner continuous_subtype_val
  have hA : MeasurableSet A := (isOpen_lt hc continuous_const).measurableSet
  have hB : MeasurableSet B := hop.measurable hA
  have heq : μ B = μ A := hop.measure_preimage hA.nullMeasurableSet
  have hun : A ∪ B = univ := by
    apply eq_univ_of_forall
    intro y
    change inner ℝ (x : E d) (y : E d) < a ∨ inner ℝ (x : E d) (- (y : E d)) < a
    rw [inner_neg_right]
    by_cases h : inner ℝ (x : E d) (y : E d) < a
    · exact Or.inl h
    · right; linarith
  have hsum := measure_union_add_inter (μ := μ) A hB
  rw [hun, measure_univ, heq] at hsum
  have hn : ‖(x : E d)‖ = 1 := by simpa using x.property
  have hs : μ A < 1 := by
    let U : Set (S d) := {y | a < inner ℝ (x : E d) (y : E d)}
    have hu : IsOpen U := isOpen_lt continuous_const hc
    have hx : x ∈ U := by simpa [U, real_inner_self_eq_norm_sq, hn] using ha'
    have hp := hu.measure_pos μ ⟨x,hx⟩
    have hsub : U ⊆ Aᶜ := by
      intro y hy
      change ¬ inner ℝ (x : E d) (y : E d) < a
      exact not_lt_of_ge (le_of_lt (show a < inner ℝ (x : E d) (y : E d) from hy))
    have hp' := lt_of_lt_of_le hp (measure_mono hsub)
    rw [measure_compl hA (measure_ne_top μ A), measure_univ] at hp'
    exact tsub_pos_iff_lt.mp hp'
  have hlt : μ (A ∩ B) < (μ A)^2 := by
    have h := congrArg ENNReal.toReal hsum
    simp [ENNReal.toReal_add, measure_ne_top] at h
    have hs' : (μ A).toReal < 1 := by simpa using (ENNReal.toReal_lt_toReal (measure_ne_top μ A) ENNReal.one_ne_top).mpr hs
    apply (ENNReal.toReal_lt_toReal (measure_ne_top μ _) (ENNReal.pow_ne_top (measure_ne_top μ _))).mp
    rw [ENNReal.toReal_pow]
    nlinarith [sq_pos_of_pos (sub_pos.mpr hs')]
  have box (n : ℕ) (V : Set (S d)) : (Measure.pi (fun _ : Fin n => μ)) {ys | ∀ i, ys i ∈ V} = (μ V)^n := by
    rw [show {ys : Fin n → S d | ∀ i, ys i ∈ V} = univ.pi (fun _ : Fin n => V) by ext; simp, Measure.pi_pi]; simp
  change (Measure.pi _) {ys | ∀ i : Fin k, ys i ∈ A ∩ B} < (Measure.pi _) {ys | ∀ i : Fin (2*k), ys i ∈ A}
  rw [box, box, pow_mul]
  exact ENNReal.pow_lt_pow_left (Nat.ne_of_gt hk) hlt
