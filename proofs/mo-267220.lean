import OMAStatements.S_mo_267220

namespace OMA.P_mo_267220

open MeasureTheory Filter

theorem disproof_aux : ¬ (type_of% @OMA.S_mo_267220.main) := by
  intro hmain
  let X := ↥({(0 : ℝ), 1} : Set ℝ)
  let T : X ≃ₜ X := Homeomorph.refl X
  have hsub := hmain X T
  let p0 : X := ⟨0, by simp⟩
  let p1 : X := ⟨1, by simp⟩
  have hp_ne : p0 ≠ p1 := fun h => by
    have h0 := congrArg Subtype.val h
    norm_num [p0, p1] at h0
  have hp_cases : ∀ x : X, x = p0 ∨ x = p1 := by
    rintro ⟨x, hx⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · left; rfl
    · right; rfl
  let δ0 : ProbabilityMeasure X := ⟨Measure.dirac p0, inferInstance⟩
  let δ1 : ProbabilityMeasure X := ⟨Measure.dirac p1, inferInstance⟩
  let μ0 : Measure X := (1 / 2 : ENNReal) • Measure.dirac p0 +
    (1 / 2 : ENNReal) • Measure.dirac p1
  have hμ0_prob : IsProbabilityMeasure μ0 := by
    refine ⟨?_⟩
    simp [μ0, ENNReal.inv_two_add_inv_two]
  let μ : ProbabilityMeasure X := ⟨μ0, hμ0_prob⟩
  have hμ_inv : MeasurePreserving T (μ : Measure X) (μ : Measure X) :=
    MeasurePreserving.id (μ : Measure X)
  have huniv : ({p0} : Set X) ∪ {p1} = Set.univ := by
    ext x; simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_univ, iff_true]
    exact hp_cases x
  have hdisj : Disjoint ({p0} : Set X) {p1} := by simp [hp_ne]
  have hS_sub : {ν : ProbabilityMeasure X | Ergodic T (ν : Measure X)} ⊆
      ({δ0, δ1} : Set (ProbabilityMeasure X)) := by
    intro ν hν
    have hinv : T ⁻¹' ({p1} : Set X) = {p1} := rfl
    have h01 := hν.toPreErgodic.measure_self_or_compl_eq_zero (MeasurableSet.singleton p1) hinv
    rcases h01 with h0 | h1
    · left
      ext s hs
      have h1_0 : (ν : Measure X) {p1} = 0 := h0
      have h0_1 : (ν : Measure X) {p0} = 1 := by
        have hsum := measure_union hdisj (MeasurableSet.singleton p1) (μ := (ν : Measure X))
        rw [huniv, measure_univ, h1_0, add_zero] at hsum
        exact hsum.symm
      rcases (show p0 ∈ s ∨ p0 ∉ s from em _) with h0s | h0s <;>
      rcases (show p1 ∈ s ∨ p1 ∉ s from em _) with h1s | h1s
      · have hs_eq : s = Set.univ := by
          ext x; simp only [Set.mem_univ, iff_true]
          rcases hp_cases x with rfl | rfl <;> assumption
        simp [hs_eq, δ0]
      · have hs_eq : s = {p0} := by
          ext x; simp only [Set.mem_singleton_iff]
          constructor
          · intro hx; rcases hp_cases x with rfl | rfl; exact rfl; exact absurd hx h1s
          · rintro rfl; exact h0s
        simp [hs_eq, δ0, h0_1]
      · have hs_eq : s = {p1} := by
          ext x; simp only [Set.mem_singleton_iff]
          constructor
          · intro hx; rcases hp_cases x with rfl | rfl; exact absurd hx h0s; exact rfl
          · rintro rfl; exact h1s
        simp [hs_eq, δ0, h1_0, hp_ne.symm]
      · have hs_eq : s = ∅ := by
          ext x; simp only [Set.mem_empty_iff_false, iff_false]
          intro hx; rcases hp_cases x with rfl | rfl <;> contradiction
        simp [hs_eq]
    · right
      ext s hs
      have h0_0 : (ν : Measure X) {p0} = 0 := by
        have hc : ({p1} : Set X)ᶜ = {p0} := by
          ext x; simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
          rcases hp_cases x with rfl | rfl
          · simp [hp_ne]
          · simp [hp_ne.symm]
        rwa [← hc]
      have h1_1 : (ν : Measure X) {p1} = 1 := by
        have hsum := measure_union hdisj (MeasurableSet.singleton p1) (μ := (ν : Measure X))
        rw [huniv, measure_univ, h0_0, zero_add] at hsum
        exact hsum.symm
      rcases (show p0 ∈ s ∨ p0 ∉ s from em _) with h0s | h0s <;>
      rcases (show p1 ∈ s ∨ p1 ∉ s from em _) with h1s | h1s
      · have hs_eq : s = Set.univ := by
          ext x; simp only [Set.mem_univ, iff_true]
          rcases hp_cases x with rfl | rfl <;> assumption
        simp [hs_eq, δ1]
      · have hs_eq : s = {p0} := by
          ext x; simp only [Set.mem_singleton_iff]
          constructor
          · intro hx; rcases hp_cases x with rfl | rfl; exact rfl; exact absurd hx h1s
          · rintro rfl; exact h0s
        simp [hs_eq, δ1, h0_0, hp_ne.symm]
      · have hs_eq : s = {p1} := by
          ext x; simp only [Set.mem_singleton_iff]
          constructor
          · intro hx; rcases hp_cases x with rfl | rfl; exact absurd hx h0s; exact rfl
          · rintro rfl; exact h1s
        simp [hs_eq, δ1, h1_1]
      · have hs_eq : s = ∅ := by
          ext x; simp only [Set.mem_empty_iff_false, iff_false]
          intro hx; rcases hp_cases x with rfl | rfl <;> contradiction
        simp [hs_eq]
  have hclosed : IsClosed ({δ0, δ1} : Set (ProbabilityMeasure X)) :=
    ((Set.finite_singleton δ1).insert δ0).isClosed
  have hμ_mem : μ ∈ ({δ0, δ1} : Set (ProbabilityMeasure X)) :=
    closure_minimal hS_sub hclosed (hsub hμ_inv)
  rcases hμ_mem with h | h
  · have := congrArg (fun ν : ProbabilityMeasure X => (ν : Measure X) {p1}) h
    simp [μ, μ0, δ0, hp_ne.symm] at this
  · have := congrArg (fun ν : ProbabilityMeasure X => (ν : Measure X) {p0}) h
    simp [μ, μ0, δ1, hp_ne] at this

end OMA.P_mo_267220

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_267220.main) := OMA.P_mo_267220.disproof_aux
