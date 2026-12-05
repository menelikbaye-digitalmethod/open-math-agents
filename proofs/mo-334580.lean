import OMAStatements.S_mo_334580
import Mathlib

open OMA.S_mo_334580

private def f1Normal : Fin 4 → Fin 2 → ℤ :=
  ![![0, 1], ![1, 0], ![-1, -1], ![1, 1]]

private def f1Rhs : Fin 4 → ℝ :=
  ![0, 0, -2, 1]

private def f1Polytope : Set (Fin 2 → ℝ) :=
  halfSpacePolytope f1Normal f1Rhs

private lemma mem_f1Polytope (x : Fin 2 → ℝ) :
    x ∈ f1Polytope ↔ 0 ≤ x 1 ∧ 0 ≤ x 0 ∧ x 0 + x 1 ≤ 2 ∧ 1 ≤ x 0 + x 1 := by
  constructor
  · intro hx
    have h0 := hx 0
    have h1 := hx 1
    have h2 := hx 2
    have h3 := hx 3
    simp [Fin.sum_univ_two, f1Normal, f1Rhs] at h0 h1 h2 h3
    exact ⟨h0, h1, by linarith, h3⟩
  · intro ⟨h0, h1, h2, h3⟩ i
    fin_cases i <;> simp [Fin.sum_univ_two, f1Normal, f1Rhs] <;> linarith

private lemma f1Compact : IsCompact f1Polytope := by
  have hclosed : IsClosed f1Polytope := by
    have heq : f1Polytope =
        ⋂ i : Fin 4, { x : Fin 2 → ℝ | f1Rhs i ≤ ∑ j : Fin 2, (f1Normal i j : ℝ) * x j } := by
      ext x
      simp [f1Polytope, halfSpacePolytope]
    rw [heq]
    refine isClosed_iInter fun i => isClosed_le continuous_const ?_
    fun_prop
  have hsub : f1Polytope ⊆ Set.Icc (fun _ : Fin 2 => (0 : ℝ)) (fun _ : Fin 2 => 2) := by
    intro x hx
    rw [mem_f1Polytope] at hx
    constructor <;> intro j <;> fin_cases j <;> dsimp <;> linarith
  exact isCompact_Icc.of_isClosed_subset hclosed hsub

private lemma f1NonemptyInterior :
    ∃ x : Fin 2 → ℝ, ∀ i : Fin 4, f1Rhs i < ∑ j : Fin 2, (f1Normal i j : ℝ) * x j := by
  refine ⟨![(3 : ℝ) / 4, 3 / 4], fun i => ?_⟩
  fin_cases i <;>
    simp [Fin.sum_univ_two, f1Normal, f1Rhs] <;>
    norm_num

private lemma f1Irredundant :
    ∀ i : Fin 4, ∃ x : Fin 2 → ℝ,
      (∑ j : Fin 2, (f1Normal i j : ℝ) * x j = f1Rhs i) ∧
      (∀ k : Fin 4, k ≠ i → f1Rhs k < ∑ j : Fin 2, (f1Normal k j : ℝ) * x j) := by
  intro i
  fin_cases i
  · refine ⟨![(3 : ℝ) / 2, 0], ?_, fun k hk => ?_⟩
    · simp [Fin.sum_univ_two, f1Normal, f1Rhs]
    · fin_cases k
      · exact absurd rfl hk
      · simp [Fin.sum_univ_two, f1Normal, f1Rhs]
      · simp [Fin.sum_univ_two, f1Normal, f1Rhs]; norm_num
      · simp [Fin.sum_univ_two, f1Normal, f1Rhs]; norm_num
  · refine ⟨![0, (3 : ℝ) / 2], ?_, fun k hk => ?_⟩
    · simp [Fin.sum_univ_two, f1Normal, f1Rhs]
    · fin_cases k
      · simp [Fin.sum_univ_two, f1Normal, f1Rhs]
      · exact absurd rfl hk
      · simp [Fin.sum_univ_two, f1Normal, f1Rhs]; norm_num
      · simp [Fin.sum_univ_two, f1Normal, f1Rhs]; norm_num
  · refine ⟨![(1 : ℝ), 1], ?_, fun k hk => ?_⟩
    · simp [Fin.sum_univ_two, f1Normal, f1Rhs]; norm_num
    · fin_cases k
      · simp [Fin.sum_univ_two, f1Normal, f1Rhs]
      · simp [Fin.sum_univ_two, f1Normal, f1Rhs]
      · exact absurd rfl hk
      · simp [Fin.sum_univ_two, f1Normal, f1Rhs]
  · refine ⟨![(1 : ℝ) / 2, 1 / 2], ?_, fun k hk => ?_⟩
    · simp [Fin.sum_univ_two, f1Normal, f1Rhs]; norm_num
    · fin_cases k
      · simp [Fin.sum_univ_two, f1Normal, f1Rhs]
      · simp [Fin.sum_univ_two, f1Normal, f1Rhs]
      · simp [Fin.sum_univ_two, f1Normal, f1Rhs]; norm_num
      · exact absurd rfl hk

private lemma f1Extreme_cases {p : Fin 2 → ℝ} (hp : p ∈ f1Polytope.extremePoints ℝ) :
    p = ![1, 0] ∨ p = ![2, 0] ∨ p = ![0, 2] ∨ p = ![0, 1] := by
  have ⟨hmem, hext⟩ := mem_extremePoints_iff_left.mp hp
  have ⟨hy0, hx0, hsum2, hsum1⟩ := (mem_f1Polytope p).mp hmem
  by_cases hpos : 0 < p 0 ∧ 0 < p 1
  · exfalso
    set ε : ℝ := min (p 0) (p 1) / 2 with hε_def
    have hε_pos : 0 < ε := by
      have : 0 < min (p 0) (p 1) := lt_min hpos.1 hpos.2
      linarith
    have hε0 : ε ≤ p 0 / 2 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
    have hε1 : ε ≤ p 1 / 2 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
    let p₁ : Fin 2 → ℝ := ![p 0 + ε, p 1 - ε]
    let p₂ : Fin 2 → ℝ := ![p 0 - ε, p 1 + ε]
    have hp₁ : p₁ ∈ f1Polytope := (mem_f1Polytope p₁).mpr ⟨by simp [p₁]; linarith, by simp [p₁]; linarith, by simp [p₁]; linarith, by simp [p₁]; linarith⟩
    have hp₂ : p₂ ∈ f1Polytope := (mem_f1Polytope p₂).mpr ⟨by simp [p₂]; linarith, by simp [p₂]; linarith, by simp [p₂]; linarith, by simp [p₂]; linarith⟩
    have hseg : p ∈ openSegment ℝ p₁ p₂ := by
      refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
      ext j
      fin_cases j <;> simp [p₁, p₂] <;> ring
    have heq := hext p₁ hp₁ p₂ hp₂ hseg
    have h0 := congrFun heq 0
    simp [p₁] at h0
    linarith
  · have hzero : p 0 = 0 ∨ p 1 = 0 := by
      rcases lt_or_eq_of_le hx0 with hx | hx
      · rcases lt_or_eq_of_le hy0 with hy | hy
        · exact absurd ⟨hx, hy⟩ hpos
        · exact Or.inr hy.symm
      · exact Or.inl hx.symm
    rcases hzero with hx | hy
    · by_cases hy1 : p 1 = 1
      · right; right; right
        ext j; fin_cases j <;> simp [hx, hy1]
      · by_cases hy2 : p 1 = 2
        · right; right; left
          ext j; fin_cases j <;> simp [hx, hy2]
        · exfalso
          have h1lt : 1 < p 1 := by
            rcases lt_or_eq_of_le (show 1 ≤ p 1 by linarith) with h | h
            · exact h
            · exact absurd h.symm hy1
          have hlt2 : p 1 < 2 := by
            rcases lt_or_eq_of_le (show p 1 ≤ 2 by linarith) with h | h
            · exact h
            · exact absurd h hy2
          set ε : ℝ := min (p 1 - 1) (2 - p 1) / 2 with hε_def
          have hε_pos : 0 < ε := by
            have : 0 < min (p 1 - 1) (2 - p 1) := lt_min (by linarith) (by linarith)
            linarith
          have hε1 : ε ≤ (p 1 - 1) / 2 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
          have hε2 : ε ≤ (2 - p 1) / 2 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
          let p₁ : Fin 2 → ℝ := ![0, p 1 + ε]
          let p₂ : Fin 2 → ℝ := ![0, p 1 - ε]
          have hp₁ : p₁ ∈ f1Polytope := (mem_f1Polytope p₁).mpr ⟨by simp [p₁]; linarith, by simp [p₁], by simp [p₁]; linarith, by simp [p₁]; linarith⟩
          have hp₂ : p₂ ∈ f1Polytope := (mem_f1Polytope p₂).mpr ⟨by simp [p₂]; linarith, by simp [p₂], by simp [p₂]; linarith, by simp [p₂]; linarith⟩
          have hseg : p ∈ openSegment ℝ p₁ p₂ := by
            refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
            ext j; fin_cases j <;> (simp [p₁, p₂, hx]; try ring)
          have heq := hext p₁ hp₁ p₂ hp₂ hseg
          have h1 := congrFun heq 1
          simp [p₁] at h1
          linarith
    · by_cases hx1 : p 0 = 1
      · left
        ext j; fin_cases j <;> simp [hx1, hy]
      · by_cases hx2 : p 0 = 2
        · right; left
          ext j; fin_cases j <;> simp [hx2, hy]
        · exfalso
          have h1lt : 1 < p 0 := by
            rcases lt_or_eq_of_le (show 1 ≤ p 0 by linarith) with h | h
            · exact h
            · exact absurd h.symm hx1
          have hlt2 : p 0 < 2 := by
            rcases lt_or_eq_of_le (show p 0 ≤ 2 by linarith) with h | h
            · exact h
            · exact absurd h hx2
          set ε : ℝ := min (p 0 - 1) (2 - p 0) / 2 with hε_def
          have hε_pos : 0 < ε := by
            have : 0 < min (p 0 - 1) (2 - p 0) := lt_min (by linarith) (by linarith)
            linarith
          have hε1 : ε ≤ (p 0 - 1) / 2 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
          have hε2 : ε ≤ (2 - p 0) / 2 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
          let p₁ : Fin 2 → ℝ := ![p 0 + ε, 0]
          let p₂ : Fin 2 → ℝ := ![p 0 - ε, 0]
          have hp₁ : p₁ ∈ f1Polytope := (mem_f1Polytope p₁).mpr ⟨by simp [p₁], by simp [p₁]; linarith, by simp [p₁]; linarith, by simp [p₁]; linarith⟩
          have hp₂ : p₂ ∈ f1Polytope := (mem_f1Polytope p₂).mpr ⟨by simp [p₂], by simp [p₂]; linarith, by simp [p₂]; linarith, by simp [p₂]; linarith⟩
          have hseg : p ∈ openSegment ℝ p₁ p₂ := by
            refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
            ext j; fin_cases j <;> (simp [p₁, p₂, hy]; try ring)
          have heq := hext p₁ hp₁ p₂ hp₂ hseg
          have h0 := congrFun heq 0
          simp [p₁] at h0
          linarith

private lemma f1DelzantCond :
    ∀ p ∈ f1Polytope.extremePoints ℝ,
      ∃ idx : Fin 2 ↪ Fin 4,
        (∀ i : Fin 4,
          (∑ j : Fin 2, (f1Normal i j : ℝ) * p j = f1Rhs i) ↔ i ∈ Set.range idx) ∧
        IsUnit (Matrix.of (fun k j : Fin 2 => f1Normal (idx k) j)).det := by
  intro p hp
  rcases f1Extreme_cases hp with rfl | rfl | rfl | rfl
  · refine ⟨⟨![0, 3], by decide⟩, fun i => ?_, ?_⟩
    · fin_cases i <;> simp [Fin.sum_univ_two, f1Normal, f1Rhs]
    · simp [Matrix.det_fin_two, f1Normal]
  · refine ⟨⟨![0, 2], by decide⟩, fun i => ?_, ?_⟩
    · fin_cases i <;> simp [Fin.sum_univ_two, f1Normal, f1Rhs]
    · simp [Matrix.det_fin_two, f1Normal]
  · refine ⟨⟨![1, 2], by decide⟩, fun i => ?_, ?_⟩
    · fin_cases i <;> simp [Fin.sum_univ_two, f1Normal, f1Rhs]
    · simp [Matrix.det_fin_two, f1Normal]
  · refine ⟨⟨![1, 3], by decide⟩, fun i => ?_, ?_⟩
    · fin_cases i <;> simp [Fin.sum_univ_two, f1Normal, f1Rhs]
    · simp [Matrix.det_fin_two, f1Normal]

private def f1Delzant : DelzantPolytope 2 4 where
  dim_pos := by norm_num
  normal := f1Normal
  rhs := f1Rhs
  compact := f1Compact
  nonempty_interior := f1NonemptyInterior
  irredundant := f1Irredundant
  delzant := f1DelzantCond

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_334580.main) := by
  intro h
  have h2 := h 2 4 f1Delzant
  have h1 : 1 ∈ positiveChernValues f1Delzant := by
    refine ⟨by norm_num, ![1, 1, 0, -1], ?_, ?_⟩
    · intro j
      fin_cases j <;> decide
    · decide
  have hle : minimalChernNumber f1Delzant ≤ 1 := Nat.sInf_le h1
  omega
