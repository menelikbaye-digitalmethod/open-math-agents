import OMAStatements.S_mo_114530

open scoped Matrix

open OMA.S_mo_114530 in
theorem OMA.solution : type_of% @OMA.S_mo_114530.main := by
  intro n hn m S hS
  -- a point of the constraint set: the first unit vector
  obtain ⟨x, hx⟩ : ∃ x : Fin n → ℝ, x ∈ AbsSumOne n := by
    refine ⟨Pi.single (⟨0, hn⟩ : Fin n) (1 : ℝ), ?_⟩
    show ∑ i, |(Pi.single (⟨0, hn⟩ : Fin n) (1 : ℝ) : Fin n → ℝ) i| = 1
    rw [Finset.sum_eq_single (⟨0, hn⟩ : Fin n)]
    · simp
    · intro b _ hb
      simp [hb]
    · intro h
      exact absurd (Finset.mem_univ _) h
  -- the constraint set is symmetric under `x ↦ -x`
  have hnx : -x ∈ AbsSumOne n := by
    have h1 : ∑ i, |x i| = 1 := hx
    show ∑ i, |(-x) i| = 1
    simpa [Pi.neg_apply, abs_neg] using h1
  rw [← hS] at hx hnx
  obtain ⟨y1, h1a, h1e⟩ : ∃ y : Fin m → ℝ, S.Sat x y := hx
  obtain ⟨y2, h2a, h2e⟩ : ∃ y : Fin m → ℝ, S.Sat (-x) y := hnx
  -- linearity: the midpoint of the two feasible points satisfies every constraint
  have key : ∀ (k : ℕ) (P : Matrix (Fin k) (Fin n) ℝ) (Q : Matrix (Fin k) (Fin m) ℝ)
      (i : Fin k),
      (P *ᵥ (0 : Fin n → ℝ)) i + (Q *ᵥ ((1 / 2 : ℝ) • (y1 + y2))) i
        = (1 / 2 : ℝ) * (((P *ᵥ x) i + (Q *ᵥ y1) i) + ((P *ᵥ (-x)) i + (Q *ᵥ y2) i)) := by
    intro k P Q i
    rw [Matrix.mulVec_zero, Matrix.mulVec_smul, Matrix.mulVec_add, Matrix.mulVec_neg]
    simp only [Pi.zero_apply, Pi.smul_apply, Pi.add_apply, Pi.neg_apply, smul_eq_mul]
    ring
  have h0 : (0 : Fin n → ℝ) ∈ S.feasibleX := by
    refine ⟨(1 / 2 : ℝ) • (y1 + y2), ?_, ?_⟩
    · intro i
      rw [key]
      have h1 := h1a i
      have h2 := h2a i
      linarith
    · intro j
      rw [key, h1e j, h2e j]
      ring
  rw [hS] at h0
  have h0' : ∑ i : Fin n, |(0 : Fin n → ℝ) i| = 1 := h0
  simp at h0'
