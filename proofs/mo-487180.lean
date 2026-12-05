import OMAStatements.S_mo_487180

/-! The four-function counterexample is due to @Solfanbtc, PR #16447.
The carries in x+x and x+2x take values in {0,1}. After subtracting the common
term 4⌊x⌋+2⌊2x⌋, the four values are the two carries and their doubles. -/
open OMA.S_mo_487180

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_487180.main) := by
  classical
  intro h
  let f₁ := floorSum [1, 1, 1, 2, 3]
  let f₂ := floorSum [1, 1, 2, 2, 2]
  let f₃ := floorSum [1, 1, 3, 3]
  let f₄ := floorSum [2, 2, 2, 2]
  let S : Finset (ℝ → ℤ) := {f₁, f₂, f₃, f₄}
  obtain ⟨x, _, f, hf, uniq⟩ := h S (by simp [S]) (by
    intro g hg
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hg
    rcases hg with rfl | rfl | rfl | rfl <;> refine ⟨_, ?_, rfl⟩ <;> decide)
  have carry (p q : ℝ) := And.intro (Int.le_floor_add p q) (Int.le_floor_add_floor p q)
  have two := carry x x
  have three := carry x (2 * x)
  rw [← two_mul x] at two
  rw [show x + 2 * x = 3 * x by ring] at three
  have compare (g : ℝ → ℤ) (hg : g ∈ S) :
      f x < g x ∨ (f (1/3) = g (1/3) ∧ f (1/2) = g (1/2)) := by
    by_cases e : g = f
    · simp [e]
    · exact Or.inl (uniq g hg e)
  have c₁ := compare f₁ (by simp [S])
  have c₂ := compare f₂ (by simp [S])
  have c₃ := compare f₃ (by simp [S])
  have c₄ := compare f₄ (by simp [S])
  simp only [S, Finset.mem_insert, Finset.mem_singleton] at hf
  rcases hf with rfl | rfl | rfl | rfl <;>
    norm_num [f₁, f₂, f₃, f₄, floorSum] at c₁ c₂ c₃ c₄ <;> omega
