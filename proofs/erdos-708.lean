import OMAStatements.S_erdos_708

open OMA.S_erdos_708

private lemma g_zero : g 0 = 0 := by
  unfold g
  apply Nat.sInf_eq_zero.mpr
  left
  intro A hA hcard
  have hpos : 0 < A.card := Finset.card_pos.mpr hA
  omega

private lemma g_le_add_one (n : ℕ) (hn : 1 ≤ n) : g n ≤ n + 1 := by
  unfold g
  by_cases hne : {k : ℕ | AdmissibleSize n k}.Nonempty
  · have hadm : AdmissibleSize n (sInf {k : ℕ | AdmissibleSize n k}) := Nat.sInf_mem hne
    let A : Finset ℕ := Finset.Icc 2 (n + 1)
    have hA : A.Nonempty := ⟨2, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
    have hAcard : A.card = n := by
      simp [A]
    have hAge : ∀ a ∈ A, 2 ≤ a := fun a ha => (Finset.mem_Icc.mp ha).1
    have hAmax : A.max' hA = n + 1 := by
      apply le_antisymm
      · exact Finset.max'_le A hA (n + 1) (fun a ha => (Finset.mem_Icc.mp ha).2)
      · exact Finset.le_max' A (n + 1) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
    let I : Finset ℕ := Finset.Icc 1 (n + 1)
    have hI : IsConsecutiveBlock I (A.max' hA) := by
      refine ⟨1, ?_⟩
      rw [hAmax]
      simp [I]
    obtain ⟨B, hBI, hBcard, _⟩ := hadm A hA hAcard hAge I hI
    have hcard : B.card ≤ I.card := Finset.card_le_card hBI
    have hIcard : I.card = n + 1 := by
      simp [I]
    omega
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Nat.sInf_empty]
    omega

theorem OMA.solution : type_of% @OMA.S_erdos_708.main := by
  intro atTop ε hε
  refine Filter.Eventually.of_forall fun n => ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [g_zero]
  · have hg : g n ≤ n + 1 := g_le_add_one n hn
    have h1 : (g n : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast hg
    have h2 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    nlinarith
