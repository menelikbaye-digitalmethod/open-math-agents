import OMAStatements.S_arxiv_1810_00915

open Finset OMA.S_arxiv_1810_00915 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1810_00915.main := by
  intro n k t htk htn F hF _ h
  by_cases hkn : n < k
  · have hFe : F = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro A hA
      have h1 := Finset.card_le_univ A
      rw [hF A hA, Fintype.card_fin] at h1
      omega
    obtain ⟨S, -, hS⟩ := Finset.exists_subset_card_eq
      (s := (univ : Finset (Fin n))) (n := t) (by simpa using htn)
    refine ⟨S, hS, ?_⟩
    subst hFe
    simp [degree]
  rw [not_lt] at hkn
  have hn : 0 < n := by omega
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨x0, -, hx0⟩ := Finset.exists_mem_eq_sup (univ : Finset (Fin n)) univ_nonempty
    (fun i => degree F {i})
  set P := powersetCard t ((univ : Finset (Fin n)).erase x0) with hP
  have hPcard : P.card = (n - 1).choose t := by
    simp [hP, card_erase_of_mem]
  have hdc : ∑ T ∈ P, degree F T = ∑ A ∈ F, ((A.erase x0).card).choose t := by
    have h1 := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := P) (t := F)
      (fun T A => T ⊆ A)
    have h2 : ∀ A ∈ F, (P.bipartiteBelow (fun T A => T ⊆ A) A).card
        = ((A.erase x0).card).choose t := by
      intro A _
      rw [← card_powersetCard]
      congr 1
      ext T
      simp only [bipartiteBelow, mem_filter, hP, mem_powersetCard, subset_erase, subset_univ,
        true_and]
      tauto
    rw [← Finset.sum_congr rfl h2, ← h1]
    rfl
  set D := degree F {x0} with hD
  have hD1 : (F.filter (fun A => x0 ∈ A)).card = D := by
    simp [hD, degree]
  have hD2 : (F.filter (fun A => ¬ x0 ∈ A)).card = F.card - D := by
    have := Finset.card_filter_add_card_filter_not (s := F) (fun A => x0 ∈ A)
    omega
  have hsum : ∑ A ∈ F, ((A.erase x0).card).choose t
      = D * (k - 1).choose t + (F.card - D) * k.choose t := by
    rw [← Finset.sum_filter_add_sum_filter_not F (fun A => x0 ∈ A)]
    congr 1
    · rw [← hD1, ← smul_eq_mul, ← Finset.sum_const]
      apply Finset.sum_congr rfl
      intro A hA
      rw [mem_filter] at hA
      rw [card_erase_of_mem hA.2, hF A hA.1]
    · rw [← hD2, ← smul_eq_mul, ← Finset.sum_const]
      apply Finset.sum_congr rfl
      intro A hA
      rw [mem_filter] at hA
      rw [erase_eq_of_notMem hA.2, hF A hA.1]
  have hPne : P.Nonempty := by
    rw [← card_pos, hPcard]
    exact Nat.choose_pos (by omega)
  by_contra hcon
  simp only [not_exists, not_and, not_le] at hcon
  have hall : ∀ T ∈ P, (n - t - 1).choose (k - t - 1) + 1 ≤ degree F T := by
    intro T hT
    have := hcon T (mem_powersetCard.mp hT).2
    omega
  have hlow := Finset.card_nsmul_le_sum P (fun T => degree F T) _ hall
  rw [hdc, hsum, hPcard, smul_eq_mul] at hlow
  have hid1 : (k - 1).choose t * k = k.choose t * (k - t) := by
    have := Nat.choose_mul_succ_eq (k - 1) t
    have e : k - 1 + 1 = k := by omega
    rw [e] at this
    exact this
  have hid2 : (n - 1).choose (k - 1) * (k - 1).choose t
      = (n - 1).choose t * (n - t - 1).choose (k - t - 1) := by
    have := Nat.choose_mul (n := n - 1) (k := k - 1) (s := t) (by omega)
    have e1 : n - 1 - t = n - t - 1 := by omega
    have e2 : k - 1 - t = k - t - 1 := by omega
    rw [e1, e2] at this
    exact this
  have hmd : maxDegree F = D := hx0
  have hdiv : diversity F = F.card - D := by
    simp [diversity, hmd]
  rw [hmd, hdiv] at h
  have hNpos0 : 0 < (n - 1).choose t := by rw [← hPcard]; exact card_pos.mpr hPne
  generalize (k - 1).choose t = a at *
  generalize k.choose t = b at *
  generalize (n - 1).choose t = N at *
  generalize (n - 1).choose (k - 1) = M at *
  generalize (n - t - 1).choose (k - t - 1) = R at *
  generalize F.card - D = g at *
  have hd : (0 : ℝ) < (k : ℝ) - (t : ℝ) := by
    have : (t : ℝ) < (k : ℝ) := by exact_mod_cast htk
    linarith
  have h3 : ((k : ℝ) - t) * D + (k : ℝ) * g ≤ ((k : ℝ) - t) * M := by
    have := mul_le_mul_of_nonneg_left h hd.le
    have e : ((k : ℝ) - t) * ((D : ℝ) + (k : ℝ) / ((k : ℝ) - t) * g)
        = ((k : ℝ) - t) * D + (k : ℝ) * g := by
      field_simp
    linarith
  have hid1r : (a : ℝ) * k = (b : ℝ) * ((k : ℝ) - t) := by
    have := congrArg (Nat.cast : ℕ → ℝ) hid1
    push_cast [Nat.cast_sub htk.le] at this
    exact this
  have hid2r : (M : ℝ) * a = (N : ℝ) * R := by exact_mod_cast hid2
  have hlowr : (N : ℝ) * ((R : ℝ) + 1) ≤ (D : ℝ) * a + (g : ℝ) * b := by exact_mod_cast hlow
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hNpos0
  have ha0 : (0 : ℝ) ≤ a := by positivity
  have h4 := mul_le_mul_of_nonneg_right h3 ha0
  have h5 : ((k : ℝ) - t) * ((D : ℝ) * a + (g : ℝ) * b) ≤ ((k : ℝ) - t) * ((N : ℝ) * R) := by
    have e1 : ((k : ℝ) - t) * ((D : ℝ) * a + (g : ℝ) * b)
        = (((k : ℝ) - t) * D + (k : ℝ) * g) * a := by
      have : (g : ℝ) * ((b : ℝ) * ((k : ℝ) - t)) = (g : ℝ) * ((a : ℝ) * k) := by rw [hid1r]
      linarith
    have e2 : ((k : ℝ) - t) * ((N : ℝ) * R) = ((k : ℝ) - t) * M * a := by
      rw [← hid2r]; ring
    rw [e1, e2]
    exact h4
  have h6 := le_of_mul_le_mul_left h5 hd
  nlinarith
