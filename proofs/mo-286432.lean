import OMAStatements.S_mo_286432

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_286432.main) := by
  intro hmain
  let E : Submodule ℝ (ℝ → ℝ) :=
    { carrier := {f | ∃ p : Polynomial ℝ, f = p.eval}
      zero_mem' := ⟨0, by ext x; simp⟩
      add_mem' := by rintro _ _ ⟨p, rfl⟩ ⟨q, rfl⟩; exact ⟨p + q, by ext x; simp⟩
      smul_mem' := by rintro c _ ⟨p, rfl⟩; exact ⟨Polynomial.C c * p, by ext x; simp⟩ }
  let ev : ∀ n : ℕ, (Fin (n + 1) → ℝ) → E := fun n c =>
    ⟨fun x => ∑ k : Fin (n + 1), c k * x ^ (k : ℕ),
      ⟨∑ k : Fin (n + 1), Polynomial.C (c k) * Polynomial.X ^ (k : ℕ), by
        ext x
        change _ = Polynomial.evalRingHom x _
        rw [map_sum]
        simp⟩⟩
  have hev_cont : ∀ n, Continuous (ev n) := fun n =>
    (continuous_pi fun _ => continuous_finsetSum _ fun k _ =>
      (continuous_apply k).mul continuous_const).subtype_mk _
  have hev_cover : ∀ f : E, ∃ n c, ev n c = f := by
    rintro ⟨_, ⟨p, rfl⟩⟩
    refine ⟨p.natDegree, fun k => p.coeff (k : ℕ), ?_⟩
    apply Subtype.ext
    ext x
    change ∑ k : Fin (p.natDegree + 1), p.coeff (k : ℕ) * x ^ (k : ℕ) = p.eval x
    rw [Fin.sum_univ_eq_sum_range (fun k => p.coeff k * x ^ k), Polynomial.eval_eq_sum_range]
  have hborel : ∀ B : Set (Set E), TopologicalSpace.IsTopologicalBasis B →
      MeasurableSpace.generateFrom B = borel E := by
    intro B hB
    refine le_antisymm ?_ ?_
    · refine MeasurableSpace.generateFrom_le fun V hV => ?_
      exact MeasurableSpace.measurableSet_generateFrom (hB.isOpen hV)
    · refine MeasurableSpace.generateFrom_le fun U hU => ?_
      let I : Set (Set E) := {V | V ∈ B ∧ V ⊆ U}
      have hU_eq : U = ⋃ V ∈ I, V := by
        ext f
        simp only [Set.mem_iUnion, I]
        constructor
        · intro hf
          obtain ⟨V, hVB, hfV, hVU⟩ := hB.exists_subset_of_mem_open hf hU
          exact ⟨V, ⟨hVB, hVU⟩, hfV⟩
        · rintro ⟨V, ⟨_, hVU⟩, hfV⟩
          exact hVU hfV
      have hsub : ∀ n : ℕ, ∃ T ⊆ I, T.Countable ∧
          ⋃ V ∈ T, ev n ⁻¹' V = ⋃ V ∈ I, ev n ⁻¹' V := fun n =>
        TopologicalSpace.isOpen_biUnion_countable I (fun V => ev n ⁻¹' V)
          fun V hV => (hB.isOpen hV.1).preimage (hev_cont n)
      choose T hTI hTc hTeq using hsub
      have hUnion_eq : U = ⋃ n : ℕ, ⋃ V ∈ T n, V := by
        ext f
        constructor
        · intro hf
          obtain ⟨n, c, hcf⟩ := hev_cover f
          have hmem : c ∈ ⋃ V ∈ I, ev n ⁻¹' V := by
            rw [hU_eq] at hf
            simp only [Set.mem_iUnion, Set.mem_preimage] at hf ⊢
            rcases hf with ⟨V, hVI, hfV⟩
            exact ⟨V, hVI, hcf.symm ▸ hfV⟩
          rw [← hTeq n] at hmem
          simp only [Set.mem_iUnion, Set.mem_preimage] at hmem ⊢
          rcases hmem with ⟨V, hVT, hcV⟩
          exact ⟨n, V, hVT, hcf ▸ hcV⟩
        · simp only [Set.mem_iUnion]
          rintro ⟨n, V, hVT, hfV⟩
          exact (hTI n hVT).2 hfV
      rw [hUnion_eq]
      exact MeasurableSet.iUnion fun n =>
        MeasurableSet.biUnion (hTc n) fun V hVT =>
          MeasurableSpace.measurableSet_generateFrom (hTI n hVT).1
  have : SecondCountableTopology E := hmain E hborel
  obtain ⟨U, _, hU_mem⟩ := Filter.exists_antitone_seq (nhds (0 : E))
  have hcyl : ∀ k : ℕ, ∃ F : Finset ℝ, ∃ t : ℝ → Set ℝ,
      (∀ x, t x ∈ nhds (0 : ℝ)) ∧ {f : E | ∀ x ∈ F, f.1 x ∈ t x} ⊆ U k := by
    intro k
    have hUk : U k ∈ nhds (0 : E) := hU_mem.mpr ⟨k, le_rfl⟩
    rw [show (0 : E) = ⟨0, E.zero_mem⟩ from rfl, nhds_subtype_eq_comap, Filter.mem_comap] at hUk
    obtain ⟨V, hV, hVU⟩ := hUk
    rw [nhds_pi, Filter.mem_pi'] at hV
    obtain ⟨F, t, ht, hFV⟩ := hV
    refine ⟨F, t, ht, fun f hf => hVU (hFV fun x hx => hf x (Finset.mem_coe.mp hx))⟩
  choose F t ht hFU using hcyl
  have hF_count : (⋃ k : ℕ, (F k : Set ℝ)).Countable :=
    Set.countable_iUnion fun k => (F k).countable_toSet
  have hex : ∃ x₀ : ℝ, x₀ ∉ ⋃ k : ℕ, (F k : Set ℝ) := by
    by_contra h
    push Not at h
    exact Cardinal.not_countable_real (hF_count.mono fun x _ => h x)
  obtain ⟨x₀, hx₀⟩ := hex
  let W : Set E := {f | |f.1 x₀| < 1}
  have hW_nhds : W ∈ nhds (0 : E) := by
    have hW_eq : W = (fun f : E => f.1 x₀) ⁻¹' Metric.ball (0 : ℝ) 1 := by
      ext f
      simp only [W, Set.mem_preimage, Metric.mem_ball, Real.dist_eq, sub_zero]
      rfl
    rw [hW_eq]
    have hcont : Continuous (fun f : E => f.1 x₀) :=
      (continuous_apply x₀).comp continuous_subtype_val
    exact (Metric.isOpen_ball.preimage hcont).mem_nhds (by simp [Metric.mem_ball])
  obtain ⟨k, hkW⟩ := hU_mem.mp hW_nhds
  let q : Polynomial ℝ :=
    ∏ a ∈ F k, (Polynomial.C ((x₀ - a)⁻¹) * (Polynomial.X - Polynomial.C a))
  let f : E := ⟨q.eval, ⟨q, rfl⟩⟩
  have hfU : f ∈ U k := hFU k fun x hx => by
    have h0 : q.eval x = 0 := by
      change Polynomial.evalRingHom x q = 0
      dsimp only [q]
      rw [map_prod]
      refine Finset.prod_eq_zero hx ?_
      simp
    change q.eval x ∈ t k x
    rw [h0]
    exact mem_of_mem_nhds (ht k x)
  have hfW : |f.1 x₀| < 1 := hkW hfU
  have hfx₀ : f.1 x₀ = 1 := by
    change Polynomial.evalRingHom x₀ q = 1
    dsimp only [q]
    rw [map_prod]
    refine Finset.prod_eq_one fun a ha => ?_
    have hne : x₀ - a ≠ 0 := sub_ne_zero.mpr fun heq =>
      hx₀ (Set.mem_iUnion.mpr ⟨k, heq ▸ Finset.mem_coe.mpr ha⟩)
    simp [inv_mul_cancel₀ hne]
  rw [hfx₀, abs_one] at hfW
  exact lt_irrefl 1 hfW
