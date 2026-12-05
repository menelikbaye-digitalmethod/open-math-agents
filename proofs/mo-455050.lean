import OMAStatements.S_mo_455050

open OMA.S_mo_455050

private noncomputable def coefficientKernel (V : Submodule ℂ Series) (N : ℕ) : Submodule ℂ V :=
  ⨅ i : Fin (N + 1), LinearMap.ker ((PowerSeries.coeff (i : ℕ)).comp V.subtype)

private lemma mem_coefficientKernel {V : Submodule ℂ Series} {N : ℕ} (x : V) :
    x ∈ coefficientKernel V N ↔ ∀ i ≤ N, PowerSeries.coeff i (x : Series) = 0 := by
  simp only [coefficientKernel, Submodule.mem_iInf, LinearMap.mem_ker,
    LinearMap.comp_apply, Submodule.subtype_apply]
  constructor
  · intro h i hi
    exact h ⟨i, Nat.lt_succ_of_le hi⟩
  · intro h i
    exact h i (Nat.le_of_lt_succ i.isLt)

private lemma finite_order_bound (V : Submodule ℂ Series) [Module.Finite ℂ V] :
    ∃ N : ℕ, ∀ x : V, (x : Series) ≠ 0 → ∃ i ≤ N, PowerSeries.coeff i (x : Series) ≠ 0 := by
  classical
  let dim (N : ℕ) := Module.finrank ℂ (coefficientKernel V N)
  have hdim : ∃ d : ℕ, ∃ N : ℕ, dim N = d := ⟨dim 0, 0, rfl⟩
  obtain ⟨N, hN⟩ := Nat.find_spec hdim
  have hmin (r : ℕ) : dim N ≤ dim r := by
    rw [hN]
    exact Nat.find_min' hdim ⟨r, rfl⟩
  have hstable (r : ℕ) (hr : N ≤ r) : coefficientKernel V r = coefficientKernel V N := by
    apply Submodule.eq_of_le_of_finrank_le
    · intro x hx
      rw [mem_coefficientKernel] at hx ⊢
      exact fun i hi => hx i (hi.trans hr)
    · exact hmin r
  refine ⟨N, ?_⟩
  intro x hx
  by_contra! h
  have hm : x ∈ coefficientKernel V N := (mem_coefficientKernel x).mpr h
  apply hx
  apply PowerSeries.ext
  intro j
  have hm' : x ∈ coefficientKernel V (max N j) := by
    rwa [hstable _ (le_max_left N j)]
  simpa only [map_zero] using (mem_coefficientKernel x).mp hm' j (le_max_right N j)

theorem OMA.solution : type_of% @OMA.S_mo_455050.main := by
  intro n v _ p
  let G (ij : Fin n × Fin (p + 1)) : Series := (PowerSeries.X : Series) ^ (ij.2 : ℕ) * v ij.1
  let V := Submodule.span ℂ (Set.range G)
  let : Module.Finite ℂ V := Module.Finite.span_of_finite ℂ (Set.finite_range G)
  obtain ⟨N, hN⟩ := finite_order_bound V
  refine ⟨N, ?_⟩
  intro c hc
  have hmem : linearCombination v c ∈ V := by
    apply Submodule.sum_mem
    intro i _
    apply Submodule.sum_mem
    intro j _
    exact V.smul_mem _ (Submodule.subset_span ⟨(i, j), rfl⟩)
  exact hN ⟨linearCombination v c, hmem⟩ hc
