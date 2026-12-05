import OMAStatements.S_mo_264313

/-!
Disproof of MathOverflow 264313 (`OMA.S_mo_264313.main`): there is no bound `N₀(n, d)` on the
number of lines through a nonsingular point contained in `X ∩ H` and spanning `H`.

Counterexample for `n = 4`, `d = 2`, `k = ℚ`:
- `f = X 3 + X 0 * X 2 - X 1 ^ 2` (`totalDegree = 2`, smooth at `x = 0` since `∂f/∂X_3(0) = 1`),
- `W = ker (proj 3)` (`dim W = 3 < 4`),
- For any `N ≥ N₀` (replacing `N` by `max N₀ 3`), the lines through `0` along
  `v j = ![1, j, j^2, 0]` (`j : Fin N`) are pairwise distinct, lie in `X ∩ W`, and already span
  `W` using `j = 0, 1, 2`, while `![1, 0, 1, 0] ∈ W` gives `f(1, 0, 1, 0) = 1 ≠ 0`.
-/

open OMA.S_mo_264313 MvPolynomial

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_264313.main) := by
  intro hmain
  obtain ⟨N₀, hN₀⟩ := hmain 4 2
  let N : ℕ := max N₀ 3
  have hN_ge : N₀ ≤ N := le_max_left N₀ 3
  have hN_3 : 3 ≤ N := le_max_right N₀ 3
  let f : MvPolynomial (Fin 4) ℚ := X 3 + X 0 * X 2 - X 1 ^ 2
  have hf : f.totalDegree = 2 := by
    apply le_antisymm
    · refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
      · refine (totalDegree_add _ _).trans (max_le ?_ ?_)
        · exact (totalDegree_X (3 : Fin 4)).trans_le (by norm_num)
        · refine (totalDegree_mul _ _).trans ?_
          exact (add_le_add (totalDegree_X 0).le (totalDegree_X 2).le).trans (by norm_num)
      · exact (totalDegree_pow (X 1) 2).trans (by simp [totalDegree_X])
    · have hterm : f.coeff (Finsupp.single (1 : Fin 4) 2) ≠ 0 := by
        have hc3 : (X (3 : Fin 4) : MvPolynomial (Fin 4) ℚ).coeff (Finsupp.single 1 2) = 0 := by
          rw [coeff_X]
          split_ifs with h
          · have h1 := congrArg (fun d : Fin 4 →₀ ℕ => d 1) h
            simp at h1
          · rfl
        have hc02 : ((X (0 : Fin 4) : MvPolynomial (Fin 4) ℚ) * X 2).coeff (Finsupp.single 1 2) = 0 := by
          rw [show (X (0 : Fin 4) : MvPolynomial (Fin 4) ℚ) * X 2 =
              monomial (Finsupp.single 0 1 + Finsupp.single 2 1) 1 by
            simp [X, monomial_mul], coeff_monomial]
          split_ifs with h
          · have h1 := congrArg (fun d : Fin 4 →₀ ℕ => d 1) h
            simp at h1
          · rfl
        have hc1 : ((X (1 : Fin 4) : MvPolynomial (Fin 4) ℚ) ^ 2).coeff (Finsupp.single 1 2) = 1 := by
          rw [X_pow_eq_monomial, coeff_monomial, if_pos]
          ext i
          simp [Finsupp.single_apply]
        simp only [f, coeff_sub, coeff_add, hc3, hc02, hc1]
        norm_num
      have hdeg : (Finsupp.single (1 : Fin 4) 2).sum (fun _ e => e) ≤ f.totalDegree :=
        le_totalDegree (mem_support_iff.mpr hterm)
      simpa using hdeg
  let W : Submodule ℚ (Fin 4 → ℚ) := LinearMap.ker (LinearMap.proj 3 : (Fin 4 → ℚ) →ₗ[ℚ] ℚ)
  have hm : Module.finrank ℚ W < 4 := by
    have hW_ne_top : W ≠ ⊤ := by
      intro htop
      have hmem : Pi.single (3 : Fin 4) (1 : ℚ) ∈ W := htop ▸ Submodule.mem_top
      simp [W] at hmem
    calc
      Module.finrank ℚ W < Module.finrank ℚ (Fin 4 → ℚ) :=
        Submodule.finrank_lt hW_ne_top
      _ = 4 := by simp
  have hx_zero : eval (0 : Fin 4 → ℚ) f = 0 := by
    simp [f]
  have hx_smooth : ∃ i : Fin 4, eval (0 : Fin 4 → ℚ) (pderiv i f) ≠ 0 := by
    refine ⟨3, ?_⟩
    simp [f, pderiv_X]
  let v : Fin N → (Fin 4 → ℚ) := fun j => ![1, (j : ℚ), (j : ℚ) ^ 2, 0]
  have hv_ne : ∀ j, v j ≠ 0 := by
    intro j hj
    have h0 := congrArg (fun g : Fin 4 → ℚ => g 0) hj
    simp [v] at h0
  have hv_distinct : ∀ i j, i ≠ j → ∀ c : ℚ, v i ≠ c • v j := by
    intro i j hij c h
    have h0 := congrArg (fun g : Fin 4 → ℚ => g 0) h
    have h1 := congrArg (fun g : Fin 4 → ℚ => g 1) h
    simp [v] at h0 h1
    rw [← h0, one_mul] at h1
    exact hij (Fin.ext (Nat.cast_injective h1))
  have hv_mem : ∀ j (t : ℚ), t • v j ∈ W ∧ eval (0 + t • v j) f = 0 := by
    intro j t
    refine ⟨?_, ?_⟩
    · simp [W, v]
    · simp [f, v]
      ring
  have hv_span : Submodule.span ℚ (Set.range v) = W := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      simp [W, v]
    · intro w hw
      have hw3 : w 3 = 0 := hw
      let j0 : Fin N := ⟨0, lt_of_lt_of_le (by decide) hN_3⟩
      let j1 : Fin N := ⟨1, lt_of_lt_of_le (by decide) hN_3⟩
      let j2 : Fin N := ⟨2, lt_of_lt_of_le (by decide) hN_3⟩
      let a : ℚ := w 0 - w 1 + (w 2 - w 1) / 2
      let b : ℚ := 2 * w 1 - w 2
      let c : ℚ := (w 2 - w 1) / 2
      have hw_eq : w = a • v j0 + b • v j1 + c • v j2 := by
        ext i
        fin_cases i <;> simp [v, j0, j1, j2, a, b, c, hw3] <;> ring
      rw [hw_eq]
      refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
      · exact Submodule.smul_mem _ a (Submodule.subset_span ⟨j0, rfl⟩)
      · exact Submodule.smul_mem _ b (Submodule.subset_span ⟨j1, rfl⟩)
      · exact Submodule.smul_mem _ c (Submodule.subset_span ⟨j2, rfl⟩)
  let w : Fin 4 → ℚ := ![1, 0, 1, 0]
  have hw : w ∈ W := by
    simp [W, w]
  have hbad := hN₀ N hN_ge ℚ f hf W hm 0 hx_zero hx_smooth v hv_ne hv_distinct hv_mem hv_span w hw
  simp [f, w] at hbad
