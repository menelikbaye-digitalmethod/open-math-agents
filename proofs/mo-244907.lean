import OMAStatements.S_mo_244907
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_244907.main := by
  refine ⟨?_, ?_⟩
  · intro n ι v α hn hα htop
    obtain ⟨c, hc⟩ : ∃ c : ℝ, ∀ i, α i = c := by
      by_cases h : Nonempty ι
      · obtain ⟨i₀⟩ := h
        exact ⟨α i₀, fun i => hα _ _⟩
      · exact ⟨0, fun i => (h ⟨i⟩).elim⟩
    have hle : Submodule.span ℝ (Set.range fun i => (v i, α i • v i)) ≤
        LinearMap.ker (LinearMap.snd ℝ (Fin n → ℝ) (Fin n → ℝ)
          - c • LinearMap.fst ℝ (Fin n → ℝ) (Fin n → ℝ)) := by
      rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      simp [hc i]
    rw [htop] at hle
    have h1 := hle (Submodule.mem_top :
      ((0 : Fin n → ℝ), (fun _ => 1 : Fin n → ℝ)) ∈ ⊤)
    rw [LinearMap.mem_ker] at h1
    have h2 := congrFun h1 ⟨0, hn⟩
    simp at h2
  · intro n ι v α a b hab ha hb
    have key : ∀ t : ℝ, Submodule.span ℝ (v '' {i | α i = t}) = ⊤ →
        ∀ x, (x, t • x) ∈ Submodule.span ℝ (Set.range fun i => (v i, α i • v i)) := by
      intro t ht x
      have hle : Submodule.span ℝ (v '' {i | α i = t}) ≤
          (Submodule.span ℝ (Set.range fun i => (v i, α i • v i))).comap
            (LinearMap.prod LinearMap.id (t • LinearMap.id)) := by
        rw [Submodule.span_le]
        rintro _ ⟨i, hi, rfl⟩
        have hi' : α i = t := hi
        show (v i, t • v i) ∈ Submodule.span ℝ (Set.range fun i => (v i, α i • v i))
        rw [← hi']
        exact Submodule.subset_span ⟨i, rfl⟩
      rw [ht] at hle
      exact hle Submodule.mem_top
    have h0 : ∀ y, ((0 : Fin n → ℝ), y) ∈
        Submodule.span ℝ (Set.range fun i => (v i, α i • v i)) := by
      intro y
      have h := Submodule.sub_mem _ (key a ha ((a - b)⁻¹ • y)) (key b hb ((a - b)⁻¹ • y))
      have e : ((a - b)⁻¹ • y, a • (a - b)⁻¹ • y) - ((a - b)⁻¹ • y, b • (a - b)⁻¹ • y)
          = ((0 : Fin n → ℝ), y) := by
        rw [Prod.mk_sub_mk, sub_self, ← sub_smul, smul_inv_smul₀ (sub_ne_zero.mpr hab)]
      rwa [e] at h
    rw [eq_top_iff]
    rintro ⟨x, y⟩ -
    have h := Submodule.add_mem _ (key a ha x) (h0 (y - a • x))
    simpa using h
