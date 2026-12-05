import OMAStatements.S_mo_271918

open OMA.S_mo_271918

theorem OMA.solution : type_of% @OMA.S_mo_271918.main := by
  classical
  intro n k _ _ f
  rintro ⟨m,L,σ,rfl⟩
  have hchoose (x : Fin n → ℝ) : ∃ sel : Fin m → Fin k, x ∈ winnerCell n k m L sel := by
    have hex (i : Fin m) : ∃ j : Fin k, maxLinear n k (L i) x = L i j x := by
      obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup' (s := Finset.univ)
        Finset.univ_nonempty (fun j => L i j x)
      exact ⟨j,hj⟩
    choose sel hsel using hex
    refine ⟨sel, fun i j => ?_⟩
    rw [← hsel i]
    exact Finset.le_sup' (fun t => L i t x) (Finset.mem_univ j)
  have hmax (sel : Fin m → Fin k) (x : Fin n → ℝ)
      (hx : x ∈ winnerCell n k m L sel) (i : Fin m) :
      maxLinear n k (L i) x = L i (sel i) x :=
    le_antisymm (Finset.sup'_le _ _ fun j _ => hx i j)
      (Finset.le_sup' (fun t => L i t x) (Finset.mem_univ (sel i)))
  have hcone (sel : Fin m → Fin k) (x : Fin n → ℝ) (c : ℝ) (hc : 0 ≤ c)
      (hx : x ∈ winnerCell n k m L sel) : c • x ∈ winnerCell n k m L sel := by
    intro i j
    simp only [map_smul, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hx i j) hc
  have heval (sel : Fin m → Fin k) (x : Fin n → ℝ)
      (hx : x ∈ winnerCell n k m L sel) :
      signedSum n k m L σ x = selectedLinear n k m L σ sel x := by
    simp only [signedSum, selectedLinear, hmax sel x hx, LinearMap.sum_apply,
      LinearMap.smul_apply, smul_eq_mul]
  refine ⟨m,L,σ,hchoose,heval,hcone,?_,?_⟩
  · obtain ⟨sel, hs⟩ := hchoose 0
    rw [heval sel 0 hs, map_zero]
  · intro x c hc
    obtain ⟨sel, hs⟩ := hchoose x
    rw [heval sel _ (hcone sel x c hc hs), heval sel x hs, map_smul, smul_eq_mul]
