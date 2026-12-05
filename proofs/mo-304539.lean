import OMAStatements.S_mo_304539

open Finset

theorem OMA.solution : type_of% @OMA.S_mo_304539.main := by
  classical
  intro G V _ _ _ _ _ ρ irr
  cases subsingleton_or_nontrivial V with
  | inl hs =>
    exact ⟨0,le_rfl,fun B ε _ _ => ⟨0,by simp [Subsingleton.elim B 0]⟩⟩
  | inr hn =>
    let r : ℝ := Fintype.card G
    have hr : 0 < r := by dsimp [r]; exact_mod_cast (Fintype.card_pos : 0 < Fintype.card G)
    let C := ∑ g : G, ‖ρ g⁻¹‖
    have hc : 0 ≤ C := Finset.sum_nonneg fun _ _ => norm_nonneg _
    refine ⟨C/r,by positivity,?_⟩
    intro B ε hε hB
    let F (g : G) := ρ g⁻¹ * B * ρ g
    let D := ∑ g, F g
    have comm (k : G) : D * ρ k = ρ k * D := by
      unfold D
      rw [Finset.sum_mul,Finset.mul_sum]
      apply Fintype.sum_equiv (Equiv.mulRight k)
      intro g
      change (ρ g⁻¹ * B * ρ g)*ρ k = ρ k * (ρ (g*k)⁻¹ * B * ρ (g*k))
      rw [mul_inv_rev,map_mul,map_mul]
      have hk : ρ k*ρ k⁻¹ = 1 := by rw [← map_mul]; simp
      simp only [← mul_assoc,hk,one_mul]
    obtain ⟨z,hz⟩ := Module.End.exists_eigenvalue D.toLinearMap
    have hinv (g v) (hv : v ∈ Module.End.eigenspace D.toLinearMap z) : ρ g v ∈ Module.End.eigenspace D.toLinearMap z := by
      rw [Module.End.mem_eigenspace_iff] at hv ⊢
      have h := congrArg (fun A : V →L[ℂ] V => A v) (comm g)
      change D (ρ g v) = ρ g (D v) at h
      change D v = z • v at hv
      exact h.trans (by rw [hv,map_smul])
    have htop := (irr _ hinv).resolve_left (Module.End.hasEigenvalue_iff.mp hz)
    have hscalar : D = z • 1 := by
      ext v
      apply Module.End.mem_eigenspace_iff.mp
      rw [htop]; trivial
    let N : ℂ := Fintype.card G
    have hN : N ≠ 0 := by dsimp [N]; exact_mod_cast Fintype.card_ne_zero
    have eq : N • (B - (z/N) • (1 : V →L[ℂ] V)) =
        ∑ g, ρ g⁻¹ * (ρ g * B - B * ρ g) := by
      rw [smul_sub,smul_smul,mul_div_cancel₀ _ hN,← hscalar]
      have h (g : G) : ρ g⁻¹ * (ρ g * B - B * ρ g) = B - F g := by
        rw [mul_sub,← mul_assoc,← map_mul,inv_mul_cancel,map_one,one_mul]; simp [F,mul_assoc]
      simp_rw [h]
      simp [Finset.sum_sub_distrib,N,D,Nat.cast_smul_eq_nsmul,nsmul_eq_mul]
    have hbound : ‖N • (B - (z/N) • (1 : V →L[ℂ] V))‖ ≤ C * ε := by
      rw [eq,show C*ε = ∑ g : G, ‖ρ g⁻¹‖*ε by rw [← Finset.sum_mul]]
      apply (norm_sum_le _ _).trans (Finset.sum_le_sum (fun g _ => ?_))
      exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (by rw [norm_sub_rev]; exact hB g) (norm_nonneg _))
    have hnrm : ‖N‖ = r := by simp [N,r]
    rw [norm_smul,hnrm] at hbound
    refine ⟨z/N,?_⟩
    rw [div_mul_eq_mul_div,le_div_iff₀ hr]
    linarith

