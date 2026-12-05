import OMAStatements.S_mo_238647
import Mathlib

/-!
Greedy construction: having orthonormal `e₀, …, e_{k-1}` with `eᵢ ∈ Vᵢ`, their span `W` has
dimension at most `k`, so `dim (V_k ⊓ Wᗮ) ≥ (k + 1) + (n - k) - n = 1`; a unit vector there is
`e_k`. The `n` resulting orthonormal vectors form an orthonormal basis.
-/

open Module

namespace OMA.P_mo_238647

theorem step {n : ℕ} (V : Fin n → Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (hV : ∀ i, i.val + 1 ≤ finrank ℝ (V i)) :
    ∀ k (hk : k ≤ n), ∃ f : Fin k → EuclideanSpace ℝ (Fin n),
      Orthonormal ℝ f ∧ ∀ i : Fin k, f i ∈ V ⟨i.val, by omega⟩ := by
  intro k
  induction k with
  | zero =>
    intro _
    exact ⟨fun i => Fin.elim0 i, ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩,
      fun i => Fin.elim0 i⟩
  | succ k ih =>
    intro hk
    obtain ⟨f, hf, hfV⟩ := ih (by omega)
    set W := Submodule.span ℝ (Set.range f)
    set Vk := V ⟨k, by omega⟩
    have hW : finrank ℝ W ≤ k := by
      have := finrank_range_le_card (R := ℝ) f
      simpa [Set.finrank] using this
    have hWo := Submodule.finrank_add_finrank_orthogonal W
    have hVk : k + 1 ≤ finrank ℝ Vk := hV ⟨k, by omega⟩
    have hsup := Submodule.finrank_sup_add_finrank_inf_eq Vk Wᗮ
    have hle : finrank ℝ ↥(Vk ⊔ Wᗮ) ≤ n := by
      have := Submodule.finrank_le (Vk ⊔ Wᗮ)
      simpa using this
    have hpos : 0 < finrank ℝ ↥(Vk ⊓ Wᗮ) := by
      simp only [finrank_euclideanSpace_fin] at hWo
      omega
    obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (Submodule.one_le_finrank_iff.1 hpos)
    have hv1 := (Submodule.mem_inf.1 hv).1
    have hv2 := (Submodule.mem_inf.1 hv).2
    set u := (‖v‖⁻¹ : ℝ) • v with hu
    have hu1 : ‖u‖ = 1 := norm_smul_inv_norm hv0
    have huW : ∀ i, inner ℝ (f i) u = 0 := fun i =>
      Submodule.inner_right_of_mem_orthogonal (K := W) (Submodule.subset_span (Set.mem_range_self i))
        (Wᗮ.smul_mem _ hv2)
    refine ⟨Fin.snoc f u, ?_, ?_⟩
    · rw [orthonormal_iff_ite]
      have hf' := orthonormal_iff_ite.1 hf
      intro i j
      refine Fin.lastCases ?_ (fun i' => ?_) i <;> refine Fin.lastCases ?_ (fun j' => ?_) j
      · simp only [Fin.snoc_last, real_inner_self_eq_norm_sq, hu1, if_pos rfl]; norm_num
      · rw [Fin.snoc_last, Fin.snoc_castSucc, real_inner_comm, huW,
          if_neg (Fin.castSucc_ne_last j').symm]
      · rw [Fin.snoc_last, Fin.snoc_castSucc, huW, if_neg (Fin.castSucc_ne_last i')]
      · rw [Fin.snoc_castSucc, Fin.snoc_castSucc, hf' i' j']
        simp only [Fin.castSucc_inj]
    · intro i
      refine Fin.lastCases ?_ (fun i' => ?_) i
      · rw [Fin.snoc_last]
        exact Vk.smul_mem _ hv1
      · rw [Fin.snoc_castSucc]
        exact hfV i'

theorem final : ∀ n : ℕ, 0 < n →
    ∀ V : Fin n → Submodule ℝ (EuclideanSpace ℝ (Fin n)),
      (∀ i, i.val + 1 ≤ Module.finrank ℝ (V i)) →
      ∃ e : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)), ∀ i, e i ∈ V i := by
  intro n _ V hV
  obtain ⟨f, hf, hfV⟩ := step V hV n le_rfl
  have hspan : ⊤ ≤ Submodule.span ℝ (Set.range f) := by
    rw [hf.linearIndependent.span_eq_top_of_card_eq_finrank' (by simp)]
  refine ⟨OrthonormalBasis.mk hf hspan, fun i => ?_⟩
  rw [OrthonormalBasis.coe_mk]
  exact hfV i

end OMA.P_mo_238647

theorem OMA.solution : type_of% @OMA.S_mo_238647.main :=
  OMA.P_mo_238647.final
