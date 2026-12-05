import OMAStatements.S_mo_396525
import Mathlib

theorem OMA.B396525.finrank_le (m : ℕ) (V : Submodule ℝ (Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ))
    (hV : ∀ A ∈ V, (∀ i, ∑ j, A i j = 0) ∧ ∀ j, ∑ i, A i j = 0) :
    Module.finrank ℝ V ≤ m * m := by
  let f : V →ₗ[ℝ] Matrix (Fin m) (Fin m) ℝ :=
    { toFun := fun A => (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ).submatrix Fin.castSucc Fin.castSucc
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hf : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro A hA
    have hA' : ∀ i j : Fin m, (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) i.castSucc j.castSucc = 0 :=
      fun i j => by
        have := congrFun (congrFun hA i) j
        exact this
    obtain ⟨hr, hc⟩ := hV A A.2
    have hcol : ∀ i : Fin m, (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) i.castSucc (Fin.last m) = 0 := by
      intro i
      have := hr i.castSucc
      rw [Fin.sum_univ_castSucc] at this
      simpa [hA'] using this
    have hrow : ∀ j : Fin m, (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (Fin.last m) j.castSucc = 0 := by
      intro j
      have := hc j.castSucc
      rw [Fin.sum_univ_castSucc] at this
      simpa [hA'] using this
    have hll : (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (Fin.last m) (Fin.last m) = 0 := by
      have := hr (Fin.last m)
      rw [Fin.sum_univ_castSucc] at this
      simpa [hrow] using this
    apply Subtype.ext
    funext i j
    refine Fin.lastCases ?_ (fun i => ?_) i <;> refine Fin.lastCases ?_ (fun j => ?_) j <;>
      simp [hA', hcol, hrow, hll]
  have := LinearMap.finrank_le_finrank_of_injective hf
  simpa [Module.finrank_matrix] using this

theorem OMA.solution : type_of% @OMA.S_mo_396525.main := by
  intro n M h0 hr hc
  have hM : M ∈ doublyStochastic ℝ (Fin n) := mem_doublyStochastic_iff_sum.mpr ⟨h0, hr, hc⟩
  rw [← SetLike.mem_coe, doublyStochastic_eq_convexHull_permMatrix] at hM
  obtain ⟨ι, _, z, w, hz, hai, hw, hw1, hwz⟩ := eq_pos_convex_span_of_mem_convexHull hM
  have hσ : ∀ i, ∃ σ : Equiv.Perm (Fin n), σ.permMatrix ℝ = z i := fun i => hz ⟨i, rfl⟩
  choose σ hσ using hσ
  have hcard := hai.card_le_finrank_succ
  have hds : ∀ i, z i ∈ doublyStochastic ℝ (Fin n) := fun i => hσ i ▸ permMatrix_mem_doublyStochastic
  have hV : ∀ A ∈ vectorSpan ℝ (Set.range z), (∀ i, ∑ j, A i j = 0) ∧ ∀ j, ∑ i, A i j = 0 := by
    intro A hA
    rw [vectorSpan_def] at hA
    induction hA using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨a, ⟨i, rfl⟩, b, ⟨j, rfl⟩, rfl⟩ := hx
      refine ⟨fun r => ?_, fun c => ?_⟩
      · simp only [vsub_eq_sub, Matrix.sub_apply, Finset.sum_sub_distrib,
          sum_row_of_mem_doublyStochastic (hds i), sum_row_of_mem_doublyStochastic (hds j), sub_self]
      · simp only [vsub_eq_sub, Matrix.sub_apply, Finset.sum_sub_distrib,
          sum_col_of_mem_doublyStochastic (hds i), sum_col_of_mem_doublyStochastic (hds j), sub_self]
    | zero => simp
    | add x y _ _ hx hy =>
      exact ⟨fun r => by simp [Finset.sum_add_distrib, hx.1 r, hy.1 r],
        fun c => by simp [Finset.sum_add_distrib, hx.2 c, hy.2 c]⟩
    | smul a x _ hx =>
      exact ⟨fun r => by simp [← Finset.mul_sum, hx.1 r], fun c => by simp [← Finset.mul_sum, hx.2 c]⟩
  have hdim : (Fintype.card ι : ℤ) ≤ ((n : ℤ) - 1) ^ 2 + 1 := by
    rcases n with _ | m
    · have h1 : Module.finrank ℝ (vectorSpan ℝ (Set.range z)) ≤ 0 :=
        (Submodule.finrank_le _).trans (by simp [Module.finrank_matrix])
      have h2 : Fintype.card ι ≤ 1 := by omega
      have h3 : (Fintype.card ι : ℤ) ≤ 1 := by exact_mod_cast h2
      norm_num
      linarith
    · have h1 := OMA.B396525.finrank_le m _ hV
      have h2 : Fintype.card ι ≤ m * m + 1 := by omega
      have h3 : (Fintype.card ι : ℤ) ≤ (m : ℤ) * m + 1 := by exact_mod_cast h2
      push_cast
      nlinarith
  refine ⟨Fintype.card ι, fun k => w ((Fintype.equivFin ι).symm k),
    fun k => σ ((Fintype.equivFin ι).symm k), hdim, fun k => (hw _).le, ?_, ?_⟩
  · exact (Equiv.sum_comp (Fintype.equivFin ι).symm (fun i => w i)).trans hw1
  · refine (Equiv.sum_comp (Fintype.equivFin ι).symm (fun i => w i • (σ i).permMatrix ℝ)).trans ?_
    simp only [hσ]
    exact hwz
