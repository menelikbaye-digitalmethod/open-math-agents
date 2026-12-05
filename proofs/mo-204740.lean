import OMAStatements.S_mo_204740

open Filter Submodule
open scoped ENNReal Topology

namespace Mo204740

abbrev S := lp (fun _ : ℕ => ℝ) 2
abbrev H := WithLp 2 (S × S)

noncomputable def w : S :=
  ⟨fun i => (2⁻¹ : ℝ) ^ i, (memℓp_gen <| by
    simpa [abs_of_nonneg] using summable_geometric_two).of_exponent_ge one_le_two⟩

noncomputable def cf (i : ℕ) : H →L[ℝ] ℝ :=
  let c := lp.evalCLM ℝ (fun _ : ℕ => ℝ) 2 i
  c.comp (WithLp.sndL 2 ℝ S S) - w i • c.comp (WithLp.fstL 2 ℝ S S)

noncomputable def A : Submodule ℝ H := (WithLp.sndL 2 ℝ S S).toLinearMap.ker
noncomputable def B : Submodule ℝ H := ⨅ i, (cf i).toLinearMap.ker
noncomputable def vert : S →L[ℝ] H :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ S S).symm.toContinuousLinearMap.comp (.inr ℝ S S)

end Mo204740

open Mo204740 in
theorem OMA.solution : type_of% @OMA.S_mo_204740.main := by
  intro claim
  let K : Fin 2 → Submodule ℝ H := ![Aᗮ, Bᗮ]
  have h := claim H 2 K fun i => by fin_cases i <;> exact Submodule.isClosed_orthogonal _
  have hA : Aᗮᗮ = A := A.orthogonal_orthogonal_eq_closure.trans
    (WithLp.sndL 2 ℝ S S).isClosed_ker.submodule_topologicalClosure_eq
  have hBc : IsClosed (B : Set H) := by
    rw [B, Submodule.coe_iInf]
    exact isClosed_iInter fun i => (cf i).isClosed_ker
  have hB : Bᗮᗮ = B := B.orthogonal_orthogonal_eq_closure.trans hBc.submodule_topologicalClosure_eq
  have heq : (⨆ i, (K i)ᗮ) = A ⊔ B := le_antisymm
    (iSup_le fun i => by fin_cases i <;> simp [K, hA, hB, le_sup_left, le_sup_right])
    (sup_le (hA ▸ le_iSup (fun i => (K i)ᗮ) 0) (hB ▸ le_iSup (fun i => (K i)ᗮ) 1))
  have hcl : IsClosed ((A ⊔ B : Submodule ℝ H) : Set H) :=
    heq ▸ h ▸ (⨅ i, K i).isClosed_orthogonal
  have hin (i : ℕ) : vert (lp.single 2 i (w i)) ∈ A ⊔ B := by
    let x : S := lp.single 2 i 1
    let y : S := lp.single 2 i (w i)
    refine mem_sup.mpr ⟨WithLp.toLp 2 (-x, 0), rfl, WithLp.toLp 2 (x, y),
      (mem_iInf _).mpr fun j => ?_, ?_⟩
    · change y j - w j * x j = 0
      by_cases hj : j = i <;> simp [x, y, hj, Pi.single_eq_of_ne]
    · apply (WithLp.equiv 2 (S × S)).injective
      change (-x + x, 0 + y) = (0, y); simp
  have hmem : vert w ∈ A ⊔ B := hcl.mem_of_tendsto
    (vert.hasSum (lp.hasSum_single (by norm_num) w))
    (Eventually.of_forall fun _ => (A ⊔ B).sum_mem fun i _ => hin i)
  obtain ⟨x, hx, y, hy, hxy⟩ := mem_sup.mp hmem
  have hys : y.snd = w := by
    have := congrArg WithLp.snd hxy
    change x.snd + y.snd = w at this
    simpa [show x.snd = 0 from hx] using this
  have hf (i : ℕ) : y.fst i = 1 := by
    have hi := (mem_iInf _).mp hy i
    change y.snd i - w i * y.fst i = 0 at hi
    rw [hys, sub_eq_zero] at hi
    have hw : w i ≠ 0 := show (2⁻¹ : ℝ) ^ i ≠ 0 by positivity
    exact mul_left_cancel₀ hw (by simpa using hi.symm)
  have hsum : Summable fun _ : ℕ => (1 : ℝ) := by
    simpa [hf] using (lp.memℓp y.fst).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hsum.tendsto_atTop_zero)
