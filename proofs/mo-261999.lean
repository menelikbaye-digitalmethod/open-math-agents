import OMAStatements.S_mo_261999

open Filter InnerProductSpace ContinuousLinearMap
open scoped BigOperators ENNReal Topology

namespace OMA.Mo261999Proof

open OMA.S_mo_261999

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [CompleteSpace H]

private noncomputable def truncation (e : HilbertBasis ℕ 𝕜 H) (N : ℕ) : H →L[𝕜] H :=
  ∑ i ∈ Finset.range (N + 1), rankOne 𝕜 (e i) (e i)

omit [CompleteSpace H] in
private lemma truncation_apply (e : HilbertBasis ℕ 𝕜 H) (N : ℕ) (x : H) :
    truncation e N x = ∑ i ∈ Finset.range (N + 1), inner 𝕜 (e i) x • e i := by
  simp [truncation]

private lemma truncation_adjoint (e : HilbertBasis ℕ 𝕜 H) (N : ℕ) :
    (truncation e N).adjoint = truncation e N := by
  simp [truncation, map_sum]

omit [CompleteSpace H] in
private lemma truncation_contractions (e : HilbertBasis ℕ 𝕜 H) (N : ℕ) (x : H) :
    ‖truncation e N x‖ ≤ ‖x‖ ∧ ‖x - truncation e N x‖ ≤ ‖x‖ := by
  have horth : inner 𝕜 (truncation e N x) (x - truncation e N x) = 0 := by
    calc
      _ = ∑ i ∈ Finset.range (N + 1),
          inner 𝕜 (inner 𝕜 (e i) x • e i) (x - truncation e N x) := by
        rw [← sum_inner, ← truncation_apply]
      _ = 0 := by
        refine Finset.sum_eq_zero fun i hi => ?_
        have hcoeff : inner 𝕜 (e i) (truncation e N x) = inner 𝕜 (e i) x := by
          rw [truncation_apply]
          exact e.orthonormal.inner_right_sum (fun j => inner 𝕜 (e j) x) hi
        rw [inner_smul_left, inner_sub_right, hcoeff, sub_self, mul_zero]
  have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth
  rw [show truncation e N x + (x - truncation e N x) = x by abel] at h
  constructor
  · exact nonneg_le_nonneg_of_sq_le_sq (norm_nonneg _) (by
      linarith [mul_self_nonneg ‖x - truncation e N x‖])
  · exact nonneg_le_nonneg_of_sq_le_sq (norm_nonneg _) (by
      linarith [mul_self_nonneg ‖truncation e N x‖])

omit [CompleteSpace H] in
private lemma tendsto_truncation (e : HilbertBasis ℕ 𝕜 H) (x : H) :
    Tendsto (fun N => truncation e N x) atTop (𝓝 x) := by
  simpa only [Function.comp_def, truncation_apply, e.repr_apply_apply] using
    (e.hasSum_repr x).tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)

omit [CompleteSpace H] in
private lemma compression_eq (e : HilbertBasis ℕ 𝕜 H) (K : H →L[𝕜] H) (N : ℕ) :
    truncation e N * K * truncation e N = matrixPartialSum e K N := by
  classical
  simp only [truncation, matrixPartialSum]
  rw [Finset.sum_mul, Finset.sum_mul]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ext x
  simp [smul_smul, mul_comm]

omit [CompleteSpace H] in
private lemma traceNorm_le_series {ι : Type*} (index : ℕ ≃ ι) {u v : ι → H}
    {K : H →L[𝕜] H} (hs : Summable (fun j => ‖u j‖ * ‖v j‖))
    (hK : HasSum (fun j => rankOne 𝕜 (u j) (v j)) K) :
    traceNorm K ≤ ENNReal.ofReal (∑' j, ‖u j‖ * ‖v j‖) := by
  let weight (j : ι) : ℝ := ‖u j‖ * ‖v j‖
  let term (j : ι) : H →L[𝕜] H := rankOne 𝕜 (u j) (v j)
  have hw : Summable (weight ∘ index) := index.summable_iff.mpr hs
  have ht : HasSum (term ∘ index) K := index.hasSum_iff.mpr hK
  unfold traceNorm
  exact sInf_le ⟨u ∘ index, v ∘ index, hw, ht,
    congrArg ENNReal.ofReal (index.tsum_eq weight).symm⟩

/-- Splitting the error of compressing each rank-one term gives two series. -/
private lemma compression_error_hasSum {K P : H →L[𝕜] H} (hP : P.adjoint = P) {u v : ℕ → H}
    (hK : HasSum (fun j => rankOne 𝕜 (u j) (v j)) K) :
    HasSum
      (Sum.elim
        (fun j => rankOne 𝕜 (u j - P (u j)) (v j))
        (fun j => rankOne 𝕜 (P (u j)) (v j - P (v j))))
      (K - P * K * P) := by
  let Q : H →L[𝕜] H := ContinuousLinearMap.id 𝕜 H - P
  have hQ : Q.adjoint = Q := by
    simp [Q, map_sub, hP, adjoint_id]
  have hLeft : HasSum (fun j => rankOne 𝕜 (u j - P (u j)) (v j)) (Q * K) := by
    simpa [compL_apply, comp_rankOne, Q, ContinuousLinearMap.mul_def] using
      hK.mapL (compL 𝕜 H H H Q)
  have hRight : HasSum (fun j => rankOne 𝕜 (P (u j)) (v j - P (v j))) (P * K * Q) := by
    have h := (hK.mapL (compL 𝕜 H H H P)).mapL ((compL 𝕜 H H H).flip Q)
    simpa [compL_apply, comp_rankOne, rankOne_comp, hQ,
      show ∀ x, Q x = x - P x from fun _ => rfl, ContinuousLinearMap.mul_def] using h
  have hs : HasSum (Sum.elim
      (fun j => rankOne 𝕜 (u j - P (u j)) (v j))
      (fun j => rankOne 𝕜 (P (u j)) (v j - P (v j)))) (Q * K + P * K * Q) :=
    HasSum.sum hLeft hRight
  convert hs using 1
  change K - P * K * P = (1 - P) * K + P * K * (1 - P)
  noncomm_ring

end OMA.Mo261999Proof

open OMA.Mo261999Proof OMA.S_mo_261999 in
theorem OMA.solution : type_of% @OMA.S_mo_261999.main := by
  intro 𝕜 H _ _ _ _ e K hK
  obtain ⟨_, ⟨u, v, hcost, hseries, _⟩, _⟩ := sInf_lt_iff.mp hK
  let P := truncation e
  let a (N : ℕ) : ℕ ⊕ ℕ → H := Sum.elim (fun j => u j - P N (u j)) (fun j => P N (u j))
  let b (N : ℕ) : ℕ ⊕ ℕ → H := Sum.elim v (fun j => v j - P N (v j))
  let cost (N : ℕ) (j : ℕ ⊕ ℕ) := ‖a N j‖ * ‖b N j‖
  let bound : ℕ ⊕ ℕ → ℝ := Sum.elim (fun j => ‖u j‖ * ‖v j‖) (fun j => ‖u j‖ * ‖v j‖)
  have hbound : Summable bound := Summable.sum bound hcost hcost
  have hle (N : ℕ) (j : ℕ ⊕ ℕ) : ‖cost N j‖ ≤ bound j := by
    cases j with
    | inl j =>
      change ‖‖u j - P N (u j)‖ * ‖v j‖‖ ≤ ‖u j‖ * ‖v j‖
      rw [Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_right (truncation_contractions e N (u j)).2 (norm_nonneg _)
    | inr j =>
      change ‖‖P N (u j)‖ * ‖v j - P N (v j)‖‖ ≤ ‖u j‖ * ‖v j‖
      rw [Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul (truncation_contractions e N (u j)).1
        (truncation_contractions e N (v j)).2 (norm_nonneg _) (norm_nonneg _)
  have hlim (j : ℕ ⊕ ℕ) : Tendsto (fun N => cost N j) atTop (𝓝 0) := by
    have residual (x : H) : Tendsto (fun N => ‖x - P N x‖) atTop (𝓝 0) := by
      have hconstant : Tendsto (fun _ : ℕ => x) atTop (𝓝 x) := tendsto_const_nhds
      simpa using (hconstant.sub (tendsto_truncation e x)).norm
    cases j with
    | inl j =>
      simpa [cost, a, b] using (residual (u j)).mul_const ‖v j‖
    | inr j =>
      simpa [cost, a, b] using (tendsto_truncation e (u j)).norm.mul (residual (v j))
  have hcostLim : Tendsto (fun N => ∑' j, cost N j) atTop (𝓝 0) := by
    simpa only [tsum_zero] using
      tendsto_tsum_of_dominated_convergence hbound hlim (Eventually.of_forall hle)
  have hupper (N : ℕ) :
      traceNorm (K - matrixPartialSum e K N) ≤ ENNReal.ofReal (∑' j, cost N j) := by
    rw [← compression_eq e K N]
    have hs : Summable (cost N) := hbound.of_norm_bounded (hle N)
    have hsum : HasSum (fun j => rankOne 𝕜 (a N j) (b N j)) (K - P N * K * P N) := by
      convert compression_error_hasSum (truncation_adjoint e N) hseries using 1
      funext j
      cases j <;> rfl
    exact traceNorm_le_series Equiv.natSumNatEquivNat.symm hs hsum
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa only [Function.comp_def, ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto 0).comp hcostLim)
    (fun _ => zero_le) hupper
