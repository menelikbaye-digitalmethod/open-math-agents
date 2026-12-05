import OMAStatements.S_arxiv_1810_11235

open OMA.S_arxiv_1810_11235
open Set Filter
open scoped Topology

private theorem residualTest_pos (a b : Coefficients) (u t v : ℝ)
    (ht : t ^ 2 < 1) (h : 0 < schurNumerator a b u t v) :
    0 < residualTest a b t := by
  let q := 1 - t ^ 2
  let c := a 3 - t
  let w := offDiagonal a u t v
  let x := u - b 1 / 2
  let y := v - b 3 / 2
  have hq : 0 < q := sub_pos.mpr ht
  have hd : 0 < q + a 1 ^ 2 + c ^ 2 := by positivity
  have identity :
      q * residualTest a b t =
        (q + a 1 ^ 2 + c ^ 2) * schurNumerator a b u t v +
        q * (a 1 * y - c * x) ^ 2 +
        (q * x + a 1 * w) ^ 2 + (q * y + c * w) ^ 2 := by
    dsimp [q, c, w, x, y, residualTest, schurNumerator, offDiagonal]
    ring
  have hprod : 0 < q * residualTest a b t := by
    rw [identity]
    positivity
  by_contra! hneg
  exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos hq.le hneg)) hprod

private theorem positiveResidual (a b : Coefficients) (h : hasDefiniteMember a b) :
    0 < indefiniteDiscriminant a b ∨ 0 < residualTest a b (-1) ∨ 0 < residualTest a b 1 := by
  obtain ⟨u, t, v, ht, h⟩ := h
  have hp := residualTest_pos a b u t v ht h
  have hlo : 0 ≤ 1 - t := by nlinarith
  have hhi : 0 ≤ 1 + t := by nlinarith
  have hq : 0 ≤ 1 - t ^ 2 := sub_nonneg.mpr ht.le
  have identity : residualTest a b t =
      (1 - t) / 2 * residualTest a b (-1) + (1 + t) / 2 * residualTest a b 1 +
      (1 - t ^ 2) * (indefiniteDiscriminant a b / 4) := by
    unfold residualTest indefiniteDiscriminant
    ring
  by_contra! hn
  obtain ⟨hD, hL, hR⟩ := hn
  have hL' := mul_nonpos_of_nonneg_of_nonpos (div_nonneg hlo (by norm_num : (0 : ℝ) ≤ 2)) hL
  have hR' := mul_nonpos_of_nonneg_of_nonpos (div_nonneg hhi (by norm_num : (0 : ℝ) ≤ 2)) hR
  have hD' := mul_nonpos_of_nonneg_of_nonpos hq (div_nonpos_of_nonpos_of_nonneg hD (by norm_num : (0 : ℝ) ≤ 4))
  linarith

theorem OMA.solution : type_of% @OMA.S_arxiv_1810_11235.main := by
  intro a b h
  obtain ⟨u, t, v, ht, hv⟩ := h
  let a' (e : ℝ) : Coefficients := fun i => if a i = 0 then e else a i
  have hc : Continuous a' := by
    apply continuous_pi
    intro i
    by_cases hi : a i = 0
    · dsimp [a']
      simp only [if_pos hi]
      change Continuous (id : ℝ → ℝ)
      exact continuous_id
    · simpa [a', hi] using (continuous_const : Continuous fun _ : ℝ => a i)
  have hzero : a' 0 = a := by
    funext i
    by_cases hi : a i = 0 <;> simp [a', hi]
  have hsmooth : Continuous (fun e : ℝ => schurNumerator (a' e) b u t v) := by
    unfold schurNumerator offDiagonal
    fun_prop
  have hs : {e : ℝ | 0 < schurNumerator (a' e) b u t v} ∈ 𝓝 (0 : ℝ) :=
    (isOpen_lt continuous_const hsmooth).mem_nhds (by simpa [hzero] using hv)
  have hlim : Tendsto (fun e : ℝ => (a' e, b)) (𝓝[>] (0 : ℝ)) (𝓝 (a,b)) := by
    have hcont := (hc.prodMk (continuous_const : Continuous fun _ : ℝ => b)).continuousAt
      (x := (0 : ℝ))
    simpa [ContinuousAt, hzero] using hcont.mono_left nhdsWithin_le_nhds
  apply mem_closure_of_tendsto hlim
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hs] with e he hs
  change 0 < e at he
  have hpos : hasDefiniteMember (a' e) b := ⟨u, t, v, ht, hs⟩
  have hne (i : Fin 4) : a' e i ≠ 0 := by
    by_cases hi : a i = 0 <;> simp [a', hi, he.ne']
  exact ⟨hpos, hne 1, hne 3, positiveResidual (a' e) b hpos⟩
