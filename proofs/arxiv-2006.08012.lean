import OMAStatements.S_arxiv_2006_08012

open OMA.S_arxiv_2006_08012

lemma tp_lin {n k : ℕ} (P w : (Fin k → Fin n) → ℝ) (c : ℝ) (i : Fin k) (l : Fin n) :
    marginal (fun j => P j + c * w j) i l = marginal P i l + c * marginal w i l := by
  simp only [marginal, Finset.sum_add_distrib, Finset.mul_sum]

lemma tp_total {n k : ℕ} (w : (Fin k → Fin n) → ℝ) (i : Fin k) :
    ∑ l, marginal w i l = ∑ j, w j := by
  simp only [marginal]
  exact Finset.sum_fiberwise Finset.univ (fun j => j i) w

lemma tp_marg_eq {n k : ℕ} (w : (Fin k → Fin n) → ℝ) (i : Fin k) (l : Fin n) :
    marginal w i l = ∑ j, (if j i = l then (1:ℝ) else 0) * w j := by
  simp [marginal, Finset.sum_filter]

lemma tp_kernel {m k : ℕ} (S : Finset (Fin k → Fin (m+1))) (h : k * m + 1 < S.card) :
    ∃ w : (Fin k → Fin (m+1)) → ℝ, (∃ j, w j ≠ 0) ∧ (∀ j, w j ≠ 0 → j ∈ S) ∧
      ∀ i l, marginal w i l = 0 := by
  classical
  let A : Matrix (Fin k × Fin m ⊕ Unit) {j // j ∈ S} ℝ := fun r j =>
    match r with
    | Sum.inl p => if j.1 p.1 = p.2.castSucc then 1 else 0
    | Sum.inr _ => 1
  have hlt : Module.finrank ℝ (Fin k × Fin m ⊕ Unit → ℝ) <
      Module.finrank ℝ ({j // j ∈ S} → ℝ) := by
    simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_sum, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_unit, Fintype.card_coe]
    omega
  have hker := LinearMap.ker_ne_bot_of_finrank_lt (f := Matrix.mulVecLin A) hlt
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  have hAv : A.mulVec v = 0 := by simpa using hv
  let w : (Fin k → Fin (m+1)) → ℝ := fun j => if hj : j ∈ S then v ⟨j, hj⟩ else 0
  have key : ∀ g : (Fin k → Fin (m+1)) → ℝ,
      ∑ j, g j * w j = ∑ j : {j // j ∈ S}, g j.1 * v j := by
    intro g
    have h1 : ∑ j, g j * w j = ∑ j ∈ S, g j * w j := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro j _ hj
      simp [w, hj]
    rw [h1, ← Finset.sum_coe_sort S (fun j => g j * w j)]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [w, j.2]
  have hcast : ∀ i : Fin k, ∀ l : Fin m, marginal w i l.castSucc = 0 := by
    intro i l
    have := congrFun hAv (Sum.inl (i, l))
    rw [tp_marg_eq, key (fun j => if j i = l.castSucc then (1:ℝ) else 0)]
    simpa [Matrix.mulVec, dotProduct, A] using this
  have htot : ∑ j, w j = 0 := by
    have := congrFun hAv (Sum.inr ())
    have e := key (fun _ => (1:ℝ))
    simp only [one_mul] at e
    rw [e]
    simpa [Matrix.mulVec, dotProduct, A] using this
  refine ⟨w, ?_, ?_, ?_⟩
  · by_contra hcon
    push Not at hcon
    apply hv0
    funext j
    have := hcon j.1
    simpa [w, j.2] using this
  · intro j hj
    by_contra hjS
    exact hj (by simp [w, hjS])
  · intro i l
    refine Fin.lastCases ?_ (fun l' => hcast i l') l
    have := tp_total w i
    rw [htot, Fin.sum_univ_castSucc] at this
    have h0 : ∑ l' : Fin m, marginal w i l'.castSucc = 0 :=
      Finset.sum_eq_zero fun l' _ => hcast i l'
    rw [h0] at this
    linarith

theorem OMA.solution : type_of% @OMA.S_arxiv_2006_08012.main := by
  classical
  intro n k μ P hP
  by_contra hlt
  push Not at hlt
  set S := Finset.univ.filter (fun j : Fin k → Fin n => P j ≠ 0) with hS
  rcases n with _ | m
  · have h1 := Finset.card_le_univ S
    simp only [Fintype.card_fun, Fintype.card_fin] at h1
    have h2 : (0:ℕ) ^ k ≤ 1 := by rcases k with _ | k <;> simp
    simp at hlt
    omega
  · have hb : (m + 1) * k - k = k * m := by
      rw [add_mul, one_mul, Nat.add_sub_cancel, mul_comm]
    rw [hb] at hlt
    obtain ⟨w, ⟨j0, hj0⟩, hwS, hw0⟩ := tp_kernel S hlt
    have hne : S.Nonempty := by
      rw [← Finset.card_pos]; omega
    obtain ⟨hPnn, hPm⟩ := hP.1
    let ε : ℝ := S.inf' hne (fun j => P j / (|w j| + 1))
    have hεpos : 0 < ε := by
      rw [Finset.lt_inf'_iff]
      intro j hj
      have : P j ≠ 0 := (Finset.mem_filter.mp hj).2
      have : 0 < P j := lt_of_le_of_ne (hPnn j) (Ne.symm this)
      positivity
    have hεle : ∀ j ∈ S, ε * (|w j| + 1) ≤ P j := by
      intro j hj
      have h := Finset.inf'_le (fun j => P j / (|w j| + 1)) hj
      have hp : 0 < |w j| + 1 := by positivity
      have := (le_div_iff₀ hp).mp h
      exact this
    have hbound : ∀ j, ε * |w j| ≤ P j := by
      intro j
      by_cases hj : j ∈ S
      · have := hεle j hj
        nlinarith
      · have h1 : w j = 0 := by
          by_contra hne'
          exact hj (hwS j hne')
        have h2 : P j = 0 := by
          by_contra hne'
          exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne'⟩)
        simp [h1, h2]
    have hmem : ∀ c : ℝ, |c| = ε → (fun j => P j + c * w j) ∈ transportPolytope μ := by
      intro c hc
      refine ⟨fun j => ?_, fun i l => ?_⟩
      · have h1 := hbound j
        have h2 : |c * w j| ≤ ε * |w j| := by rw [abs_mul, hc]
        have h3 := abs_le.mp h2
        linarith [h3.1]
      · rw [tp_lin, hw0, mul_zero, add_zero]
        exact hPm i l
    have hA := hmem ε (abs_of_pos hεpos)
    have hB := hmem (-ε) (by rw [abs_neg, abs_of_pos hεpos])
    have hseg : P ∈ openSegment ℝ (fun j => P j + ε * w j) (fun j => P j + (-ε) * w j) := by
      refine ⟨1/2, 1/2, by norm_num, by norm_num, by norm_num, ?_⟩
      funext j
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    have := (mem_extremePoints.mp hP).2 _ hA _ hB hseg
    have h1 : P j0 + ε * w j0 = P j0 := congrFun this.1 j0
    have : ε * w j0 = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h hεpos.ne'
    · exact hj0 h
