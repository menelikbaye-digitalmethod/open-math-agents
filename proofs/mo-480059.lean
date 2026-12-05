import OMAStatements.S_mo_480059

open MeasureTheory ProbabilityTheory

theorem OMA.solution : type_of% @OMA.S_mo_480059.main := by
  intro H
  let coin : Measure Bool := (PMF.uniformOfFintype Bool).toMeasure
  let P : Measure (ℕ → Bool) := Measure.infinitePi fun _ : ℕ => coin
  let sgn (b : Bool) : ℝ := if b then 1 else -1
  let X (k : ℕ) (ω : ℕ → Bool) : ℝ := sgn (ω k)
  let N (ω : ℕ → Bool) : ℕ := if ω 0 = ω 1 then 1 else 2
  let E : Set (ℕ → Bool) := {ω | ω 0 = ω 1}
  let flip (ω : ℕ → Bool) : ℕ → Bool := fun i => if i = 0 then !(ω i) else ω i
  have hcoin : coin.map not = coin := by
    ext s hs
    rw [Measure.map_apply Measurable.of_discrete hs, PMF.toMeasure_apply_fintype,
      PMF.toMeasure_apply_fintype]
    simp only [Fintype.sum_bool, Set.indicator, PMF.uniformOfFintype_apply, Set.mem_preimage,
      Bool.not_true, Bool.not_false]
    exact add_comm _ _
  have hmflip : Measurable flip :=
    measurable_pi_lambda _ fun i =>
      (Measurable.of_discrete (f := fun b : Bool => if i = 0 then !b else b)).comp (measurable_pi_apply i)
  have hflip : P.map flip = P := by
    have h := Measure.infinitePi_map_pi (μ := fun _ : ℕ => coin)
      (f := fun i b => if i = 0 then !b else b) (fun _ => Measurable.of_discrete)
    change P.map flip = Measure.infinitePi _ at h
    rw [h]; congr 1; funext i; by_cases hi : i = 0
    · simp only [hi, if_true]; exact hcoin
    · simp only [hi, if_false]; exact Measure.map_id
  have hmX (k : ℕ) : Measurable (X k) :=
    (Measurable.of_discrete (f := sgn)).comp (measurable_pi_apply k)
  have hmE : MeasurableSet E := measurableSet_eq_fun (measurable_pi_apply 0) (measurable_pi_apply 1)
  have key (T : Set (ℕ → Bool)) (hT : MeasurableSet T) (hinv : flip ⁻¹' T = T) :
      P (T ∩ E) = 2⁻¹ * P T ∧ P (T \ E) = 2⁻¹ * P T := by
    have h1 : P (T \ E) = P (T ∩ E) := by
      have hp : flip ⁻¹' (T ∩ E) = T \ E := by
        ext ω
        have hω : flip ω ∈ T ↔ ω ∈ T := by rw [← Set.mem_preimage, hinv]
        simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_sdiff, Set.mem_ofPred_eq, hω, E, flip]
        cases h0 : ω 0 <;> cases h1 : ω 1 <;> simp
      rw [← hp, ← Measure.map_apply hmflip (hT.inter hmE), hflip]
    have h2 := measure_inter_add_sdiff (μ := P) T hmE
    rw [h1] at h2
    have h3 : P (T ∩ E) = 2⁻¹ * P T := by
      rw [← h2, ← two_mul, ← mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]
    exact ⟨h3, h1.trans h3⟩
  have hPE : P E = 2⁻¹ := by simpa [Set.univ_inter] using (key Set.univ MeasurableSet.univ rfl).1
  have hPEc : P (Set.univ \ E) = 2⁻¹ := by simpa using (key Set.univ MeasurableSet.univ rfl).2
  have hindep : ∀ (n : ℕ) (B : Set (ℕ → ℝ)), MeasurableSet B →
      P {ω | N ω = n ∧ (fun j => X (n + j) ω) ∈ B} =
        P {ω | N ω = n} * P {ω | (fun j => X (n + j) ω) ∈ B} := by
    intro n B hB
    have hTm : MeasurableSet {ω : ℕ → Bool | (fun j => X (n + j) ω) ∈ B} :=
      (measurable_pi_lambda _ fun j => hmX (n + j)) hB
    have hTi (hn : 1 ≤ n) : flip ⁻¹' {ω : ℕ → Bool | (fun j => X (n + j) ω) ∈ B} =
        {ω | (fun j => X (n + j) ω) ∈ B} := by
      ext ω; have e : (fun j => X (n + j) (flip ω)) = fun j => X (n + j) ω := by
        funext j; simp only [X, flip, if_neg (by omega : n + j ≠ 0)]
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, e]
    rcases eq_or_ne n 1 with rfl | h1
    · have hk := (key _ hTm (hTi le_rfl)).1
      have e1 : {ω | N ω = 1 ∧ (fun j => X (1 + j) ω) ∈ B} = {ω | (fun j => X (1 + j) ω) ∈ B} ∩ E := by
        ext ω; dsimp [N, E]; by_cases h : ω 0 = ω 1 <;> simp [h]
      have e2 : {ω | N ω = 1} = E := by ext ω; dsimp [N, E]; by_cases h : ω 0 = ω 1 <;> simp [h]
      rw [e1, e2, hk, hPE]
    rcases eq_or_ne n 2 with rfl | h2
    · have hk := (key _ hTm (hTi (by norm_num))).2
      have e1 : {ω | N ω = 2 ∧ (fun j => X (2 + j) ω) ∈ B} = {ω | (fun j => X (2 + j) ω) ∈ B} \ E := by
        ext ω; dsimp [N, E]; by_cases h : ω 0 = ω 1 <;> simp [h]
      have e2 : {ω | N ω = 2} = Set.univ \ E := by ext ω; dsimp [N, E]; by_cases h : ω 0 = ω 1 <;> simp [h]
      rw [e1, e2, hk, hPEc]
    · have e1 : {ω | N ω = n ∧ (fun j => X (n + j) ω) ∈ B} = ∅ := by
        ext ω; dsimp [N]; by_cases h : ω 0 = ω 1 <;> simp [h, Ne.symm h1, Ne.symm h2]
      have e2 : {ω | N ω = n} = ∅ := by
        ext ω; dsimp [N]; by_cases h : ω 0 = ω 1 <;> simp [h, Ne.symm h1, Ne.symm h2]
      rw [e1, e2, measure_empty, zero_mul]
  have hmean : ∫ ω, X 0 ω ∂P = 0 := by
    have h1 := integral_map (μ := P) (φ := flip) hmflip.aemeasurable (hmX 0).aestronglyMeasurable
    rw [hflip] at h1
    have h2 : ∀ ω, X 0 (flip ω) = -X 0 ω := fun ω => by
      dsimp [X, flip, sgn]; rcases Bool.eq_false_or_eq_true (ω 0) with h0 | h0 <;> simp [h0]
    simp_rw [h2, integral_neg] at h1; linarith
  let ind : (ℕ → Bool) → ℝ := E.indicator fun _ => 1
  have hint : Integrable ind P := (integrable_const (1 : ℝ)).indicator hmE
  have hi_val : ∫ ω, ind ω ∂P = 1 / 2 := by
    rw [integral_indicator_const (1 : ℝ) hmE, measureReal_def, hPE]; simp
  have hNeq : ∀ ω, (N ω : ℝ) = 2 - ind ω := fun ω => by
    dsimp [N, ind, E]; by_cases h : ω 0 = ω 1 <;> simp [h]; norm_num
  have hSq : ∀ ω, ((∑ k ∈ Finset.range (N ω), X k ω) - (N ω : ℝ) * 0) ^ 2 = ind ω := fun ω => by
    dsimp [N, X, sgn, ind, E]; cases h0 : ω 0 <;> cases h1 : ω 1 <;> simp [Finset.sum_range_succ, h0, h1]
  have hXsq : ∀ ω, (X 0 ω - 0) ^ 2 = 1 := fun ω => by dsimp [X, sgn]; cases ω 0 <;> simp
  have hN : Measurable N := Measurable.ite hmE measurable_const measurable_const
  have hiid : ∀ k, Measure.map (X k) P = Measure.map (X 0) P := fun k => by
    have e (i : ℕ) : Measure.map (X i) P = coin.map sgn := by
      rw [show X i = sgn ∘ fun ω : ℕ → Bool => ω i from rfl,
        ← Measure.map_map (μ := P) (g := sgn) (f := fun ω : ℕ → Bool => ω i)
          Measurable.of_discrete (measurable_pi_apply i),
        Measure.infinitePi_map_eval (μ := fun _ : ℕ => coin) i]
    rw [e k, e 0]
  have hL2 : MemLp (X 0) 2 P := MemLp.of_bound (hmX 0).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun ω => by dsimp [X, sgn]; split_ifs <;> simp)
  have hNint : Integrable (fun ω => (N ω : ℝ)) P := by
    simp_rw [hNeq]; exact (integrable_const 2).sub hint
  have h := H (ℕ → Bool) P X N hmX hN
    (iIndepFun_infinitePi (P := fun _ : ℕ => coin) (X := fun _ : ℕ => sgn)
      (fun _ => Measurable.of_discrete)) hiid hL2 hNint hindep
  dsimp only at h
  rw [hmean] at h
  simp_rw [hSq, hXsq, hNeq] at h
  rw [hi_val, integral_sub (integrable_const 2) hint, hi_val] at h
  simp at h; norm_num at h
