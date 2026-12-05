import OMAStatements.S_mo_265041

-- Credit: @menelikbaye-digitalmethod

open OMA.S_mo_265041 MeasureTheory Polynomial Finset

private theorem rule_changes (μ : Measure ℝ) [IsProbabilityMeasure μ] (Q : ℕ → ℝ →₀ ℝ)
    (null : ∀ s : Finset ℝ, μ (↑s : Set ℝ) = 0)
    (integrable : ∀ p : Polynomial ℝ, Integrable (fun x => p.eval x) μ)
    (precise : ∀ d, ∃ i, Exact μ (Q i) d) : ∃ i, Q i ≠ Q 0 := by
  classical
  by_contra! same
  let s := (Q 0).support
  let p : Polynomial ℝ := ∏ r ∈ s, (X - C r)
  have roots (x : ℝ) : p.eval x = 0 ↔ x ∈ s := by
    simp [p, Polynomial.eval_prod, Finset.prod_eq_zero_iff, sub_eq_zero]
  obtain ⟨i, hi⟩ := precise (p^2).natDegree
  have exactMoment := hi (p^2) le_rfl
  rw [same i] at exactMoment
  have hz : (∫ x, (p^2).eval x ∂μ) = 0 := by
    rw [← exactMoment, Finsupp.sum]
    exact sum_eq_zero (fun x hx => by simp [(roots x).mpr hx])
  have hzero := (integral_eq_zero_iff_of_nonneg
    (fun x : ℝ => show 0 ≤ (p^2).eval x by simp [sq_nonneg]) (integrable _)).mp hz
  obtain ⟨x,hx,hout⟩ := (hzero.and (measure_eq_zero_iff_ae_notMem.mp (null s))).exists
  exact hout ((roots x).mp (by simpa using hx))

private theorem loses_weight {μ : Measure ℝ} [IsProbabilityMeasure μ] {A B : ℝ →₀ ℝ}
    (ha : Exact μ A 0) (hb : Exact μ B 0) (hne : B ≠ A) : ∃ x, B x < A x := by
  classical
  by_contra! hle
  let s := A.support ∪ B.support
  have mass (q : ℝ →₀ ℝ) (hq : Exact μ q 0) (hs : q.support ⊆ s) :
      ∑ x ∈ s, q x = 1 := by
    have h := hq 1 (by simp)
    rw [q.sum_of_support_subset hs _ (by simp)] at h
    simpa using h
  obtain ⟨x,hx⟩ : ∃ x, A x ≠ B x := by
    by_contra! h
    exact hne (Finsupp.ext fun x => (h x).symm)
  have hxs : x ∈ s := by
    by_contra h
    simp only [s, mem_union, Finsupp.mem_support_iff, not_or, not_not] at h
    exact hx (h.1.trans h.2.symm)
  have lt := Finset.sum_lt_sum (s := s) (fun x _ => hle x)
    ⟨x,hxs,lt_of_le_of_ne (hle x) hx⟩
  rw [mass A ha subset_union_left, mass B hb subset_union_right] at lt
  exact (lt_irrefl _ lt)

private theorem grid_zero (Q : ℕ → ℝ →₀ ℝ) (x : ℝ) (n : ℕ) :
    grid Q n 0 (fun _ => x) = (Q 0 x)^n := by
  induction n with
  | zero => simp [grid]
  | succ n ih => simp [grid, delta, ih, pow_succ, mul_comm]

private theorem diagonal (Q : ℕ → ℝ →₀ ℝ) (x : ℝ) (j : ℕ)
    (early : ∀ i ≤ j, Q i = Q 0) (n : ℕ) :
    grid Q (n+1) (j+1) (fun _ => x) =
      (Q 0 x)^n * (Q 0 x + (n+1 : ℕ) * (Q (j+1) x - Q 0 x)) := by
  classical
  have step (m : ℕ) : grid Q (m+1) (j+1) (fun _ => x) =
      Q 0 x * grid Q m (j+1) (fun _ => x) + (Q (j+1) x - Q 0 x) * (Q 0 x)^m := by
    rw [grid, sum_range_succ]
    have trunc : (∑ i ∈ range (j+1), delta Q i x *
        grid Q m (j+1-i) (fun _ => x)) = Q 0 x * grid Q m (j+1) (fun _ => x) := by
      rw [sum_eq_single 0]
      · simp [delta]
      · intro i hi hne
        obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hne
        have h := mem_range.mp hi
        simp [delta, early (i+1) (by omega), early i (by omega)]
      · simp
    apply congrArg₂ (· + ·) trunc
    simp [delta, early j le_rfl, grid_zero]
  induction n with
  | zero => rw [step 0]; simp [grid]
  | succ n ih =>
    rw [step, ih, pow_succ]
    push_cast
    ring

theorem OMA.solution : type_of% @OMA.S_mo_265041.main := by
  classical
  intro μ _ Q hnull hi hmass hprec
  obtain changes := rule_changes μ Q hnull hi hprec
  let k := Nat.find changes
  have hk : Q k ≠ Q 0 := Nat.find_spec changes
  have first (i : ℕ) (h : i < k) : Q i = Q 0 := by
    by_contra hn
    exact (Nat.not_le_of_gt h) (Nat.find_min' changes hn)
  obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by intro e; exact hk (by rw [e]))
  change k = j+1 at hj
  obtain ⟨x,hx⟩ := loses_weight (hmass 0) (hmass k) hk
  by_cases ha : Q 0 x ≤ 0
  · by_cases neg : Q 0 x < 0
    · exact ⟨1,0,fun _ => x,by simpa [grid_zero] using neg⟩
    · refine ⟨1,k,fun _ => x, ?_⟩
      rw [hj, diagonal Q x j (fun i h => first i (by omega)) 0]
      rw [hj] at hx
      norm_num <;> linarith
  · have hpos := lt_of_not_ge ha
    obtain ⟨n,hn⟩ := exists_nat_gt (Q 0 x / (Q 0 x - Q k x))
    have hn' := (div_lt_iff₀ (sub_pos.mpr hx)).mp hn
    refine ⟨n+1,k,fun _ => x, ?_⟩
    rw [hj, diagonal Q x j (fun i h => first i (by omega)) n]
    apply mul_neg_of_pos_of_neg (pow_pos hpos _)
    rw [← hj]
    push_cast
    nlinarith
