import OMAStatements.S_arxiv_2012_02244

theorem alg (n : ℕ) (P E : ℕ → ℝ) (c : ℝ) :
    ∑ i ∈ Finset.range (n + 2), P i * ((if i + 1 < n + 2 then -E i else 0) +
      (if 0 < i then E (i - 1) else 0) + (if i = 0 then -c else 0) +
      (if i + 1 = n + 2 then c else 0)) +
    ∑ i ∈ Finset.range (n + 2), (if i + 1 < n + 2 then E i * (P i - P (i + 1)) else 0) +
    c * (P 0 - P (n + 1)) = 0 := by
  have t1 : ∑ i ∈ Finset.range (n + 2), P i * (if i + 1 < n + 2 then -E i else 0) =
      -∑ i ∈ Finset.range (n + 1), P i * E i := by
    rw [Finset.sum_range_succ, ← Finset.sum_neg_distrib]
    simp only [lt_self_iff_false, if_false, mul_zero, add_zero]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [if_pos (by simp at hx; omega)]; ring
  have t2 : ∑ i ∈ Finset.range (n + 2), P i * (if 0 < i then E (i - 1) else 0) =
      ∑ i ∈ Finset.range (n + 1), P (i + 1) * E i := by
    rw [Finset.sum_range_succ']
    simp
  have t3 : ∑ i ∈ Finset.range (n + 2), P i * (if i = 0 then -c else 0) = -(c * P 0) := by
    rw [Finset.sum_range_succ']
    simp [mul_comm]
  have t4 : ∑ i ∈ Finset.range (n + 2), P i * (if i + 1 = n + 2 then c else 0) = c * P (n + 1) := by
    rw [Finset.sum_range_succ]
    simp [mul_comm]
  have h2 : ∑ i ∈ Finset.range (n + 2), (if i + 1 < n + 2 then E i * (P i - P (i + 1)) else 0) =
      ∑ i ∈ Finset.range (n + 1), (E i * P i - E i * P (i + 1)) := by
    rw [Finset.sum_range_succ]
    simp only [lt_self_iff_false, if_false, add_zero]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [if_pos (by simp at hx; omega)]; ring
  simp only [mul_add, Finset.sum_add_distrib]
  rw [t1, t2, t3, t4, h2, Finset.sum_sub_distrib]
  have e1 : ∀ i, P i * E i = E i * P i := fun i => mul_comm _ _
  have e2 : ∀ i, P (i+1) * E i = E i * P (i+1) := fun i => mul_comm _ _
  simp only [e1, e2]
  ring

open OMA.S_arxiv_2012_02244 in
theorem Dzero (n : ℕ) [NeZero (n + 2)] (c : ℝ) (q p : Fin (n + 2) → ℝ) :
    (1 / 2) * ∑ i, (2 * p i * force (n + 2) c q i) +
    ∑ i : Fin (n + 2), (if h : i.val + 1 < n + 2 then
        Real.exp (q i - q ⟨i.val + 1, h⟩) * (p i - p ⟨i.val + 1, h⟩) else 0) +
    c * (p 0 - p (lastIdx (n + 2))) = 0 := by
  let P : ℕ → ℝ := fun i => if h : i < n + 2 then p ⟨i, h⟩ else 0
  let Q : ℕ → ℝ := fun i => if h : i < n + 2 then q ⟨i, h⟩ else 0
  let E : ℕ → ℝ := fun i => Real.exp (Q i - Q (i + 1))
  have key := alg n P E c
  have ha : ∑ i, (2 * p i * force (n + 2) c q i) = 2 * ∑ i ∈ Finset.range (n + 2), P i *
      ((if i + 1 < n + 2 then -E i else 0) + (if 0 < i then E (i - 1) else 0) +
        (if i = 0 then -c else 0) + (if i + 1 = n + 2 then c else 0)) := by
    rw [← Fin.sum_univ_eq_sum_range (fun i => P i *
      ((if i + 1 < n + 2 then -E i else 0) + (if 0 < i then E (i - 1) else 0) +
        (if i = 0 then -c else 0) + (if i + 1 = n + 2 then c else 0))), Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi := i.isLt
    simp only [force, P, E, Q, hi, dif_pos]
    by_cases h1 : i.val + 1 < n + 2 <;> by_cases h2 : 0 < i.val
    · have h3 : i.val - 1 + 1 = i.val := by omega
      have h4 : i.val - 1 < n + 2 := by omega
      simp [h1, h2, h3, h4]
      ring
    · have h3 : i.val = 0 := by omega
      obtain rfl : i = 0 := Fin.ext h3
      simp [h1]
      ring
    · have h3 : i.val - 1 + 1 = i.val := by omega
      have h4 : i.val - 1 < n + 2 := by omega
      simp [h1, h2, h3, h4]
      ring
    · have h3 : i.val = 0 := by omega
      obtain rfl : i = 0 := Fin.ext h3
      simp [h1]
      ring
  have hb : ∑ i : Fin (n + 2), (if h : i.val + 1 < n + 2 then
        Real.exp (q i - q ⟨i.val + 1, h⟩) * (p i - p ⟨i.val + 1, h⟩) else 0) =
      ∑ i ∈ Finset.range (n + 2), (if i + 1 < n + 2 then E i * (P i - P (i + 1)) else 0) := by
    rw [← Fin.sum_univ_eq_sum_range (fun i => (if i + 1 < n + 2 then E i * (P i - P (i + 1)) else 0))]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi := i.isLt
    by_cases h1 : i.val + 1 < n + 2
    · simp only [P, E, Q, h1, hi, dif_pos, if_true]
    · simp [h1]
  have hc : P 0 - P (n + 1) = p 0 - p (lastIdx (n + 2)) := by
    simp [P, lastIdx]
  rw [ha, hb, ← hc]
  linarith

theorem OMA.solution : type_of% @OMA.S_arxiv_2012_02244.main := by
  intro N _ hN c hc q p hq hp
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 2 := ⟨N - 2, by omega⟩
  have hd : ∀ t, HasDerivAt (fun s => OMA.S_arxiv_2012_02244.H (n + 2) c (q s) (p s)) 0 t := by
    intro t
    have hA : HasDerivAt (fun s => (1 / 2 : ℝ) * ∑ i, p s i ^ 2)
        ((1 / 2) * ∑ i, (2 * p t i * OMA.S_arxiv_2012_02244.force (n + 2) c (q t) i)) t := by
      refine HasDerivAt.const_mul _ ?_
      refine HasDerivAt.fun_sum (fun i _ => ?_)
      have := (hasDerivAt_pow 2 (p t i)).comp t (hp t i)
      refine HasDerivAt.congr_deriv this ?_
      norm_num
    have hB : HasDerivAt (fun s => ∑ i : Fin (n + 2), (if h : i.val + 1 < n + 2 then
          Real.exp (q s i - q s ⟨i.val + 1, h⟩) else 0))
        (∑ i : Fin (n + 2), (if h : i.val + 1 < n + 2 then
          Real.exp (q t i - q t ⟨i.val + 1, h⟩) * (p t i - p t ⟨i.val + 1, h⟩) else 0)) t := by
      refine HasDerivAt.fun_sum (fun i _ => ?_)
      by_cases h : i.val + 1 < n + 2
      · simp only [h, dif_pos]
        exact ((hq t i).sub (hq t _)).exp
      · simp only [h, dif_neg, not_false_eq_true]
        exact hasDerivAt_const _ _
    have hC : HasDerivAt (fun s => c * (q s 0 - q s (OMA.S_arxiv_2012_02244.lastIdx (n + 2))))
        (c * (p t 0 - p t (OMA.S_arxiv_2012_02244.lastIdx (n + 2)))) t :=
      ((hq t 0).sub (hq t _)).const_mul c
    have := (hA.add hB).add hC
    rw [← Dzero n c (q t) (p t)]
    exact this
  have hconst : ∀ t, OMA.S_arxiv_2012_02244.H (n + 2) c (q t) (p t) =
      OMA.S_arxiv_2012_02244.H (n + 2) c (q 0) (p 0) := by
    intro t
    exact is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt) (fun s => (hd s).deriv) t 0
  refine ⟨hconst, fun t => ?_⟩
  have hD : HasDerivAt (fun s => q s 0 - q s (OMA.S_arxiv_2012_02244.lastIdx (n + 2)))
      (p t 0 - p t (OMA.S_arxiv_2012_02244.lastIdx (n + 2))) t := (hq t 0).sub (hq t _)
  rw [hD.deriv, ← hconst t]
  unfold OMA.S_arxiv_2012_02244.H
  set a := p t 0
  set b := p t (OMA.S_arxiv_2012_02244.lastIdx (n + 2))
  have h0 : 0 ≠ OMA.S_arxiv_2012_02244.lastIdx (n + 2) := by
    intro h; have := congrArg Fin.val h; simp [OMA.S_arxiv_2012_02244.lastIdx] at this
  have hs : a ^ 2 + b ^ 2 ≤ ∑ i, p t i ^ 2 := by
    have := Finset.sum_le_sum_of_subset_of_nonneg (f := fun i => p t i ^ 2)
      (Finset.subset_univ {(0 : Fin (n + 2)), OMA.S_arxiv_2012_02244.lastIdx (n + 2)})
      (fun i _ _ => sq_nonneg _)
    rwa [Finset.sum_pair h0] at this
  have he : 0 ≤ ∑ i : Fin (n + 2), (if h : i.val + 1 < n + 2 then
      Real.exp (q t i - q t ⟨i.val + 1, h⟩) else 0) :=
    Finset.sum_nonneg fun i _ => by split_ifs <;> positivity
  nlinarith [sq_nonneg (a + b)]
