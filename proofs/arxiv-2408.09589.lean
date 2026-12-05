import OMAStatements.S_arxiv_2408_09589

-- Problem: Proposition 3.4 of Kwan, Safavi and Wang, Counting Perfect Matchings in Dirac Hypergraphs (arXiv 2408.09589)
-- Upstream: formal-conjectures statements/arxiv-2408.09589.lean (declaration OMA.S_arxiv_2408_09589.main)
-- Proof: every fractional perfect matching has total weight n/k. Gibbs' inequality
-- -a log a ≤ -a log b + b - a bounds the entropy of any fractional perfect matching by
-- (n/k) log (C n^(k-1)), and the upper bound on w gives entropy E w ≥ -(n/k) log (C / n^(k-1));
-- the two logarithms add up to 2 log C.

namespace OMA.P_arxiv_2408_09589

open OMA.S_arxiv_2408_09589

theorem total {n k : ℕ} (E : Finset (Finset (Fin n))) (hk : ∀ e ∈ E, e.card = k)
    (w : Finset (Fin n) → ℝ) (hw : FractionalPerfect E w) :
    (k : ℝ) * ∑ e ∈ E, w e = n := by
  have h1 : ∑ v : Fin n, (∑ e ∈ E, if v ∈ e then w e else 0) = n := by
    rw [Finset.sum_congr rfl (fun v _ => hw.2 v)]
    simp
  rw [Finset.sum_comm] at h1
  rw [← h1, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun e he => ?_)
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, hk e he, nsmul_eq_mul]

theorem gibbs (a b : ℝ) (ha : 0 ≤ a) (hb : 0 < b) :
    -(a * Real.log a) ≤ a * (-Real.log b) + b - a := by
  rcases ha.eq_or_lt with h0 | hpos
  · rw [← h0]; simp; linarith
  · have h := Real.log_le_sub_one_of_pos (div_pos hb hpos)
    rw [Real.log_div hb.ne' hpos.ne'] at h
    have h2 := mul_le_mul_of_nonneg_left h hpos.le
    have e : a * (b / a - 1) = b - a := by field_simp
    nlinarith [h2, e]

end OMA.P_arxiv_2408_09589

open OMA.P_arxiv_2408_09589 OMA.S_arxiv_2408_09589 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2408_09589.main := by
  intro n k hn hk2 E hk w hw C hC hb
  have hkpos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  set N : ℝ := (n : ℝ) ^ (k - 1) with hN
  have hNpos : 0 < N := pow_pos hnpos _
  have hCN : 0 < C * N := mul_pos hC hNpos
  have hwpos : ∀ e ∈ E, 0 < w e := fun e he => lt_of_lt_of_le (inv_pos.2 hCN) (hb e he).1
  have hsum : ∀ w' : Finset (Fin n) → ℝ, FractionalPerfect E w' → ∑ e ∈ E, w' e = n / k := by
    intro w' hw'
    rw [eq_div_iff hkpos.ne', mul_comm]
    exact total E hk w' hw'
  -- upper bound on every entropy
  have hup : ∀ w' : Finset (Fin n) → ℝ, FractionalPerfect E w' →
      entropy E w' ≤ Real.log (C * N) * (n / k) := by
    intro w' hw'
    have h1 : entropy E w' ≤ ∑ e ∈ E, (w' e * (-Real.log (w e)) + w e - w' e) :=
      Finset.sum_le_sum (fun e he => gibbs _ _ (hw'.1 e he) (hwpos e he))
    have h2 : ∑ e ∈ E, (w' e * (-Real.log (w e)) + w e - w' e) =
        ∑ e ∈ E, w' e * (-Real.log (w e)) := by
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, hsum w hw, hsum w' hw']
      ring
    have h3 : ∑ e ∈ E, w' e * (-Real.log (w e)) ≤ ∑ e ∈ E, w' e * Real.log (C * N) := by
      refine Finset.sum_le_sum (fun e he => mul_le_mul_of_nonneg_left ?_ (hw'.1 e he))
      have := Real.log_le_log (inv_pos.2 hCN) (hb e he).1
      rw [Real.log_inv] at this
      linarith
    rw [← Finset.sum_mul, hsum w' hw'] at h3
    linarith
  have hsup : hypergraphEntropy E ≤ Real.log (C * N) * (n / k) := by
    unfold hypergraphEntropy
    exact csSup_le ⟨_, ⟨⟨w, hw⟩, rfl⟩⟩ (by
      rintro _ ⟨⟨w', hw'⟩, rfl⟩
      exact hup w' hw')
  have hlow : -Real.log (C / N) * (n / k) ≤ entropy E w := by
    unfold entropy
    rw [← hsum w hw, Finset.mul_sum]
    refine Finset.sum_le_sum (fun e he => ?_)
    have := Real.log_le_log (hwpos e he) (hb e he).2
    have h := mul_le_mul_of_nonneg_left this (hwpos e he).le
    linarith
  have hlog : Real.log (C * N) + Real.log (C / N) = 2 * Real.log C := by
    rw [← Real.log_mul hCN.ne' (div_pos hC hNpos).ne']
    rw [show C * N * (C / N) = C ^ 2 by field_simp, Real.log_pow]
    push_cast; ring
  have key : hypergraphEntropy E - entropy E w ≤
      (Real.log (C * N) + Real.log (C / N)) * (n / k) := by
    nlinarith [hsup, hlow]
  rw [hlog] at key
  calc hypergraphEntropy E - entropy E w ≤ 2 * Real.log C * (n / k) := key
    _ = (2 * Real.log C / k) * n := by ring
