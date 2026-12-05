import OMAStatements.S_mo_161087

open OMA.S_mo_161087 Set

theorem OMA.solution : type_of% @OMA.S_mo_161087.main := by
  classical
  intro m n S φ v y g hφ hv _ _
  let D := fun x => φ x - φ y - g (x - y)
  have hD : ConvexOn ℝ S D := by
    refine ⟨hφ.1, ?_⟩
    intro x hx z hz a b ha hb hab
    have h := hφ.convexOn.2 hx hz ha hb hab
    simp only [D, map_sub, map_add, map_smul, smul_eq_mul] at *
    nlinarith [congrArg (fun t : ℝ => t * (φ y - g y)) hab]
  have valid (N : ℕ) (c : Fin n → Fin (N+1)) (h : 0 < count c) :
      weights c ∈ stdSimplex ℝ (Fin n) := by
    refine ⟨fun i => by unfold weights; positivity, ?_⟩
    simp only [weights, ← Finset.sum_div, count, Nat.cast_sum]
    exact div_self (by exact_mod_cast h.ne')
  have approx (a : Fin n → ℝ) (ha : a ∈ stdSimplex ℝ (Fin n)) (N : ℕ) (hN : 0 < N) :
      ∃ c : Fin n → Fin (N+1), 0 < count c ∧
        D (point v (weights c)) ≤ D (point v a) +
          (∑ i, |D (v i) - D (point v a)|) / N := by
    have hn : (0:ℝ) < N := by exact_mod_cast hN
    have ha1 (i : Fin n) : a i ≤ 1 :=
      ha.2 ▸ Finset.single_le_sum (fun j _ => ha.1 j) (Finset.mem_univ i)
    let c : Fin n → Fin (N+1) := fun i =>
      ⟨⌈(N:ℝ) * a i⌉₊, Nat.lt_succ_of_le (Nat.ceil_le.mpr (by nlinarith [ha1 i]))⟩
    let e := fun i => ((c i : ℕ) : ℝ) - (N:ℝ) * a i
    have he (i : Fin n) : 0 ≤ e i := sub_nonneg.mpr (Nat.le_ceil _)
    have he1 (i : Fin n) : e i ≤ 1 :=
      sub_le_iff_le_add.mpr (by simpa [c, add_comm] using (Nat.ceil_lt_add_one (mul_nonneg hn.le (ha.1 i))).le)
    let s : ℝ := count c
    have hsum : ∑ i, e i = s - N := by
      simp [e, s, count, Finset.sum_sub_distrib, ← Finset.mul_sum, ha.2]
    have hNs : (N:ℝ) ≤ s := by linarith [Finset.sum_nonneg (fun i (_ : i ∈ Finset.univ) => he i)]
    have hs : 0 < s := hn.trans_le hNs
    have hcp : 0 < count c := by
      change (0 : ℝ) < (count c : ℝ) at hs
      exact_mod_cast hs
    refine ⟨c, hcp, ?_⟩
    have hx : point v a ∈ S := hφ.1.sum_mem (fun i _ => ha.1 i) ha.2 (fun i _ => hv i)
    have sumw : (N:ℝ)/s + ∑ i, e i / s = 1 := by
      rw [← Finset.sum_div, ← add_div, hsum]
      field_simp
      ring
    have hj := hD.map_add_sum_le (t := Finset.univ) (p := v) (q := point v a)
      (fun i _ => div_nonneg (he i) hs.le) sumw (fun i _ => hv i) (div_nonneg hn.le hs.le) hx
    have hpt : ((N:ℝ)/s) • point v a + ∑ i, (e i/s) • v i = point v (weights c) := by
      simp only [point, Finset.smul_sum, smul_smul, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rw [← add_smul]
      congr 1
      unfold e weights
      change _ = _ / s
      ring
    rw [hpt] at hj
    simp only [smul_eq_mul] at hj
    have heB (i : Fin n) : e i * (D (v i) - D (point v a)) ≤ |D (v i) - D (point v a)| :=
      (mul_le_mul_of_nonneg_left (le_abs_self _) (he i)).trans
        (by simpa using mul_le_mul_of_nonneg_right (he1 i) (abs_nonneg (D (v i) - D (point v a))))
    have hdiff : (∑ i, e i * D (v i)) - (s - N) * D (point v a) ≤
        ∑ i, |D (v i) - D (point v a)| := by
      simpa [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum] using
        Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => heB i)
    simp only [div_mul_eq_mul_div, ← Finset.sum_div, ← add_div] at hj
    refine hj.trans (le_trans ?_ (add_le_add_right
      (div_le_div_of_nonneg_left (Finset.sum_nonneg (fun i _ => abs_nonneg _)) hn hNs) (D (point v a))))
    apply (div_le_iff₀ hs).2
    field_simp
    nlinarith
  dsimp only
  intro a ha
  refine ⟨⟨fun h N c hc => h _ (valid N c hc), ?_⟩, approx a ha⟩
  intro h b hb
  by_contra! hlt
  let B := ∑ i, |D (v i) - D (point v b)|
  obtain ⟨N, hN⟩ := exists_nat_gt (max 0 (B / (D (point v a) - D (point v b))))
  have hpos : (0:ℝ) < N := (le_max_left _ _).trans_lt hN
  obtain ⟨c,hc,herr⟩ := approx b hb N (by exact_mod_cast hpos)
  have hbound := h N c hc
  change D (point v a) ≤ D (point v (weights c)) at hbound
  have hlt' := (div_lt_iff₀ (sub_pos.mpr hlt)).mp ((le_max_right _ _).trans_lt hN)
  have hsmall : B / N < D (point v a) - D (point v b) :=
    (div_lt_iff₀ hpos).mpr (by nlinarith)
  change _ ≤ _ + B / N at herr
  linarith
