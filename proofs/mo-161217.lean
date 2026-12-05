import OMAStatements.S_mo_161217

open MeasureTheory Set Filter Topology Polynomial
open scoped ENNReal

namespace OMA_mo_161217

private lemma laguerrePoly_coeff (n j : ℕ) :
    (OMA.S_mo_161217.laguerrePoly n).coeff j =
      if j ≤ n then (-1 : ℝ) ^ j * (Nat.choose n j : ℝ) / (j.factorial : ℝ) else 0 := by
  simp only [OMA.S_mo_161217.laguerrePoly, finsetSum_coeff, coeff_C_mul, coeff_X_pow,
    mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_range, Nat.lt_succ_iff]

private lemma laguerrePoly_coeff_self (n : ℕ) :
    (OMA.S_mo_161217.laguerrePoly n).coeff n = (-1 : ℝ) ^ n / (n.factorial : ℝ) := by
  rw [laguerrePoly_coeff, if_pos le_rfl, Nat.choose_self, Nat.cast_one, mul_one]

private lemma laguerrePoly_natDegree (n : ℕ) :
    (OMA.S_mo_161217.laguerrePoly n).natDegree = n := by
  refine Polynomial.natDegree_eq_of_le_of_coeff_ne_zero ?_ ?_
  · refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun j hj => ?_
    rw [laguerrePoly_coeff, if_neg (not_le.mpr hj)]
  · rw [laguerrePoly_coeff_self]
    have h1 : (-1 : ℝ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
    have h2 : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    exact div_ne_zero h1 h2

private lemma laguerrePoly_ne_zero (n : ℕ) :
    OMA.S_mo_161217.laguerrePoly n ≠ 0 := by
  intro h
  have h1 := laguerrePoly_coeff_self n
  rw [h, coeff_zero] at h1
  have hne : (-1 : ℝ) ^ n / (n.factorial : ℝ) ≠ 0 :=
    div_ne_zero (pow_ne_zero n (by norm_num)) (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))
  exact hne h1.symm

private lemma laguerrePoly_leadingCoeff (n : ℕ) :
    (OMA.S_mo_161217.laguerrePoly n).leadingCoeff = (-1 : ℝ) ^ n / (n.factorial : ℝ) := by
  rw [Polynomial.leadingCoeff, laguerrePoly_natDegree, laguerrePoly_coeff_self]

private lemma laguerrePoly_nextCoeff {n : ℕ} (hn : 1 ≤ n) :
    (OMA.S_mo_161217.laguerrePoly n).nextCoeff =
      -((n : ℝ) ^ 2) * (OMA.S_mo_161217.laguerrePoly n).leadingCoeff := by
  rw [Polynomial.nextCoeff_of_natDegree_pos (by rw [laguerrePoly_natDegree]; omega),
    laguerrePoly_natDegree, laguerrePoly_coeff, if_pos (Nat.sub_le n 1),
    laguerrePoly_leadingCoeff]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel, Nat.choose_succ_self_right, Nat.factorial_succ,
    Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ]
  have hmf : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
  field_simp

/-! ### Part 1: Rodrigues polynomial & Rolle's theorem for Laguerre roots -/

private noncomputable def rodPoly (n : ℕ) : ℕ → Polynomial ℝ
  | 0 => Polynomial.X ^ n
  | k + 1 => (rodPoly n k).derivative - rodPoly n k

private noncomputable def rodFormula (n k : ℕ) : Polynomial ℝ :=
  ∑ i ∈ Finset.range (k + 1),
    Polynomial.C ((-1 : ℝ) ^ (k - i) * (Nat.choose k i : ℝ) * (n.descFactorial i : ℝ)) *
      Polynomial.X ^ (n - i)

private lemma rodPoly_eq_rodFormula (n : ℕ) :
    ∀ k ≤ n, rodPoly n k = rodFormula n k
  | 0, _ => by
    simp [rodPoly, rodFormula]
  | k + 1, hk => by
    have hk' : k ≤ n := Nat.le_of_succ_le hk
    rw [rodPoly, rodPoly_eq_rodFormula n k hk']
    have hderiv : (rodFormula n k).derivative =
        ∑ i ∈ Finset.range (k + 1),
          Polynomial.C ((-1 : ℝ) ^ (k - i) * (Nat.choose k i : ℝ) *
            (n.descFactorial (i + 1) : ℝ)) * Polynomial.X ^ (n - (i + 1)) := by
      simp only [rodFormula, map_sum, derivative_C_mul_X_pow]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi' : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hni : 1 ≤ n - i := by omega
      rw [Nat.sub_sub, Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_sub (by omega : i ≤ n)]
      simp only [map_mul, map_sub, map_natCast]
      ring
    rw [hderiv, rodFormula, rodFormula]
    -- Split sums into j = 0, 1 ≤ j ≤ k, and j = k + 1
    rw [Finset.sum_range_succ' (fun j => Polynomial.C ((-1 : ℝ) ^ (k + 1 - j) *
      (Nat.choose (k + 1) j : ℝ) * (n.descFactorial j : ℝ)) * Polynomial.X ^ (n - j))]
    rw [Finset.sum_range_succ (fun j => Polynomial.C ((-1 : ℝ) ^ (k + 1 - (j + 1)) *
      (Nat.choose (k + 1) (j + 1) : ℝ) * (n.descFactorial (j + 1) : ℝ)) * Polynomial.X ^ (n - (j + 1)))]
    rw [Finset.sum_range_succ (fun i => Polynomial.C ((-1 : ℝ) ^ (k - i) *
      (Nat.choose k i : ℝ) * (n.descFactorial (i + 1) : ℝ)) * Polynomial.X ^ (n - (i + 1)))]
    rw [Finset.sum_range_succ' (fun i => Polynomial.C ((-1 : ℝ) ^ (k - i) *
      (Nat.choose k i : ℝ) * (n.descFactorial i : ℝ)) * Polynomial.X ^ (n - i))]
    have hmid :
        (∑ i ∈ Finset.range k,
          Polynomial.C ((-1 : ℝ) ^ (k - i) * (Nat.choose k i : ℝ) *
            (n.descFactorial (i + 1) : ℝ)) * Polynomial.X ^ (n - (i + 1))) -
        (∑ i ∈ Finset.range k,
          Polynomial.C ((-1 : ℝ) ^ (k - (i + 1)) * (Nat.choose k (i + 1) : ℝ) *
            (n.descFactorial (i + 1) : ℝ)) * Polynomial.X ^ (n - (i + 1))) =
        ∑ i ∈ Finset.range k,
          Polynomial.C ((-1 : ℝ) ^ (k + 1 - (i + 1)) * (Nat.choose (k + 1) (i + 1) : ℝ) *
            (n.descFactorial (i + 1) : ℝ)) * Polynomial.X ^ (n - (i + 1)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi' : i < k := Finset.mem_range.mp hi
      have hsub1 : k + 1 - (i + 1) = k - i := by omega
      have hsub2 : k - i = (k - (i + 1)) + 1 := by omega
      rw [hsub1, ← sub_mul, ← map_sub]
      congr 2
      rw [Nat.choose_succ_succ, Nat.cast_add, hsub2, pow_succ]
      ring
    have hzero_term :
        -(Polynomial.C ((-1 : ℝ) ^ (k - 0) * (Nat.choose k 0 : ℝ) * (n.descFactorial 0 : ℝ)) *
          Polynomial.X ^ (n - 0)) =
        Polynomial.C ((-1 : ℝ) ^ (k + 1 - 0) * (Nat.choose (k + 1) 0 : ℝ) *
          (n.descFactorial 0 : ℝ)) * Polynomial.X ^ (n - 0) := by
      simp only [Nat.sub_zero, Nat.choose_zero_right, Nat.descFactorial_zero, Nat.cast_one,
        mul_one, pow_succ, map_mul, map_neg, map_one]
      ring
    have hlast_term :
        Polynomial.C ((-1 : ℝ) ^ (k - k) * (Nat.choose k k : ℝ) *
          (n.descFactorial (k + 1) : ℝ)) * Polynomial.X ^ (n - (k + 1)) =
        Polynomial.C ((-1 : ℝ) ^ (k + 1 - (k + 1)) * (Nat.choose (k + 1) (k + 1) : ℝ) *
          (n.descFactorial (k + 1) : ℝ)) * Polynomial.X ^ (n - (k + 1)) := by
      simp only [Nat.sub_self, Nat.choose_self]
    calc (∑ i ∈ Finset.range k, Polynomial.C ((-1 : ℝ) ^ (k - i) * ↑(k.choose i) *
            ↑(n.descFactorial (i + 1))) * Polynomial.X ^ (n - (i + 1))) +
          Polynomial.C ((-1 : ℝ) ^ (k - k) * ↑(k.choose k) *
            ↑(n.descFactorial (k + 1))) * Polynomial.X ^ (n - (k + 1)) -
          ((∑ i ∈ Finset.range k, Polynomial.C ((-1 : ℝ) ^ (k - (i + 1)) * ↑(k.choose (i + 1)) *
            ↑(n.descFactorial (i + 1))) * Polynomial.X ^ (n - (i + 1))) +
          Polynomial.C ((-1 : ℝ) ^ (k - 0) * ↑(k.choose 0) *
            ↑(n.descFactorial 0)) * Polynomial.X ^ (n - 0))
        = ((∑ i ∈ Finset.range k, Polynomial.C ((-1 : ℝ) ^ (k - i) * ↑(k.choose i) *
            ↑(n.descFactorial (i + 1))) * Polynomial.X ^ (n - (i + 1))) -
          (∑ i ∈ Finset.range k, Polynomial.C ((-1 : ℝ) ^ (k - (i + 1)) * ↑(k.choose (i + 1)) *
            ↑(n.descFactorial (i + 1))) * Polynomial.X ^ (n - (i + 1)))) +
          Polynomial.C ((-1 : ℝ) ^ (k - k) * ↑(k.choose k) *
            ↑(n.descFactorial (k + 1))) * Polynomial.X ^ (n - (k + 1)) +
          -(Polynomial.C ((-1 : ℝ) ^ (k - 0) * ↑(k.choose 0) *
            ↑(n.descFactorial 0)) * Polynomial.X ^ (n - 0)) := by ring
      _ = (∑ i ∈ Finset.range k, Polynomial.C ((-1 : ℝ) ^ (k + 1 - (i + 1)) *
            ↑((k + 1).choose (i + 1)) * ↑(n.descFactorial (i + 1))) * Polynomial.X ^ (n - (i + 1))) +
          Polynomial.C ((-1 : ℝ) ^ (k + 1 - (k + 1)) * ↑((k + 1).choose (k + 1)) *
            ↑(n.descFactorial (k + 1))) * Polynomial.X ^ (n - (k + 1)) +
          Polynomial.C ((-1 : ℝ) ^ (k + 1 - 0) * ↑((k + 1).choose 0) *
            ↑(n.descFactorial 0)) * Polynomial.X ^ (n - 0) := by
          rw [hmid, hlast_term, hzero_term]

private lemma rodPoly_self (n : ℕ) :
    rodPoly n n = Polynomial.C (n.factorial : ℝ) * OMA.S_mo_161217.laguerrePoly n := by
  rw [rodPoly_eq_rodFormula n n le_rfl, rodFormula, OMA.S_mo_161217.laguerrePoly, Finset.mul_sum]
  rw [← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have h1 : n + 1 - 1 - j = n - j := by omega
  have h2 : n - (n - j) = j := Nat.sub_sub_self hjn
  rw [h1, h2, Nat.choose_symm hjn, ← mul_assoc, ← map_mul]
  congr 2
  have hdesc : (n.descFactorial (n - j) : ℝ) * (j.factorial : ℝ) = (n.factorial : ℝ) := by
    exact_mod_cast (by
      have := Nat.factorial_mul_descFactorial (n := n) (k := n - j) (Nat.sub_le n j)
      simpa [h2, mul_comm] using this : n.descFactorial (n - j) * j.factorial = n.factorial)
  have hjf : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  field_simp
  rw [← hdesc]
  ring

private lemma rodPoly_eval_zero {n k : ℕ} (hk : k < n) :
    (rodPoly n k).eval 0 = 0 := by
  rw [rodPoly_eq_rodFormula n k hk.le, rodFormula, eval_finsetSum]
  refine Finset.sum_eq_zero fun i hi => ?_
  have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hni : n - i ≠ 0 := by omega
  simp [eval_mul, eval_pow, eval_X, zero_pow hni]

private lemma hasDerivAt_poly_mul_exp (P : Polynomial ℝ) (x : ℝ) :
    HasDerivAt (fun t => P.eval t * Real.exp (-t))
      ((P.derivative - P).eval x * Real.exp (-x)) x := by
  have h1 : HasDerivAt (fun t => P.eval t) (P.derivative.eval x) x := P.hasDerivAt x
  have h2 : HasDerivAt (fun t => Real.exp (-t)) (-Real.exp (-x)) x := by
    simpa using (hasDerivAt_neg x).exp
  have hmul := h1.mul h2
  have heq : P.derivative.eval x * Real.exp (-x) + P.eval x * (-Real.exp (-x)) =
      (P.derivative - P).eval x * Real.exp (-x) := by
    rw [eval_sub]
    ring
  rwa [heq] at hmul

private lemma tendsto_poly_mul_exp_neg (P : Polynomial ℝ) :
    Tendsto (fun x : ℝ => P.eval x * Real.exp (-x)) atTop (nhds 0) := by
  have hrew : (fun x : ℝ => P.eval x * Real.exp (-x)) =
      fun x => ∑ k ∈ Finset.range (P.natDegree + 1), P.coeff k * (x ^ k * Real.exp (-x)) := by
    ext x
    rw [Polynomial.eval_eq_sum_range, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => by ring
  rw [hrew]
  have hsum : Tendsto (fun x : ℝ => ∑ k ∈ Finset.range (P.natDegree + 1),
      P.coeff k * (x ^ k * Real.exp (-x))) atTop
      (nhds (∑ _k ∈ Finset.range (P.natDegree + 1), (0 : ℝ))) := by
    refine tendsto_finsetSum _ fun k _ => ?_
    simpa using (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).const_mul (P.coeff k)
  simpa using hsum

private lemma exists_deriv_eq_zero_Ioi {g g' : ℝ → ℝ} {a : ℝ}
    (hderiv : ∀ x, HasDerivAt g (g' x) x) (hga : g a = 0)
    (htend : Tendsto g atTop (nhds 0)) :
    ∃ c > a, g' c = 0 := by
  by_cases hall : ∀ x > a, g x = 0
  · refine ⟨a + 1, by linarith, ?_⟩
    have hev : g =ᶠ[𝓝 (a + 1)] fun _ => 0 := by
      filter_upwards [isOpen_Ioi.mem_nhds (by linarith : a < a + 1)] with x hx
      exact hall x hx
    exact (hderiv (a + 1)).unique (hasDerivAt_const (a + 1) (0 : ℝ) |>.congr_of_eventuallyEq hev)
  · push Not at hall
    obtain ⟨b, hba, hgb_ne⟩ := hall
    suffices hpos : ∀ {f f' : ℝ → ℝ}, (∀ x, HasDerivAt f (f' x) x) → f a = 0 →
        Tendsto f atTop (nhds 0) → 0 < f b → ∃ c > a, f' c = 0 by
      rcases lt_or_gt_of_ne hgb_ne with hlt | hgt
      · obtain ⟨c, hca, hc⟩ := hpos (f := fun x => -g x) (f' := fun x => -g' x)
          (fun x => (hderiv x).neg) (by simp [hga]) (by simpa using htend.neg) (neg_pos.mpr hlt)
        exact ⟨c, hca, neg_eq_zero.mp hc⟩
      · exact hpos hderiv hga htend hgt
    intro f f' hfd hfa hft hfb
    have hcont : Continuous f := continuous_iff_continuousAt.mpr fun x => (hfd x).continuousAt
    have hev_lt : ∀ᶠ x in atTop, f x < f b / 2 :=
      hft.eventually (gt_mem_nhds (half_pos hfb))
    rw [Filter.eventually_atTop] at hev_lt
    obtain ⟨R₀, hR₀⟩ := hev_lt
    let R : ℝ := max (b + 1) R₀
    have hbR : b < R := lt_of_lt_of_le (by linarith) (le_max_left _ _)
    have haR : a ≤ R := le_trans hba.le hbR.le
    have hR_lt : f R < f b / 2 := hR₀ R (le_max_right _ _)
    obtain ⟨c, hcIcc, hcmax⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr haR) hcont.continuousOn
    have hfb_le : f b ≤ f c := hcmax ⟨hba.le, hbR.le⟩
    have hca : a < c := by
      rcases eq_or_lt_of_le hcIcc.1 with rfl | hlt
      · linarith
      · exact hlt
    have hcR : c < R := by
      rcases eq_or_lt_of_le hcIcc.2 with rfl | hlt
      · linarith
      · exact hlt
    have hloc : IsLocalMax f c := by
      refine Filter.mem_of_superset (Icc_mem_nhds hca hcR) fun x hx => ?_
      exact hcmax hx
    exact ⟨c, hca, hloc.hasDerivAt_eq_zero (hfd c)⟩

private lemma exists_strictMono_roots_rodPoly (n : ℕ) :
    ∀ k ≤ n, ∃ r : Fin k → ℝ, StrictMono r ∧ (∀ i, 0 < r i) ∧ ∀ i, (rodPoly n k).eval (r i) = 0
  | 0, _ => ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  | k + 1, hk => by
    obtain ⟨r, hr_mono, hr_pos, hr_root⟩ := exists_strictMono_roots_rodPoly n k (Nat.le_of_succ_le hk)
    let pts : Fin (k + 1) → ℝ := Fin.cases 0 r
    have hpts_mono : StrictMono pts := by
      intro i j
      refine Fin.cases ?_ (fun i' => ?_) i
      · refine Fin.cases ?_ (fun j' => ?_) j
        · intro hij; exact absurd hij (lt_irrefl _)
        · intro _; exact hr_pos j'
      · refine Fin.cases ?_ (fun j' => ?_) j
        · intro hij; exact absurd hij (Nat.not_lt_zero _)
        · intro hij; exact hr_mono (Fin.succ_lt_succ_iff.mp hij)
    let g : ℝ → ℝ := fun x => (rodPoly n k).eval x * Real.exp (-x)
    have hg_deriv : ∀ x, HasDerivAt g ((rodPoly n (k + 1)).eval x * Real.exp (-x)) x := fun x => by
      simpa [rodPoly] using hasDerivAt_poly_mul_exp (rodPoly n k) x
    have hg_zero : ∀ j : Fin (k + 1), g (pts j) = 0 := by
      refine Fin.cases ?_ (fun i => ?_)
      · simp [g, pts, rodPoly_eval_zero (Nat.lt_of_succ_le hk)]
      · simp [g, pts, hr_root i]
    have hbetween : ∀ i : Fin k, ∃ c ∈ Set.Ioo (pts i.castSucc) (pts i.succ),
        (rodPoly n (k + 1)).eval c = 0 := by
      intro i
      have hlt : pts i.castSucc < pts i.succ := hpts_mono (Fin.castSucc_lt_succ (i := i))
      have hcont : ContinuousOn g (Set.Icc (pts i.castSucc) (pts i.succ)) :=
        (continuous_iff_continuousAt.mpr fun x => (hg_deriv x).continuousAt).continuousOn
      obtain ⟨c, hc, hcd⟩ := exists_hasDerivAt_eq_zero hlt hcont
        (by rw [hg_zero i.castSucc, hg_zero i.succ])
        (fun x _ => hg_deriv x)
      exact ⟨c, hc, (mul_eq_zero.mp hcd).resolve_right (Real.exp_pos _).ne'⟩
    have hlast : ∃ c > pts (Fin.last k), (rodPoly n (k + 1)).eval c = 0 := by
      obtain ⟨c, hc, hcd⟩ := exists_deriv_eq_zero_Ioi hg_deriv (hg_zero (Fin.last k))
        (tendsto_poly_mul_exp_neg (rodPoly n k))
      exact ⟨c, hc, (mul_eq_zero.mp hcd).resolve_right (Real.exp_pos _).ne'⟩
    classical
    let s : Fin (k + 1) → ℝ := Fin.lastCases hlast.choose (fun i => (hbetween i).choose)
    have hs_lt : ∀ i : Fin k, pts i.castSucc < s i.castSucc ∧ s i.castSucc < pts i.succ := fun i => by
      simp only [s, Fin.lastCases_castSucc]
      exact (hbetween i).choose_spec.1
    have hs_last : pts (Fin.last k) < s (Fin.last k) := by
      simp only [s, Fin.lastCases_last]
      exact hlast.choose_spec.1
    have hs_mono : StrictMono s := by
      intro i j
      refine Fin.lastCases ?_ (fun i' => ?_) i
      · intro hij; exact absurd hij (not_lt.mpr (Fin.le_last j))
      · refine Fin.lastCases ?_ (fun j' => ?_) j
        · intro _; exact (hs_lt i').2.trans_le (hpts_mono.monotone (Fin.le_last _)) |>.trans hs_last
        · intro hij
          have hij' : i' < j' := Fin.castSucc_lt_castSucc_iff.mp hij
          have hle : i'.succ ≤ j'.castSucc := by
            rw [Fin.le_iff_val_le_val]
            simp only [Fin.val_succ, Fin.val_castSucc]
            exact Nat.succ_le_of_lt (Fin.lt_def.mp hij')
          exact (hs_lt i').2.trans_le (hpts_mono.monotone hle) |>.trans (hs_lt j').1
    have hs_pos : ∀ j : Fin (k + 1), 0 < s j := by
      refine Fin.lastCases ?_ (fun i => ?_)
      · exact (hpts_mono.monotone (Fin.zero_le (Fin.last k))).trans_lt hs_last
      · exact (hpts_mono.monotone (Fin.zero_le i.castSucc)).trans_lt (hs_lt i).1
    have hs_root : ∀ j : Fin (k + 1), (rodPoly n (k + 1)).eval (s j) = 0 := by
      refine Fin.lastCases ?_ (fun i => ?_)
      · simp only [s, Fin.lastCases_last]
        exact hlast.choose_spec.2
      · simp only [s, Fin.lastCases_castSucc]
        exact (hbetween i).choose_spec.2
    exact ⟨s, hs_mono, hs_pos, hs_root⟩

private lemma laguerrePoly_roots_spec (n : ℕ) (_hn : 1 ≤ n) :
    (OMA.S_mo_161217.laguerrePoly n).roots.toFinset.card = n ∧
    (OMA.S_mo_161217.laguerrePoly n).roots.card = n ∧
    (OMA.S_mo_161217.laguerrePoly n).roots.Nodup ∧
    ∀ x ∈ (OMA.S_mo_161217.laguerrePoly n).roots.toFinset,
      0 < x ∧ (OMA.S_mo_161217.laguerrePoly n).derivative.eval x ≠ 0 := by
  obtain ⟨r, hr_mono, hr_pos, hr_root⟩ := exists_strictMono_roots_rodPoly n n le_rfl
  have hfac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hL_root : ∀ i : Fin n, (OMA.S_mo_161217.laguerrePoly n).eval (r i) = 0 := fun i => by
    have h1 := hr_root i
    rw [rodPoly_self, eval_mul, eval_C] at h1
    exact (mul_eq_zero.mp h1).resolve_left hfac
  let S : Finset ℝ := Finset.univ.image r
  have hS_card : S.card = n := by
    rw [Finset.card_image_of_injective _ hr_mono.injective, Finset.card_fin]
  have hS_sub : S ⊆ (OMA.S_mo_161217.laguerrePoly n).roots.toFinset := by
    intro x hx
    rw [Finset.mem_image] at hx
    obtain ⟨i, _, rfl⟩ := hx
    rw [Multiset.mem_toFinset, Polynomial.mem_roots (laguerrePoly_ne_zero n), Polynomial.IsRoot]
    exact hL_root i
  have hle1 : (OMA.S_mo_161217.laguerrePoly n).roots.toFinset.card ≤
      (OMA.S_mo_161217.laguerrePoly n).roots.card :=
    Multiset.toFinset_card_le _
  have hle2 : (OMA.S_mo_161217.laguerrePoly n).roots.card ≤ n := by
    calc (OMA.S_mo_161217.laguerrePoly n).roots.card
        ≤ (OMA.S_mo_161217.laguerrePoly n).natDegree :=
          Polynomial.card_roots' (OMA.S_mo_161217.laguerrePoly n)
      _ = n := laguerrePoly_natDegree n
  have hS_le : n ≤ (OMA.S_mo_161217.laguerrePoly n).roots.toFinset.card := by
    calc n = S.card := hS_card.symm
      _ ≤ (OMA.S_mo_161217.laguerrePoly n).roots.toFinset.card := Finset.card_le_card hS_sub
  have hfin_card : (OMA.S_mo_161217.laguerrePoly n).roots.toFinset.card = n :=
    le_antisymm (hle1.trans hle2) hS_le
  have hms_card : (OMA.S_mo_161217.laguerrePoly n).roots.card = n :=
    le_antisymm hle2 (by calc n = (OMA.S_mo_161217.laguerrePoly n).roots.toFinset.card := hfin_card.symm
      _ ≤ (OMA.S_mo_161217.laguerrePoly n).roots.card := hle1)
  have hS_eq : S = (OMA.S_mo_161217.laguerrePoly n).roots.toFinset :=
    Finset.eq_of_subset_of_card_le hS_sub (by rw [hfin_card, hS_card])
  have hnodup : (OMA.S_mo_161217.laguerrePoly n).roots.Nodup := by
    have hcard_eq : (OMA.S_mo_161217.laguerrePoly n).roots.dedup.card =
        (OMA.S_mo_161217.laguerrePoly n).roots.card := by
      change (OMA.S_mo_161217.laguerrePoly n).roots.toFinset.card = _
      rw [hfin_card, hms_card]
    exact (Multiset.dedup_eq_self).mp (Multiset.eq_of_le_of_card_le (Multiset.dedup_le _) hcard_eq.ge)
  refine ⟨hfin_card, hms_card, hnodup, fun x hx => ⟨?_, ?_⟩⟩
  · rw [← hS_eq, Finset.mem_image] at hx
    obtain ⟨i, _, rfl⟩ := hx
    exact hr_pos i
  · intro hderiv0
    have hroot : (OMA.S_mo_161217.laguerrePoly n).IsRoot x :=
      (Polynomial.mem_roots (laguerrePoly_ne_zero n)).mp (Multiset.mem_toFinset.mp hx)
    obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr hroot
    have hq_root : q.IsRoot x := by
      have hd := congrArg Polynomial.derivative hq
      simp only [derivative_mul, derivative_sub, derivative_X, derivative_C, sub_zero, one_mul] at hd
      have hev := congrArg (Polynomial.eval x) hd
      simp only [eval_add, eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul, add_zero] at hev
      rw [Polynomial.IsRoot, ← hev, hderiv0]
    obtain ⟨r', hr'⟩ := Polynomial.dvd_iff_isRoot.mpr hq_root
    have hdvd2 : (Polynomial.X - Polynomial.C x) ^ 2 ∣ OMA.S_mo_161217.laguerrePoly n := by
      refine ⟨r', ?_⟩
      rw [hq, hr', sq]
      ring
    have hmult : 2 ≤ (OMA.S_mo_161217.laguerrePoly n).rootMultiplicity x :=
      (Polynomial.le_rootMultiplicity_iff (laguerrePoly_ne_zero n)).mpr hdvd2
    have hcount : (OMA.S_mo_161217.laguerrePoly n).roots.count x ≤ 1 :=
      Multiset.nodup_iff_count_le_one.mp hnodup x
    rw [Polynomial.count_roots] at hcount
    omega

/-! ### Part 2: Vieta lower bound on the largest root of `L_n` -/

private lemma exists_large_laguerre_root (n : ℕ) (hn : 1 ≤ n) :
    ∃ r ∈ (OMA.S_mo_161217.laguerrePoly n).roots.toFinset, (n : ℝ) ≤ r := by
  obtain ⟨hfin_card, hms_card, _, _⟩ := laguerrePoly_roots_spec n hn
  have hsplits : (OMA.S_mo_161217.laguerrePoly n).Splits := by
    rw [Polynomial.splits_iff_card_roots, hms_card, laguerrePoly_natDegree]
  have hvieta := hsplits.nextCoeff_eq_neg_sum_roots_mul_leadingCoeff
  rw [laguerrePoly_nextCoeff hn] at hvieta
  have hlc : (OMA.S_mo_161217.laguerrePoly n).leadingCoeff ≠ 0 :=
    Polynomial.leadingCoeff_ne_zero.mpr (laguerrePoly_ne_zero n)
  have hsum : (OMA.S_mo_161217.laguerrePoly n).roots.sum = (n : ℝ) ^ 2 := by
    have h1 : (-(n : ℝ) ^ 2) * (OMA.S_mo_161217.laguerrePoly n).leadingCoeff =
        (-(OMA.S_mo_161217.laguerrePoly n).roots.sum) *
          (OMA.S_mo_161217.laguerrePoly n).leadingCoeff := by
      linarith [hvieta]
    have h2 := mul_right_cancel₀ hlc h1
    linarith
  by_contra hall
  push Not at hall
  have hlt : (OMA.S_mo_161217.laguerrePoly n).roots.sum <
      ((OMA.S_mo_161217.laguerrePoly n).roots.card : ℝ) * (n : ℝ) := by
    have hne : (OMA.S_mo_161217.laguerrePoly n).roots ≠ 0 := by
      intro h0
      rw [h0, Multiset.card_zero] at hms_card
      omega
    have hbound : ∀ x ∈ (OMA.S_mo_161217.laguerrePoly n).roots, x < (n : ℝ) := fun x hx =>
      hall x (Multiset.mem_toFinset.mpr hx)
    have hms_lt : ∀ s : Multiset ℝ, s ≠ 0 → (∀ x ∈ s, x < (n : ℝ)) →
        s.sum < (s.card : ℝ) * (n : ℝ) := by
      intro s
      induction s using Multiset.induction_on with
      | empty => intro h; exact absurd rfl h
      | @cons a t ih =>
        intro _ hlt_all
        have ha : a < (n : ℝ) := hlt_all a (Multiset.mem_cons_self a t)
        rw [Multiset.sum_cons, Multiset.card_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
        by_cases ht : t = 0
        · subst ht; simp [ha]
        · have ht_lt := ih ht fun x hx => hlt_all x (Multiset.mem_cons_of_mem hx)
          linarith
    exact hms_lt _ hne hbound
  rw [hsum, hms_card] at hlt
  nlinarith

/-! ### Part 3: Smooth bump construction with divergent Gauss-Laguerre error -/

private noncomputable def laguerreWeight (n : ℕ) (x : ℝ) : ℝ :=
  1 / (x * ((OMA.S_mo_161217.laguerrePoly n).derivative.eval x) ^ 2)

private lemma laguerreWeight_pos {n : ℕ} (hn : 1 ≤ n)
    {x : ℝ} (hx : x ∈ (OMA.S_mo_161217.laguerrePoly n).roots.toFinset) :
    0 < laguerreWeight n x := by
  obtain ⟨hxpos, hderiv⟩ := (laguerrePoly_roots_spec n hn).2.2.2 x hx
  unfold laguerreWeight
  positivity

private noncomputable def seqPair : ℕ → ℕ × ℝ
  | 0 =>
    let r := (exists_large_laguerre_root 1 le_rfl).choose
    (1, r)
  | k + 1 =>
    let prev := seqPair k
    let m := max (prev.1 + 1) (Nat.ceil (prev.2 + 2))
    let r := (exists_large_laguerre_root m (by omega)).choose
    (m, r)

private noncomputable def nSeq (k : ℕ) : ℕ := (seqPair k).1
private noncomputable def rSeq (k : ℕ) : ℝ := (seqPair k).2

private lemma nSeq_ge_one (k : ℕ) : 1 ≤ nSeq k := by
  cases k with
  | zero => exact le_rfl
  | succ k =>
    simp only [nSeq, seqPair]
    omega

private lemma rSeq_mem (k : ℕ) :
    rSeq k ∈ (OMA.S_mo_161217.laguerrePoly (nSeq k)).roots.toFinset := by
  cases k with
  | zero => exact (exists_large_laguerre_root 1 le_rfl).choose_spec.1
  | succ k =>
    exact (exists_large_laguerre_root
      (max ((seqPair k).1 + 1) (Nat.ceil ((seqPair k).2 + 2))) (by omega)).choose_spec.1

private lemma nSeq_strictMono : StrictMono nSeq := by
  refine strictMono_nat_of_lt_succ fun k => ?_
  simp only [nSeq, seqPair]
  omega

private lemma rSeq_zero_ge_one : 1 ≤ rSeq 0 := by
  simpa [rSeq, seqPair] using (exists_large_laguerre_root 1 le_rfl).choose_spec.2

private lemma rSeq_step (k : ℕ) : rSeq k + 2 ≤ rSeq (k + 1) := by
  have h1 := (exists_large_laguerre_root
    (max ((seqPair k).1 + 1) (Nat.ceil ((seqPair k).2 + 2))) (by omega)).choose_spec.2
  have h2 : (rSeq k + 2 : ℝ) ≤ (Nat.ceil (rSeq k + 2) : ℝ) := Nat.le_ceil _
  have h3 : (Nat.ceil (rSeq k + 2) : ℝ) ≤
      ((max ((seqPair k).1 + 1) (Nat.ceil ((seqPair k).2 + 2)) : ℕ) : ℝ) := by
    exact_mod_cast le_max_right ((seqPair k).1 + 1) (Nat.ceil ((seqPair k).2 + 2))
  exact h2.trans (h3.trans h1)

private lemma rSeq_ge_one (k : ℕ) : 1 ≤ rSeq k := by
  induction k with
  | zero => exact rSeq_zero_ge_one
  | succ k ih => linarith [rSeq_step k]

private lemma rSeq_sep {i j : ℕ} (hij : i ≠ j) : 2 ≤ |rSeq i - rSeq j| := by
  have hmono : ∀ a b : ℕ, a < b → rSeq a + 2 ≤ rSeq b := by
    intro a b hab
    induction b with
    | zero => omega
    | succ b ih =>
      rcases eq_or_lt_of_le (Nat.le_of_lt_succ hab) with rfl | hlt
      · exact rSeq_step a
      · linarith [ih hlt, rSeq_step b]
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · have h := hmono i j hlt
    rw [abs_sub_comm, abs_of_nonneg (by linarith)]
    linarith
  · have h := hmono j i hgt
    rw [abs_of_nonneg (by linarith)]
    linarith

private noncomputable def heightSeq (k : ℕ) : ℝ :=
  ((k + 1 : ℕ) : ℝ) / laguerreWeight (nSeq k) (rSeq k)

private lemma heightSeq_pos (k : ℕ) : 0 < heightSeq k :=
  div_pos (by positivity) (laguerreWeight_pos (nSeq_ge_one k) (rSeq_mem k))

private noncomputable def deltaSeq (k : ℕ) : ℝ :=
  min (1 / 4 : ℝ) (1 / ((2 : ℝ) ^ (k + 3) * (heightSeq k + 1)))

private lemma deltaSeq_pos (k : ℕ) : 0 < deltaSeq k := by
  have hH : 0 < heightSeq k := heightSeq_pos k
  exact lt_min (by norm_num) (by positivity)

private lemma deltaSeq_le_quarter (k : ℕ) : deltaSeq k ≤ 1 / 4 :=
  min_le_left _ _

private noncomputable def bumpSeq (k : ℕ) : ContDiffBump (rSeq k) :=
  ⟨deltaSeq k / 2, deltaSeq k, half_pos (deltaSeq_pos k), half_lt_self (deltaSeq_pos k)⟩

private noncomputable def termFn (k : ℕ) (x : ℝ) : ℝ :=
  heightSeq k * bumpSeq k x

private noncomputable def counterexampleFn (x : ℝ) : ℝ :=
  ∑' k : ℕ, termFn k x

private lemma termFn_nonneg (k : ℕ) (x : ℝ) : 0 ≤ termFn k x :=
  mul_nonneg (heightSeq_pos k).le (bumpSeq k).nonneg

private lemma termFn_eq_zero_of_dist (k : ℕ) {x : ℝ} (hdist : 1 / 4 ≤ |x - rSeq k|) :
    termFn k x = 0 := by
  have hzero : bumpSeq k x = 0 := by
    apply (bumpSeq k).zero_of_le_dist
    rw [Real.dist_eq]
    exact (deltaSeq_le_quarter k).trans hdist
  simp [termFn, hzero]

private lemma termFn_eq_zero_of_ne {k₀ k : ℕ} (hk : k ≠ k₀) {x : ℝ}
    (hx : |x - rSeq k₀| < 3 / 2) : termFn k x = 0 := by
  apply termFn_eq_zero_of_dist k
  have hsep : 2 ≤ |rSeq k₀ - rSeq k| := rSeq_sep hk.symm
  have htri : |rSeq k₀ - rSeq k| ≤ |x - rSeq k₀| + |x - rSeq k| := by
    have : rSeq k₀ - rSeq k = (x - rSeq k) - (x - rSeq k₀) := by ring
    rw [this]
    linarith [abs_sub (x - rSeq k) (x - rSeq k₀)]
  linarith

private lemma counterexampleFn_eq_termFn_near {x₀ : ℝ} {k₀ : ℕ} (hx₀ : |x₀ - rSeq k₀| < 1) :
    counterexampleFn =ᶠ[𝓝 x₀] termFn k₀ := by
  filter_upwards [Metric.ball_mem_nhds x₀ (by norm_num : (0 : ℝ) < 1 / 2)] with y hy
  rw [Metric.mem_ball, Real.dist_eq] at hy
  have hyk₀ : |y - rSeq k₀| < 3 / 2 := by
    have : y - rSeq k₀ = (y - x₀) + (x₀ - rSeq k₀) := by ring
    rw [this]
    linarith [abs_add_le (y - x₀) (x₀ - rSeq k₀)]
  exact tsum_eq_single k₀ fun k hk => termFn_eq_zero_of_ne hk hyk₀

private lemma counterexampleFn_eq_zero_near {x₀ : ℝ} (hx₀ : ∀ k : ℕ, 1 ≤ |x₀ - rSeq k|) :
    counterexampleFn =ᶠ[𝓝 x₀] 0 := by
  filter_upwards [Metric.ball_mem_nhds x₀ (by norm_num : (0 : ℝ) < 1 / 2)] with y hy
  rw [Metric.mem_ball, Real.dist_eq] at hy
  change ∑' k : ℕ, termFn k y = 0
  have h0 : ∀ k : ℕ, termFn k y = 0 := fun k => by
    apply termFn_eq_zero_of_dist k
    have h1 := hx₀ k
    have htri : |x₀ - rSeq k| ≤ |y - x₀| + |y - rSeq k| := by
      have : x₀ - rSeq k = (y - rSeq k) - (y - x₀) := by ring
      rw [this]
      linarith [abs_sub (y - rSeq k) (y - x₀)]
    linarith
  simp [h0]

private lemma counterexampleFn_contDiff : ContDiff ℝ (⊤ : ℕ∞) counterexampleFn := by
  rw [contDiff_iff_contDiffAt]
  intro x₀
  by_cases hex : ∃ k₀ : ℕ, |x₀ - rSeq k₀| < 1
  · obtain ⟨k₀, hk₀⟩ := hex
    have hsmooth : ContDiff ℝ (⊤ : ℕ∞) (termFn k₀) :=
      contDiff_const.mul ((bumpSeq k₀).contDiff (n := (⊤ : ℕ∞)))
    exact hsmooth.contDiffAt.congr_of_eventuallyEq (counterexampleFn_eq_termFn_near hk₀)
  · push Not at hex
    exact contDiffAt_const.congr_of_eventuallyEq (counterexampleFn_eq_zero_near hex)

private lemma counterexampleFn_nonneg (x : ℝ) : 0 ≤ counterexampleFn x :=
  tsum_nonneg fun k => termFn_nonneg k x

private lemma counterexampleFn_at_rSeq (k : ℕ) :
    counterexampleFn (rSeq k) = heightSeq k := by
  have heq : counterexampleFn (rSeq k) = termFn k (rSeq k) :=
    tsum_eq_single k fun j hj => termFn_eq_zero_of_ne hj (by simp)
  rw [heq, termFn]
  have h1 : bumpSeq k (rSeq k) = 1 :=
    (bumpSeq k).one_of_mem_closedBall (Metric.mem_closedBall_self (half_pos (deltaSeq_pos k)).le)
  rw [h1, mul_one]

private lemma termFn_mul_exp_integrable (k : ℕ) :
    IntegrableOn (fun x => termFn k x * Real.exp (-x)) (Set.Ioi 0) volume := by
  have hcont : Continuous (fun x => termFn k x * Real.exp (-x)) :=
    (continuous_const.mul (bumpSeq k).continuous).mul (by fun_prop)
  have hsupp : HasCompactSupport (fun x => termFn k x * Real.exp (-x)) :=
    ((bumpSeq k).hasCompactSupport.mul_left).mul_right
  exact (hcont.integrable_of_hasCompactSupport hsupp).integrableOn

private lemma termFn_mul_exp_integral_le (k : ℕ) :
    ∫ x in Set.Ioi (0 : ℝ), termFn k x * Real.exp (-x) ≤ (1 / 2 : ℝ) ^ (k + 2) := by
  have hsub : Set.Icc (rSeq k - deltaSeq k) (rSeq k + deltaSeq k) ⊆ Set.Ioi (0 : ℝ) := by
    intro x hx
    have h1 := rSeq_ge_one k
    have h2 := deltaSeq_le_quarter k
    change 0 < x
    linarith [hx.1]
  have hzero_out : ∀ x ∈ Set.Ioi (0 : ℝ),
      x ∉ Set.Icc (rSeq k - deltaSeq k) (rSeq k + deltaSeq k) →
      termFn k x * Real.exp (-x) = 0 := by
    intro x _ hx
    have hdist : deltaSeq k ≤ |x - rSeq k| := by
      simp only [Set.mem_Icc, not_and_or, not_le] at hx
      have hdpos := deltaSeq_pos k
      rcases hx with hlt | hgt
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith
    have hb0 : bumpSeq k x = 0 := (bumpSeq k).zero_of_le_dist (by rw [Real.dist_eq]; exact hdist)
    simp [termFn, hb0]
  have heq : ∫ x in Set.Ioi (0 : ℝ), termFn k x * Real.exp (-x) =
      ∫ x in Set.Icc (rSeq k - deltaSeq k) (rSeq k + deltaSeq k), termFn k x * Real.exp (-x) := by
    have hind : ∫ x in Set.Ioi (0 : ℝ), termFn k x * Real.exp (-x) =
        ∫ x in Set.Ioi (0 : ℝ),
          Set.indicator (Set.Icc (rSeq k - deltaSeq k) (rSeq k + deltaSeq k))
            (fun x => termFn k x * Real.exp (-x)) x := by
      refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
      by_cases hm : x ∈ Set.Icc (rSeq k - deltaSeq k) (rSeq k + deltaSeq k)
      · rw [Set.indicator_of_mem hm]
      · rw [Set.indicator_of_notMem hm, hzero_out x hx hm]
    rw [hind, setIntegral_indicator measurableSet_Icc, Set.inter_eq_right.mpr hsub]
  rw [heq]
  have hmono : ∫ x in Set.Icc (rSeq k - deltaSeq k) (rSeq k + deltaSeq k),
        termFn k x * Real.exp (-x) ≤
      ∫ _x in Set.Icc (rSeq k - deltaSeq k) (rSeq k + deltaSeq k), heightSeq k := by
    refine setIntegral_mono_on (termFn_mul_exp_integrable k |>.mono_set hsub)
      (integrableOn_const (hs := measure_Icc_lt_top.ne)) measurableSet_Icc fun x hx => ?_
    have hxpos : 0 < x := hsub hx
    have hexp : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hterm : termFn k x ≤ heightSeq k := by
      unfold termFn
      exact mul_le_of_le_one_right (heightSeq_pos k).le (bumpSeq k).le_one
    exact (mul_le_of_le_one_right (termFn_nonneg k x) hexp).trans hterm
  have hconst : ∫ _x in Set.Icc (rSeq k - deltaSeq k) (rSeq k + deltaSeq k), heightSeq k =
      heightSeq k * (2 * deltaSeq k) := by
    rw [setIntegral_const, Measure.real, Real.volume_Icc, smul_eq_mul]
    have hdiff : rSeq k + deltaSeq k - (rSeq k - deltaSeq k) = 2 * deltaSeq k := by ring
    rw [hdiff, ENNReal.toReal_ofReal (by linarith [deltaSeq_pos k]), mul_comm]
  have hdel : deltaSeq k ≤ 1 / ((2 : ℝ) ^ (k + 3) * (heightSeq k + 1)) := min_le_right _ _
  have hfinal : heightSeq k * (2 * deltaSeq k) ≤ (1 / 2 : ℝ) ^ (k + 2) := by
    have hH : 0 < heightSeq k := heightSeq_pos k
    have h1 : heightSeq k * (2 * deltaSeq k) ≤
        heightSeq k * (2 * (1 / ((2 : ℝ) ^ (k + 3) * (heightSeq k + 1)))) := by
      gcongr
    have h2 : heightSeq k * (2 * (1 / ((2 : ℝ) ^ (k + 3) * (heightSeq k + 1)))) ≤
        (1 / 2 : ℝ) ^ (k + 2) := by
      rw [one_div_pow]
      have hden1 : (0 : ℝ) < (2 : ℝ) ^ (k + 3) * (heightSeq k + 1) := by positivity
      have hden2 : (0 : ℝ) < (2 : ℝ) ^ (k + 2) := by positivity
      have hpow : (2 : ℝ) ^ (k + 3) = 2 * (2 : ℝ) ^ (k + 2) := by rw [pow_succ]; ring
      rw [hpow]
      have hfrac : heightSeq k * (2 * (1 / (2 * (2 : ℝ) ^ (k + 2) * (heightSeq k + 1)))) =
          (heightSeq k / (heightSeq k + 1)) * (1 / (2 : ℝ) ^ (k + 2)) := by
        field_simp
      rw [hfrac]
      have hle1 : heightSeq k / (heightSeq k + 1) ≤ 1 := by
        rw [div_le_one (by linarith)]
        linarith
      simpa using mul_le_mul_of_nonneg_right hle1 (by positivity : (0 : ℝ) ≤ 1 / (2 : ℝ) ^ (k + 2))
    exact h1.trans h2
  exact hmono.trans (hconst.le.trans hfinal)

private lemma counterexampleFn_mul_exp_integrable_and_le :
    IntegrableOn (fun x => counterexampleFn x * Real.exp (-x)) (Set.Ioi 0) volume ∧
    ∫ x in Set.Ioi (0 : ℝ), counterexampleFn x * Real.exp (-x) ≤ 1 / 2 := by
  have hgeom : Summable fun k : ℕ => (1 / 2 : ℝ) ^ (k + 2) := by
    have h0 : Summable fun k : ℕ => (1 / 2 : ℝ) ^ k :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    exact (summable_nat_add_iff 2).mpr h0
  have hgeom_sum : ∑' k : ℕ, (1 / 2 : ℝ) ^ (k + 2) = 1 / 2 := by
    have hrew : (fun k : ℕ => (1 / 2 : ℝ) ^ (k + 2)) = fun k => (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ k := by
      ext k; rw [pow_add]; ring
    rw [hrew, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    norm_num
  have hpointwise : ∀ x : ℝ, counterexampleFn x * Real.exp (-x) =
      ∑' k : ℕ, termFn k x * Real.exp (-x) := fun x => by
    unfold counterexampleFn
    by_cases hex : ∃ k₀ : ℕ, |x - rSeq k₀| < 1
    · obtain ⟨k₀, hk₀⟩ := hex
      have h1 : ∑' k : ℕ, termFn k x = termFn k₀ x :=
        tsum_eq_single k₀ fun k hk => termFn_eq_zero_of_ne hk (by linarith)
      have h2 : ∑' k : ℕ, termFn k x * Real.exp (-x) = termFn k₀ x * Real.exp (-x) :=
        tsum_eq_single k₀ fun k hk => by rw [termFn_eq_zero_of_ne hk (by linarith), zero_mul]
      rw [h1, h2]
    · push Not at hex
      have h0 : ∀ k : ℕ, termFn k x = 0 := fun k =>
        termFn_eq_zero_of_dist k (by linarith [hex k])
      simp [h0]
  have hnorm_sum : Summable fun k : ℕ =>
      ∫ x in Set.Ioi (0 : ℝ), ‖termFn k x * Real.exp (-x)‖ := by
    refine Summable.of_nonneg_of_le (fun k => integral_nonneg fun _ => norm_nonneg _)
      (fun k => ?_) hgeom
    have heq : (fun x => ‖termFn k x * Real.exp (-x)‖) =
        fun x => termFn k x * Real.exp (-x) := by
      ext x
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (termFn_nonneg k x) (Real.exp_pos _).le)]
    rw [heq]
    exact termFn_mul_exp_integral_le k
  have hint : IntegrableOn (fun x => counterexampleFn x * Real.exp (-x)) (Set.Ioi 0) volume := by
    have hcont : Continuous (fun x => counterexampleFn x * Real.exp (-x)) :=
      counterexampleFn_contDiff.continuous.mul (by fun_prop)
    refine ⟨hcont.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have hle_lint : ∫⁻ x in Set.Ioi (0 : ℝ), ‖counterexampleFn x * Real.exp (-x)‖ₑ ≤
        ∫⁻ x in Set.Ioi (0 : ℝ), ∑' k : ℕ, ‖termFn k x * Real.exp (-x)‖ₑ := by
      refine lintegral_mono fun x => ?_
      rw [hpointwise x]
      by_cases hex : ∃ k₀ : ℕ, |x - rSeq k₀| < 1
      · obtain ⟨k₀, hk₀⟩ := hex
        have h1 : ∑' k : ℕ, termFn k x * Real.exp (-x) = termFn k₀ x * Real.exp (-x) :=
          tsum_eq_single k₀ fun k hk => by rw [termFn_eq_zero_of_ne hk (by linarith), zero_mul]
        rw [h1]
        exact ENNReal.le_tsum k₀
      · push Not at hex
        have h0 : ∀ k : ℕ, termFn k x = 0 := fun k =>
          termFn_eq_zero_of_dist k (by linarith [hex k])
        simp [h0]
    have htsum_eq : ∫⁻ x in Set.Ioi (0 : ℝ), ∑' k : ℕ, ‖termFn k x * Real.exp (-x)‖ₑ =
        ∑' k : ℕ, ∫⁻ x in Set.Ioi (0 : ℝ), ‖termFn k x * Real.exp (-x)‖ₑ :=
      lintegral_tsum fun k => (termFn_mul_exp_integrable k).aestronglyMeasurable.enorm
    have hterm_lint : ∀ k : ℕ,
        ∫⁻ x in Set.Ioi (0 : ℝ), ‖termFn k x * Real.exp (-x)‖ₑ ≤
          ENNReal.ofReal ((1 / 2 : ℝ) ^ (k + 2)) := fun k => by
      have h1 : ∫⁻ x in Set.Ioi (0 : ℝ), ‖termFn k x * Real.exp (-x)‖ₑ =
          ENNReal.ofReal (∫ x in Set.Ioi (0 : ℝ), termFn k x * Real.exp (-x)) := by
        rw [ofReal_integral_eq_lintegral_ofReal (termFn_mul_exp_integrable k)
          (Eventually.of_forall fun x => mul_nonneg (termFn_nonneg k x) (Real.exp_pos _).le)]
        refine lintegral_congr fun x => ?_
        rw [Real.enorm_eq_ofReal (mul_nonneg (termFn_nonneg k x) (Real.exp_pos _).le)]
      rw [h1]
      exact ENNReal.ofReal_le_ofReal (termFn_mul_exp_integral_le k)
    calc ∫⁻ x in Set.Ioi (0 : ℝ), ‖counterexampleFn x * Real.exp (-x)‖ₑ
        ≤ ∑' k : ℕ, ∫⁻ x in Set.Ioi (0 : ℝ), ‖termFn k x * Real.exp (-x)‖ₑ :=
          hle_lint.trans_eq htsum_eq
      _ ≤ ∑' k : ℕ, ENNReal.ofReal ((1 / 2 : ℝ) ^ (k + 2)) := ENNReal.tsum_le_tsum hterm_lint
      _ = ENNReal.ofReal (∑' k : ℕ, (1 / 2 : ℝ) ^ (k + 2)) :=
          (ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hgeom).symm
      _ < ∞ := ENNReal.ofReal_lt_top
  refine ⟨hint, ?_⟩
  have hsum_int : ∫ x in Set.Ioi (0 : ℝ), counterexampleFn x * Real.exp (-x) =
      ∑' k : ℕ, ∫ x in Set.Ioi (0 : ℝ), termFn k x * Real.exp (-x) := by
    have hrew : (fun x => counterexampleFn x * Real.exp (-x)) =
        fun x => ∑' k : ℕ, termFn k x * Real.exp (-x) := funext hpointwise
    rw [hrew]
    exact (integral_tsum_of_summable_integral_norm termFn_mul_exp_integrable hnorm_sum).symm
  rw [hsum_int, ← hgeom_sum]
  exact Summable.tsum_le_tsum termFn_mul_exp_integral_le
    (hnorm_sum.congr fun k => by
      refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (termFn_nonneg k x) (Real.exp_pos _).le)])
    hgeom

end OMA_mo_161217

open OMA_mo_161217

theorem OMA.solution : type_of% @OMA.S_mo_161217.main := by
  refine ⟨fun n hn => ?_, counterexampleFn, counterexampleFn_contDiff,
    counterexampleFn_nonneg, counterexampleFn_mul_exp_integrable_and_le.1, ?_⟩
  · obtain ⟨hcard, _, _, hpos⟩ := laguerrePoly_roots_spec n hn
    exact ⟨hcard, hpos⟩
  · intro htend
    have hsub : Tendsto (fun k : ℕ => OMA.S_mo_161217.gaussLaguerreError (nSeq k) counterexampleFn)
        atTop (nhds 0) :=
      htend.comp nSeq_strictMono.tendsto_atTop
    have hbound : ∀ k : ℕ,
        OMA.S_mo_161217.gaussLaguerreError (nSeq k) counterexampleFn ≤ -(1 / 2 : ℝ) := by
      intro k
      have hI : ∫ x in Set.Ioi (0 : ℝ), counterexampleFn x * Real.exp (-x) ≤ 1 / 2 :=
        counterexampleFn_mul_exp_integrable_and_le.2
      have hQ : (1 : ℝ) ≤ OMA.S_mo_161217.gaussLaguerreQuad (nSeq k) counterexampleFn := by
        have hsingle : counterexampleFn (rSeq k) /
            (rSeq k * ((OMA.S_mo_161217.laguerrePoly (nSeq k)).derivative.eval (rSeq k)) ^ 2) ≤
            OMA.S_mo_161217.gaussLaguerreQuad (nSeq k) counterexampleFn := by
          refine Finset.single_le_sum (f := fun x => counterexampleFn x /
            (x * ((OMA.S_mo_161217.laguerrePoly (nSeq k)).derivative.eval x) ^ 2)) ?_ (rSeq_mem k)
          intro x hx
          have hxpos := (laguerrePoly_roots_spec (nSeq k) (nSeq_ge_one k)).2.2.2 x hx
          have hden : 0 < x * ((OMA.S_mo_161217.laguerrePoly (nSeq k)).derivative.eval x) ^ 2 :=
            mul_pos hxpos.1 (sq_pos_of_ne_zero hxpos.2)
          exact div_nonneg (counterexampleFn_nonneg x) hden.le
        have hval : counterexampleFn (rSeq k) /
            (rSeq k * ((OMA.S_mo_161217.laguerrePoly (nSeq k)).derivative.eval (rSeq k)) ^ 2) =
            ((k + 1 : ℕ) : ℝ) := by
          rw [counterexampleFn_at_rSeq k, heightSeq, laguerreWeight]
          have hw := laguerreWeight_pos (nSeq_ge_one k) (rSeq_mem k)
          unfold laguerreWeight at hw
          have hden_ne : rSeq k *
              ((OMA.S_mo_161217.laguerrePoly (nSeq k)).derivative.eval (rSeq k)) ^ 2 ≠ 0 :=
            (one_div_pos.mp hw).ne'
          rw [div_div_eq_mul_div, div_one, mul_div_cancel_right₀ _ hden_ne]
        have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by
          exact_mod_cast Nat.succ_pos k
        linarith
      unfold OMA.S_mo_161217.gaussLaguerreError
      linarith
    have h0le : (0 : ℝ) ≤ -(1 / 2 : ℝ) :=
      le_of_tendsto hsub (Eventually.of_forall hbound)
    norm_num at h0le
