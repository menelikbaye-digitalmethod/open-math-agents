import OMAStatements.S_mo_480800

open Finset Polynomial OMA.S_mo_480800

private lemma echoLaw_eq (m : ℕ) :
    echoLaw m = ∏ k : Fin m, (C ((k.val : ℚ) / m) +
      C (((m : ℚ) - k.val) / m) * X * echoLaw k.val) := by
  conv_lhs => unfold echoLaw Nat.strongRecOn
  rw [WellFounded.fix_eq]
  rfl

private lemma positiveLaw_eq (m : ℕ) :
    positiveLaw m = ∏ k : Fin m, (C (((k.val : ℚ) + 1) / (m + 1)) +
      C (((m : ℚ) - k.val) / (m + 1)) * X * positiveLaw k.val) := by
  conv_lhs => unfold positiveLaw Nat.strongRecOn
  rw [WellFounded.fix_eq]
  rfl

private lemma echoLaw_zero : echoLaw 0 = 1 := by
  rw [echoLaw_eq]
  simp

private lemma echoLaw_eq_answerLaw (n : ℕ) : echoLaw n = answerLaw n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero =>
      rw [echoLaw_zero, answerLaw]
    | succ m =>
      rw [echoLaw_eq, answerLaw, Fin.prod_univ_succ]
      simp only [Fin.val_zero, Nat.cast_zero]
      have h0 :
          C ((0 : ℚ) / ((m + 1 : ℕ) : ℚ)) +
            C ((((m + 1 : ℕ) : ℚ) - 0) / ((m + 1 : ℕ) : ℚ)) * X * echoLaw 0 = X := by
        have hm : ((m + 1 : ℕ) : ℚ) ≠ 0 := by positivity
        rw [echoLaw_zero, zero_div, sub_zero, div_self hm]
        simp
      rw [h0]
      congr 1
      have hprod :
          ∏ j : Fin m,
            (C (((j.succ.val : ℕ) : ℚ) / ((m + 1 : ℕ) : ℚ)) +
              C ((((m + 1 : ℕ) : ℚ) - (j.succ.val : ℕ)) / ((m + 1 : ℕ) : ℚ)) * X *
                echoLaw j.succ.val) =
          ∏ j : Fin m,
            (C (((j.val : ℚ) + 1) / ((m : ℚ) + 1)) +
              C (((m : ℚ) - j.val) / ((m : ℚ) + 1)) * X * positiveLaw j.val).comp (X ^ 2) := by
        refine Finset.prod_congr rfl ?_
        intro j _
        have hjlt : j.val + 1 < m + 1 := Nat.succ_lt_succ j.isLt
        have hih : echoLaw (j.val + 1) = X * (positiveLaw j.val).comp (X ^ 2) := by
          rw [ih (j.val + 1) hjlt, answerLaw]
        simp only [Fin.val_succ, hih, Polynomial.add_comp, Polynomial.mul_comp,
          Polynomial.C_comp, Polynomial.X_comp]
        have h1 : (((j.val + 1 : ℕ) : ℚ)) = (j.val : ℚ) + 1 := by push_cast; ring
        have h2 : (((m + 1 : ℕ) : ℚ)) = (m : ℚ) + 1 := by push_cast; ring
        have h3 : ((m : ℚ) + 1 - ((j.val : ℚ) + 1)) = (m : ℚ) - j.val := by ring
        rw [h1, h2, h3]
        ring
      rw [hprod]
      have hcomp := (map_prod (Polynomial.compRingHom (X ^ 2 : Polynomial ℚ))
        (fun j : Fin m =>
          C (((j.val : ℚ) + 1) / ((m : ℚ) + 1)) +
            C (((m : ℚ) - j.val) / ((m : ℚ) + 1)) * X * positiveLaw j.val) Finset.univ).symm
      rw [positiveLaw_eq m]
      exact hcomp

private lemma echoLaw_eval_one (n : ℕ) : (echoLaw n).eval 1 = 1 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero =>
      rw [echoLaw_zero, eval_one]
    | succ m =>
      rw [echoLaw_eq, eval_prod]
      refine Finset.prod_eq_one ?_
      intro k _
      have hm : ((m + 1 : ℕ) : ℚ) ≠ 0 := by positivity
      simp only [eval_add, eval_mul, eval_C, eval_X, ih k.val k.isLt]
      field_simp [hm]
      ring

private lemma derivative_prod_eval_one {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℚ)
    (hf : ∀ i ∈ s, (f i).eval 1 = 1) :
    (derivative (∏ i ∈ s, f i)).eval 1 = ∑ i ∈ s, (derivative (f i)).eval 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfa : (f a).eval 1 = 1 := hf a (mem_insert_self a s)
    have hfs : ∀ i ∈ s, (f i).eval 1 = 1 := fun i hi => hf i (mem_insert_of_mem hi)
    have hprod : (∏ i ∈ s, f i).eval 1 = 1 := by
      rw [eval_prod]
      exact prod_eq_one hfs
    rw [prod_insert ha, sum_insert ha, derivative_mul, eval_add, eval_mul, eval_mul,
      hfa, hprod, one_mul, mul_one, ih hfs]

private lemma derivative_echoLaw_succ_eval_one (n : ℕ) :
    (derivative (echoLaw (n + 1))).eval 1 =
      ∑ k ∈ range (n + 1),
        ((((n + 1 : ℕ) : ℚ) - k) / ((n + 1 : ℕ) : ℚ)) *
          (1 + (derivative (echoLaw k)).eval 1) := by
  rw [echoLaw_eq, derivative_prod_eval_one]
  · rw [Fin.sum_univ_eq_sum_range (fun k =>
      (derivative (C ((k : ℚ) / ((n + 1 : ℕ) : ℚ)) +
        C ((((n + 1 : ℕ) : ℚ) - k) / ((n + 1 : ℕ) : ℚ)) * X * echoLaw k)).eval 1)]
    refine Finset.sum_congr rfl ?_
    intro k _
    simp only [derivative_add, derivative_C, derivative_mul, derivative_X,
      eval_add, eval_mul, eval_C, eval_X, eval_zero, eval_one, echoLaw_eval_one]
    ring
  · intro k _
    have hm : ((n + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    simp only [eval_add, eval_mul, eval_C, eval_X, echoLaw_eval_one]
    field_simp [hm]
    ring

private def meanSum (n : ℕ) : ℚ :=
  ∑ j ∈ range (n + 1), (n.choose j : ℚ) / ((j + 1).factorial : ℚ)

private lemma hockey_stick_rat (n j : ℕ) :
    ∑ r ∈ range (n + 1), (r.choose j : ℚ) = ((n + 1).choose (j + 1) : ℚ) := by
  induction n with
  | zero =>
    cases j with
    | zero => simp
    | succ k =>
      rw [range_one, sum_singleton, Nat.choose_eq_zero_of_lt (by omega : 0 < k + 1),
        Nat.choose_eq_zero_of_lt (by omega : 1 < k + 1 + 1)]
  | succ m ih =>
    rw [sum_range_succ, ih, ← Nat.cast_add, add_comm, ← Nat.choose_succ_succ]

private lemma succ_mul_choose_eq_sub_mul_choose (n k : ℕ) (hk : k ≤ n + 1) :
    (n + 1) * n.choose k = (n + 1 - k) * (n + 1).choose k := by
  rcases eq_or_lt_of_le hk with rfl | hlt
  · simp
  · have hkn : k ≤ n := Nat.le_of_lt_succ hlt
    have hpos : 0 < k.factorial * (n - k).factorial :=
      Nat.mul_pos (Nat.factorial_pos k) (Nat.factorial_pos (n - k))
    apply Nat.eq_of_mul_eq_mul_right hpos
    have h1 : (n + 1) * n.choose k * (k.factorial * (n - k).factorial) = (n + 1).factorial := by
      calc (n + 1) * n.choose k * (k.factorial * (n - k).factorial)
          = (n + 1) * (n.choose k * k.factorial * (n - k).factorial) := by ring
        _ = (n + 1) * n.factorial := by rw [Nat.choose_mul_factorial_mul_factorial hkn]
        _ = (n + 1).factorial := by rw [Nat.factorial_succ]
    have hsub : n + 1 - k = (n - k) + 1 := by omega
    have h2 : (n + 1 - k) * (n + 1).choose k * (k.factorial * (n - k).factorial) =
        (n + 1).factorial := by
      calc (n + 1 - k) * (n + 1).choose k * (k.factorial * (n - k).factorial)
          = (n + 1).choose k * k.factorial * ((n + 1 - k) * (n - k).factorial) := by ring
        _ = (n + 1).choose k * k.factorial * (n + 1 - k).factorial := by
            rw [hsub, Nat.factorial_succ]
        _ = (n + 1).factorial := by rw [Nat.choose_mul_factorial_mul_factorial hk]
    rw [h1, h2]

private lemma meanSum_diff (n : ℕ) :
    ((n + 2 : ℕ) : ℚ) * meanSum (n + 1) - ((n + 1 : ℕ) : ℚ) * meanSum n =
      1 + ∑ r ∈ range (n + 1), meanSum r := by
  have hS_pad : meanSum n = ∑ k ∈ range (n + 2), (n.choose k : ℚ) / ((k + 1).factorial : ℚ) := by
    symm
    rw [sum_range_succ, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self n)]
    simp [meanSum]
  have hLHS :
      ((n + 2 : ℕ) : ℚ) * meanSum (n + 1) - ((n + 1 : ℕ) : ℚ) * meanSum n =
        ∑ k ∈ range (n + 2), ((n + 1).choose k : ℚ) / (k.factorial : ℚ) := by
    rw [hS_pad, meanSum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl ?_
    intro k hk
    have hk' : k ≤ n + 1 := Nat.le_of_lt_succ (mem_range.mp hk)
    have habs_nat := succ_mul_choose_eq_sub_mul_choose n k hk'
    have habs : ((n + 1 : ℕ) : ℚ) * (n.choose k : ℚ) =
        (((n + 1 : ℕ) : ℚ) - (k : ℚ)) * ((n + 1).choose k : ℚ) := by
      have hcast : (((n + 1) * n.choose k : ℕ) : ℚ) = (((n + 1 - k) * (n + 1).choose k : ℕ) : ℚ) :=
        congrArg (Nat.cast : ℕ → ℚ) habs_nat
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hk'] at hcast
      exact hcast
    have hfac : ((k + 1).factorial : ℚ) = ((k : ℚ) + 1) * (k.factorial : ℚ) := by
      rw [Nat.factorial_succ]
      push_cast
      ring
    have hk1 : (k : ℚ) + 1 ≠ 0 := by positivity
    have hkf : (k.factorial : ℚ) ≠ 0 := by positivity
    rw [hfac]
    have hnum : ((n + 2 : ℕ) : ℚ) * ((n + 1).choose k : ℚ) - ((n + 1 : ℕ) : ℚ) * (n.choose k : ℚ) =
        ((k : ℚ) + 1) * ((n + 1).choose k : ℚ) := by
      rw [habs]
      push_cast
      ring
    calc ((n + 2 : ℕ) : ℚ) * (((n + 1).choose k : ℚ) / (((k : ℚ) + 1) * (k.factorial : ℚ))) -
          ((n + 1 : ℕ) : ℚ) * ((n.choose k : ℚ) / (((k : ℚ) + 1) * (k.factorial : ℚ)))
        = (((n + 2 : ℕ) : ℚ) * ((n + 1).choose k : ℚ) - ((n + 1 : ℕ) : ℚ) * (n.choose k : ℚ)) /
            (((k : ℚ) + 1) * (k.factorial : ℚ)) := by ring
      _ = (((k : ℚ) + 1) * ((n + 1).choose k : ℚ)) / (((k : ℚ) + 1) * (k.factorial : ℚ)) := by
            rw [hnum]
      _ = ((n + 1).choose k : ℚ) / (k.factorial : ℚ) := by
            field_simp [hk1, hkf]
  have hRHS :
      1 + ∑ r ∈ range (n + 1), meanSum r =
        ∑ k ∈ range (n + 2), ((n + 1).choose k : ℚ) / (k.factorial : ℚ) := by
    have hpad : ∀ r ∈ range (n + 1),
        meanSum r = ∑ j ∈ range (n + 1), (r.choose j : ℚ) / ((j + 1).factorial : ℚ) := by
      intro r hr
      unfold meanSum
      refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_of_lt (mem_range.mp hr))) ?_
      intro j _ hj
      have hlt : r < j := by
        rw [mem_range] at hj
        omega
      rw [Nat.choose_eq_zero_of_lt hlt]
      simp
    rw [Finset.sum_congr rfl hpad, Finset.sum_comm]
    have hinner :
        ∑ j ∈ range (n + 1), ∑ r ∈ range (n + 1), (r.choose j : ℚ) / ((j + 1).factorial : ℚ) =
          ∑ j ∈ range (n + 1), ((n + 1).choose (j + 1) : ℚ) / ((j + 1).factorial : ℚ) := by
      refine Finset.sum_congr rfl ?_
      intro j _
      rw [← Finset.sum_div, hockey_stick_rat]
    rw [hinner]
    symm
    rw [sum_range_succ']
    simp [add_comm]
  rw [hLHS, hRHS]

private lemma meanSum_recurrence (n : ℕ) :
    ((n + 1 : ℕ) : ℚ) * meanSum n =
      ((n + 1 : ℕ) : ℚ) + ∑ r ∈ range n, ((n : ℚ) - r) * meanSum r := by
  induction n with
  | zero =>
    simp [meanSum]
  | succ m ih =>
    have hdiff := meanSum_diff m
    have hstep : ((m + 2 : ℕ) : ℚ) * meanSum (m + 1) =
        ((m + 1 : ℕ) : ℚ) * meanSum m + (1 + ∑ r ∈ range (m + 1), meanSum r) := by
      linarith
    rw [hstep, ih, sum_range_succ (fun r => meanSum r),
      sum_range_succ (fun r => (((m + 1 : ℕ) : ℚ) - r) * meanSum r)]
    have hcombine :
        (∑ r ∈ range m, ((m : ℚ) - r) * meanSum r) + ∑ r ∈ range m, meanSum r =
          ∑ r ∈ range m, (((m + 1 : ℕ) : ℚ) - r) * meanSum r := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl ?_
      intro r _
      push_cast
      ring
    push_cast at hcombine ⊢
    linarith

private lemma meanAnswer_succ_recurrence (n : ℕ) :
    meanAnswer (n + 1) =
      ∑ k ∈ range (n + 1),
        ((((n + 1 : ℕ) : ℚ) - k) / ((n + 1 : ℕ) : ℚ)) * (1 + meanAnswer k) := by
  rw [sum_range_succ']
  have hm : ((n + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  have h0 : ((((n + 1 : ℕ) : ℚ) - (0 : ℕ)) / ((n + 1 : ℕ) : ℚ)) * (1 + meanAnswer 0) = 1 := by
    rw [meanAnswer, Nat.cast_zero, sub_zero, add_zero, mul_one, div_self hm]
  rw [h0]
  have hsum :
      ∑ r ∈ range n,
        ((((n + 1 : ℕ) : ℚ) - ((r + 1 : ℕ) : ℚ)) / ((n + 1 : ℕ) : ℚ)) * (1 + meanAnswer (r + 1)) =
      (2 / ((n + 1 : ℕ) : ℚ)) * ∑ r ∈ range n, ((n : ℚ) - r) * meanSum r := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro r _
    have hma : 1 + meanAnswer (r + 1) = 2 * meanSum r := by
      simp [meanAnswer, meanSum]
    rw [hma]
    push_cast
    ring
  rw [hsum]
  have hrec := meanSum_recurrence n
  have hma_n : meanAnswer (n + 1) = 2 * meanSum n - 1 := rfl
  rw [hma_n]
  have hsum_eq : ∑ r ∈ range n, ((n : ℚ) - r) * meanSum r =
      ((n + 1 : ℕ) : ℚ) * meanSum n - ((n + 1 : ℕ) : ℚ) := by
    linarith
  rw [hsum_eq]
  field_simp [hm]
  ring

private lemma derivative_echoLaw_eval_one (n : ℕ) :
    (derivative (echoLaw n)).eval 1 = meanAnswer n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero =>
      rw [echoLaw_zero, meanAnswer]
      simp
    | succ m =>
      rw [derivative_echoLaw_succ_eval_one, meanAnswer_succ_recurrence]
      refine Finset.sum_congr rfl ?_
      intro k hk
      rw [ih k (mem_range.mp hk)]

private lemma coeff_mul_nonneg {P Q : Polynomial ℚ}
    (hP : ∀ j, 0 ≤ P.coeff j) (hQ : ∀ j, 0 ≤ Q.coeff j) :
    ∀ j, 0 ≤ (P * Q).coeff j := by
  intro j
  rw [Polynomial.coeff_mul]
  exact Finset.sum_nonneg fun x _ => mul_nonneg (hP x.1) (hQ x.2)

private lemma coeff_prod_nonneg {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℚ)
    (hf : ∀ i ∈ s, ∀ j, 0 ≤ (f i).coeff j) :
    ∀ j, 0 ≤ (∏ i ∈ s, f i).coeff j := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro j
    simp only [prod_empty, coeff_one]
    split_ifs <;> norm_num
  | insert a s ha ih =>
    rw [prod_insert ha]
    exact coeff_mul_nonneg (hf a (mem_insert_self a s))
      (ih fun i hi => hf i (mem_insert_of_mem hi))

private lemma echoLaw_coeff_nonneg (n : ℕ) : ∀ j, 0 ≤ (echoLaw n).coeff j := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [echoLaw_eq]
    refine coeff_prod_nonneg Finset.univ _ ?_
    intro k _ j
    rw [coeff_add]
    refine add_nonneg ?_ ?_
    · rw [coeff_C]
      split_ifs
      · positivity
      · exact le_rfl
    · refine coeff_mul_nonneg ?_ (ih k.val k.isLt) j
      refine coeff_mul_nonneg ?_ ?_
      · intro i
        rw [coeff_C]
        split_ifs
        · have hk : (k.val : ℚ) ≤ (n : ℚ) := Nat.cast_le.mpr (le_of_lt k.isLt)
          exact div_nonneg (sub_nonneg.mpr hk) (Nat.cast_nonneg n)
        · exact le_rfl
      · intro i
        rw [coeff_X]
        split_ifs <;> norm_num

private lemma cumulative_mono {P : Polynomial ℚ} (hP : ∀ j, 0 ≤ P.coeff j) {a b : ℕ}
    (hab : a ≤ b) : cumulative P a ≤ cumulative P b := by
  unfold cumulative
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.succ_le_succ hab))
    fun j _ _ => hP j

private lemma cumulative_natDegree_eq_eval_one (P : Polynomial ℚ) :
    cumulative P P.natDegree = P.eval 1 := by
  unfold cumulative
  rw [Polynomial.eval_eq_sum_range]
  simp

private lemma finset_eq_range_card_of_downward {S : Finset ℕ}
    (hdown : ∀ a b, a < b → b ∈ S → a ∈ S) :
    S = range S.card := by
  by_contra hne
  have hnot : ¬ (range S.card ⊆ S) := by
    intro h
    exact hne (Finset.eq_of_subset_of_card_le h (by simp)).symm
  rw [Finset.not_subset] at hnot
  obtain ⟨a, ha_range, ha_not⟩ := hnot
  have hS_sub : S ⊆ range a := by
    intro b hb
    rw [mem_range]
    by_contra hge
    push Not at hge
    rcases lt_or_eq_of_le hge with hlt | rfl
    · exact ha_not (hdown a b hlt hb)
    · exact ha_not hb
  have hcard : S.card ≤ a := by
    calc S.card ≤ (range a).card := Finset.card_le_card hS_sub
      _ = a := Finset.card_range a
  rw [mem_range] at ha_range
  omega

private lemma median_echoLaw (n : ℕ) :
    let m := medianAnswer (echoLaw n)
    1 / 2 ≤ cumulative (echoLaw n) m ∧ ∀ j < m, cumulative (echoLaw n) j < 1 / 2 := by
  set P := echoLaw n
  set S := (range (P.natDegree + 1)).filter fun m => cumulative P m < 1 / 2
  have hP_nonneg : ∀ j, 0 ≤ P.coeff j := echoLaw_coeff_nonneg n
  have hdown : ∀ a b, a < b → b ∈ S → a ∈ S := by
    intro a b hab hb
    rw [mem_filter, mem_range] at hb ⊢
    exact ⟨lt_trans hab hb.1, lt_of_le_of_lt (cumulative_mono hP_nonneg (le_of_lt hab)) hb.2⟩
  have hS_eq : S = range S.card := finset_eq_range_card_of_downward hdown
  have hdeg_not : P.natDegree ∉ S := by
    rw [mem_filter, not_and]
    intro _
    rw [cumulative_natDegree_eq_eval_one, echoLaw_eval_one]
    norm_num
  have hcard_le : S.card ≤ P.natDegree := by
    have hssub : S ⊂ range (P.natDegree + 1) := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, ?_⟩
      intro heq
      apply hdeg_not
      rw [heq, mem_range]
      exact Nat.lt_succ_self _
    have hlt : S.card < (range (P.natDegree + 1)).card := Finset.card_lt_card hssub
    rw [Finset.card_range] at hlt
    exact Nat.le_of_lt_succ hlt
  have hm_eq : medianAnswer P = S.card := rfl
  rw [hm_eq]
  refine ⟨?_, ?_⟩
  · by_contra hlt
    push Not at hlt
    have hmem : S.card ∈ S := by
      rw [mem_filter, mem_range]
      exact ⟨Nat.lt_succ_of_le hcard_le, hlt⟩
    have hmem' : S.card ∈ range S.card := hS_eq ▸ hmem
    exact lt_irrefl _ (mem_range.mp hmem')
  · intro j hj
    have hmem : j ∈ S := by
      rw [hS_eq, mem_range]
      exact hj
    exact (mem_filter.mp hmem).2

private lemma mode_echoLaw (n m : ℕ) :
    m ∈ modeAnswers (echoLaw n) ↔ ∀ j : ℕ, (echoLaw n).coeff j ≤ (echoLaw n).coeff m := by
  set P := echoLaw n
  have hP_nonneg : ∀ j, 0 ≤ P.coeff j := echoLaw_coeff_nonneg n
  unfold modeAnswers
  rw [mem_filter]
  constructor
  · rintro ⟨_, hmax⟩ j
    by_cases hj : j ∈ P.support
    · exact hmax j hj
    · rw [Polynomial.notMem_support_iff.mp hj]
      exact hP_nonneg m
  · intro hmax
    refine ⟨?_, fun j _ => hmax j⟩
    have hP_ne : P ≠ 0 := by
      intro h0
      have h1 := echoLaw_eval_one n
      change P.eval 1 = 1 at h1
      rw [h0, eval_zero] at h1
      norm_num at h1
    obtain ⟨j₀, hj₀⟩ := Polynomial.support_nonempty.mpr hP_ne
    have hj₀_pos : 0 < P.coeff j₀ :=
      lt_of_le_of_ne (hP_nonneg j₀) (Ne.symm (Polynomial.mem_support_iff.mp hj₀))
    have hm_pos : 0 < P.coeff m := lt_of_lt_of_le hj₀_pos (hmax j₀)
    exact Polynomial.mem_support_iff.mpr (ne_of_gt hm_pos)

theorem OMA.solution : type_of% @OMA.S_mo_480800.main := by
  intro n
  have hlaw : echoLaw n = answerLaw n := echoLaw_eq_answerLaw n
  refine ⟨hlaw, derivative_echoLaw_eval_one n, ?_, ?_⟩
  · rw [← hlaw]
    exact median_echoLaw n
  · intro m
    rw [← hlaw]
    exact mode_echoLaw n m
