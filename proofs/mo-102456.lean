import OMAStatements.S_mo_102456

section

open OMA.S_mo_102456
open Polynomial Function

private lemma confined_zero : Confined (0 : ℂ[X]) := by
  intro z hz
  simp at hz

private lemma confined_C_mul (a : ℂ) (p : ℂ[X]) (hp : Confined p) :
    Confined (C a * p) := by
  intro z hz
  by_cases ha : a = 0
  · subst ha
    simp at hz
  · rw [mem_rootSet] at hz
    rcases hz with ⟨hap, hroot⟩
    have hp0 : p ≠ 0 := by
      intro h0
      apply hap
      simp [h0]
    have hproot : p.IsRoot z := by
      simpa [IsRoot, ha] using hroot
    exact hp (mem_rootSet.mpr ⟨hp0, hproot⟩)

private lemma eval_derivative_prod_linear (s : Multiset ℂ) (z : ℂ)
    (hz : ∀ r ∈ s, r ≠ z) :
    (derivative (s.map (fun r => X - C r)).prod).eval z =
      (s.map (fun r => X - C r)).prod.eval z * (s.map (fun r => (z - r)⁻¹)).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons r s ih =>
    have hrz : r ≠ z := hz r (Multiset.mem_cons_self r s)
    have hzr : z - r ≠ 0 := sub_ne_zero.mpr hrz.symm
    have hzs : ∀ r' ∈ s, r' ≠ z := fun r' hr' => hz r' (Multiset.mem_cons_of_mem hr')
    specialize ih hzs
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons]
    rw [derivative_mul, derivative_X_sub_C, one_mul]
    simp only [eval_add, eval_mul, eval_sub, eval_X, eval_C]
    rw [ih]
    field_simp [hzr]

private lemma multiset_sum_nonpos (s : Multiset ℝ) (hs : ∀ x ∈ s, x ≤ 0) : s.sum ≤ 0 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons a s ih =>
    simp only [Multiset.sum_cons]
    linarith [hs a (Multiset.mem_cons_self a s), ih (fun x hx => hs x (Multiset.mem_cons_of_mem hx))]

private lemma confined_derivative (p : ℂ[X]) (hp : Confined p) :
    Confined (derivative p) := by
  intro z hz
  rw [mem_rootSet] at hz
  rcases hz with ⟨hdp0, hdproot⟩
  have hp0 : p ≠ 0 := by
    intro h0
    apply hdp0
    simp [h0]
  by_cases hpz : p.IsRoot z
  · exact hp (mem_rootSet.mpr ⟨hp0, hpz⟩)
  · have hsplits : p.Splits := IsAlgClosed.splits p
    have hprod : p = C p.leadingCoeff * (p.roots.map (fun r => X - C r)).prod :=
      hsplits.eq_prod_roots
    have hroots_ne : p.roots ≠ 0 := by
      intro h0
      have hdeg : p.natDegree = p.roots.card := hsplits.natDegree_eq_card_roots
      rw [h0, Multiset.card_zero] at hdeg
      have hconst : p = C (p.coeff 0) := eq_C_of_natDegree_eq_zero hdeg
      apply hdp0
      rw [hconst, derivative_C]
    have hroots_seg : ∀ r ∈ p.roots, r ∈ OMA.S_mo_102456.segment := by
      intro r hr
      apply hp
      rw [mem_rootSet]
      exact ⟨hp0, (mem_roots hp0).mp hr⟩
    have hrz : ∀ r ∈ p.roots, r ≠ z := by
      intro r hr heq
      apply hpz
      rw [IsRoot, heq.symm]
      exact (mem_roots hp0).mp hr
    have hderiv_eval :
        (derivative p).eval z =
          p.leadingCoeff * ((p.roots.map (fun r => X - C r)).prod).eval z *
            (p.roots.map (fun r => (z - r)⁻¹)).sum := by
      conv_lhs => rw [hprod, derivative_C_mul]
      rw [eval_mul, eval_C, eval_derivative_prod_linear p.roots z hrz]
      ring
    have hprod_eval_ne : p.leadingCoeff * ((p.roots.map (fun r => X - C r)).prod).eval z ≠ 0 := by
      intro heq
      apply hpz
      change p.eval z = 0
      conv_lhs => rw [hprod]
      simpa [eval_mul, eval_C] using heq
    have hsum0 : (p.roots.map (fun r => (z - r)⁻¹)).sum = 0 := by
      have h0 : (derivative p).eval z = 0 := hdproot
      rw [hderiv_eval] at h0
      exact (mul_eq_zero.mp h0).resolve_left hprod_eval_ne
    have him : z.im = 0 := by
      by_contra him0
      have him_sum : (p.roots.map (fun r => (z - r)⁻¹)).sum.im =
          (p.roots.map (fun r => ((z - r)⁻¹).im)).sum := by
        clear * -
        induction p.roots using Multiset.induction_on with
        | empty => simp
        | @cons r s ih => simp [ih]
      have hterm_sign : ∀ r ∈ p.roots,
          (0 < z.im → ((z - r)⁻¹).im < 0) ∧ (z.im < 0 → 0 < ((z - r)⁻¹).im) := by
        intro r hr
        rcases hroots_seg r hr with ⟨x, _, rfl⟩
        have hnz : z - (x : ℂ) ≠ 0 := sub_ne_zero.mpr (hrz (x : ℂ) hr).symm
        have hnsq : 0 < Complex.normSq (z - (x : ℂ)) := Complex.normSq_pos.mpr hnz
        have him_eq : ((z - (x : ℂ))⁻¹).im = -z.im / Complex.normSq (z - (x : ℂ)) := by
          rw [Complex.inv_im]
          simp [Complex.sub_im, Complex.ofReal_im]
        rw [him_eq]
        constructor
        · intro hzpos
          exact div_neg_of_neg_of_pos (neg_lt_zero.mpr hzpos) hnsq
        · intro hzneg
          exact div_pos (neg_pos.mpr hzneg) hnsq
      obtain ⟨r0, hr0⟩ := Multiset.exists_mem_of_ne_zero hroots_ne
      obtain ⟨s, hs⟩ := Multiset.exists_cons_of_mem hr0
      have hs_mem : ∀ r ∈ s, r ∈ p.roots := fun r hr => hs ▸ Multiset.mem_cons_of_mem hr
      rcases lt_trichotomy z.im 0 with hzneg | hz0 | hzpos
      · have hpos : 0 < (p.roots.map (fun r => ((z - r)⁻¹).im)).sum := by
          rw [hs]
          simp only [Multiset.map_cons, Multiset.sum_cons]
          have h1 : 0 < ((z - r0)⁻¹).im := (hterm_sign r0 hr0).2 hzneg
          have h2 : 0 ≤ (s.map (fun r => ((z - r)⁻¹).im)).sum := by
            apply Multiset.sum_nonneg
            intro y hy
            rcases Multiset.mem_map.mp hy with ⟨r, hr, rfl⟩
            exact le_of_lt ((hterm_sign r (hs_mem r hr)).2 hzneg)
          linarith
        rw [← him_sum, hsum0, Complex.zero_im] at hpos
        exact lt_irrefl 0 hpos
      · exact him0 hz0
      · have hneg : (p.roots.map (fun r => ((z - r)⁻¹).im)).sum < 0 := by
          rw [hs]
          simp only [Multiset.map_cons, Multiset.sum_cons]
          have h1 : ((z - r0)⁻¹).im < 0 := (hterm_sign r0 hr0).1 hzpos
          have h2 : (s.map (fun r => ((z - r)⁻¹).im)).sum ≤ 0 := by
            apply multiset_sum_nonpos
            intro y hy
            rcases Multiset.mem_map.mp hy with ⟨r, hr, rfl⟩
            exact le_of_lt ((hterm_sign r (hs_mem r hr)).1 hzpos)
          linarith
        rw [← him_sum, hsum0, Complex.zero_im] at hneg
        exact lt_irrefl 0 hneg
    have hre_sum : (p.roots.map (fun r => (z - r)⁻¹)).sum.re =
        (p.roots.map (fun r => ((z - r)⁻¹).re)).sum := by
      clear * -
      induction p.roots using Multiset.induction_on with
      | empty => simp
      | @cons r s ih => simp [ih]
    have hge0 : 0 ≤ z.re := by
      by_contra hlt0
      push Not at hlt0
      have hterm : ∀ r ∈ p.roots, ((z - r)⁻¹).re < 0 := by
        intro r hr
        rcases hroots_seg r hr with ⟨x, hx, rfl⟩
        have hz_eq : z = (z.re : ℂ) := Complex.ext rfl him
        rw [hz_eq, ← Complex.ofReal_sub, ← Complex.ofReal_inv, Complex.ofReal_re]
        exact inv_lt_zero.mpr (by linarith [hx.1])
      obtain ⟨r0, hr0⟩ := Multiset.exists_mem_of_ne_zero hroots_ne
      obtain ⟨s, hs⟩ := Multiset.exists_cons_of_mem hr0
      have hs_mem : ∀ r ∈ s, r ∈ p.roots := fun r hr => hs ▸ Multiset.mem_cons_of_mem hr
      have hneg : (p.roots.map (fun r => ((z - r)⁻¹).re)).sum < 0 := by
        rw [hs]
        simp only [Multiset.map_cons, Multiset.sum_cons]
        have h1 := hterm r0 hr0
        have h2 : (s.map (fun r => ((z - r)⁻¹).re)).sum ≤ 0 := by
          apply multiset_sum_nonpos
          intro y hy
          rcases Multiset.mem_map.mp hy with ⟨r, hr, rfl⟩
          exact le_of_lt (hterm r (hs_mem r hr))
        linarith
      rw [← hre_sum, hsum0, Complex.zero_re] at hneg
      exact lt_irrefl 0 hneg
    have hle1 : z.re ≤ 1 := by
      by_contra hgt1
      push Not at hgt1
      have hterm : ∀ r ∈ p.roots, 0 < ((z - r)⁻¹).re := by
        intro r hr
        rcases hroots_seg r hr with ⟨x, hx, rfl⟩
        have hz_eq : z = (z.re : ℂ) := Complex.ext rfl him
        rw [hz_eq, ← Complex.ofReal_sub, ← Complex.ofReal_inv, Complex.ofReal_re]
        exact inv_pos.mpr (by linarith [hx.2])
      obtain ⟨r0, hr0⟩ := Multiset.exists_mem_of_ne_zero hroots_ne
      obtain ⟨s, hs⟩ := Multiset.exists_cons_of_mem hr0
      have hs_mem : ∀ r ∈ s, r ∈ p.roots := fun r hr => hs ▸ Multiset.mem_cons_of_mem hr
      have hpos : 0 < (p.roots.map (fun r => ((z - r)⁻¹).re)).sum := by
        rw [hs]
        simp only [Multiset.map_cons, Multiset.sum_cons]
        have h1 := hterm r0 hr0
        have h2 : 0 ≤ (s.map (fun r => ((z - r)⁻¹).re)).sum := by
          apply Multiset.sum_nonneg
          intro y hy
          rcases Multiset.mem_map.mp hy with ⟨r, hr, rfl⟩
          exact le_of_lt (hterm r (hs_mem r hr))
        linarith
      rw [← hre_sum, hsum0, Complex.zero_re] at hpos
      exact lt_irrefl 0 hpos
    exact ⟨z.re, ⟨hge0, hle1⟩, Complex.ext rfl him.symm⟩

private lemma confined_iterate_derivative (n : ℕ) (p : ℂ[X]) (hp : Confined p) :
    Confined (derivative^[n] p) := by
  induction n generalizing p with
  | zero => exact hp
  | succ n ih =>
    rw [iterate_succ_apply]
    exact ih (derivative p) (confined_derivative p hp)

private lemma confined_X_pow (m : ℕ) : Confined (X ^ m : ℂ[X]) := by
  intro z hz
  rw [mem_rootSet] at hz
  have h0 : (X ^ m : ℂ[X]).eval z = 0 := hz.2
  simp only [eval_pow, eval_X, pow_eq_zero_iff'] at h0
  rw [h0.1]
  exact ⟨0, ⟨le_rfl, zero_le_one⟩, Complex.ofReal_zero⟩

private lemma iterate_derivative_X_pow (n m : ℕ) :
    derivative^[n] (X ^ m : ℂ[X]) = C (m.descFactorial n : ℂ) * X ^ (m - n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iterate_succ_apply', ih, derivative_C_mul, derivative_X_pow]
    by_cases h : m ≤ n
    · have hmn : m - n = 0 := Nat.sub_eq_zero_of_le h
      have hdesc : m.descFactorial (n + 1) = 0 :=
        Nat.descFactorial_eq_zero_iff_lt.mpr (Nat.lt_succ_of_le h)
      rw [hmn, hdesc]
      simp
    · have hlt : n < m := Nat.lt_of_not_le h
      have hsub : m - n - 1 = m - (n + 1) := by omega
      rw [hsub, Nat.descFactorial_succ]
      push_cast
      simp only [map_mul]
      ring

private lemma norm_coeff_prod_linear_le (s : Multiset ℂ) (hs : ∀ z ∈ s, ‖z‖ ≤ 1) (n : ℕ) :
    ‖((s.map (fun z => X - C z)).prod).coeff n‖ ≤ (2 : ℝ) ^ s.card := by
  induction s using Multiset.induction_on generalizing n with
  | empty =>
    simp only [Multiset.map_zero, Multiset.prod_zero, Multiset.card_zero, pow_zero]
    by_cases hn : n = 0
    · subst hn; simp
    · simp [coeff_one, hn]
  | @cons a s ih =>
    have ha : ‖a‖ ≤ 1 := hs a (Multiset.mem_cons_self a s)
    have hs' : ∀ z ∈ s, ‖z‖ ≤ 1 := fun z hz => hs z (Multiset.mem_cons_of_mem hz)
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, pow_succ]
    set Q := (s.map (fun z => X - C z)).prod
    have hmul : (X - C a) * Q = X * Q - C a * Q := by ring
    rw [hmul, coeff_sub, coeff_C_mul]
    have h1 : ‖(X * Q).coeff n‖ ≤ (2 : ℝ) ^ s.card := by
      cases n with
      | zero => simp
      | succ k =>
        rw [coeff_X_mul]
        exact ih hs' k
    have h2 : ‖a * Q.coeff n‖ ≤ (2 : ℝ) ^ s.card := by
      rw [norm_mul]
      calc ‖a‖ * ‖Q.coeff n‖ ≤ 1 * (2 : ℝ) ^ s.card := mul_le_mul ha (ih hs' n) (norm_nonneg _) zero_le_one
        _ = (2 : ℝ) ^ s.card := one_mul _
    calc ‖(X * Q).coeff n - a * Q.coeff n‖
        ≤ ‖(X * Q).coeff n‖ + ‖a * Q.coeff n‖ := norm_sub_le _ _
      _ ≤ (2 : ℝ) ^ s.card + (2 : ℝ) ^ s.card := add_le_add h1 h2
      _ = (2 : ℝ) ^ s.card * 2 := by ring

private lemma descFactorial_mono_right {m a b : ℕ} (hab : a ≤ b) (hbm : b ≤ m) :
    m.descFactorial a ≤ m.descFactorial b := by
  induction b with
  | zero =>
    have ha0 : a = 0 := Nat.le_zero.mp hab
    subst ha0
    exact le_rfl
  | succ b ih =>
    rcases Nat.eq_or_lt_of_le hab with rfl | hlt
    · exact le_rfl
    · have hab' : a ≤ b := Nat.lt_succ_iff.mp hlt
      have hbm' : b ≤ m := Nat.le_of_succ_le hbm
      have hpos : 1 ≤ m - b := by omega
      rw [Nat.descFactorial_succ, mul_comm]
      calc m.descFactorial a ≤ m.descFactorial b := ih hab' hbm'
        _ = m.descFactorial b * 1 := (mul_one _).symm
        _ ≤ m.descFactorial b * (m - b) := Nat.mul_le_mul_left _ hpos

private lemma descFactorial_mul_le {m i k : ℕ} (hik : i < k) (hkm : k ≤ m) :
    m.descFactorial i * (m - k + 1) ≤ m.descFactorial k := by
  cases k with
  | zero => exact (Nat.not_lt_zero i hik).elim
  | succ k' =>
    have hik' : i ≤ k' := Nat.lt_succ_iff.mp hik
    have hk'm : k' ≤ m := Nat.le_of_succ_le hkm
    rw [Nat.descFactorial_succ, mul_comm]
    have hsub : m - k' = m - (k' + 1) + 1 := by omega
    rw [hsub]
    exact Nat.mul_le_mul_left _ (descFactorial_mono_right hik' hk'm)

theorem OMA.solution : type_of% @OMA.S_mo_102456.main := by
  intro N c
  constructor
  · intro h
    by_contra hnot
    let S : Finset (Fin (N + 1)) := Finset.univ.filter (fun j => c j ≠ 0)
    have hS_ne : S.Nonempty := by
      by_contra hS_empty
      rw [Finset.not_nonempty_iff_eq_empty] at hS_empty
      apply hnot
      refine ⟨0, fun j _ => ?_⟩
      by_contra hcj
      have hj : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hcj⟩
      rw [hS_empty] at hj
      exact Finset.notMem_empty j hj
    let i : Fin (N + 1) := S.min' hS_ne
    let k : Fin (N + 1) := S.max' hS_ne
    have hi_mem : i ∈ S := Finset.min'_mem S hS_ne
    have hk_mem : k ∈ S := Finset.max'_mem S hS_ne
    have hci : c i ≠ 0 := (Finset.mem_filter.mp hi_mem).2
    have hck : c k ≠ 0 := (Finset.mem_filter.mp hk_mem).2
    have hik_le : i ≤ k := Finset.min'_le S k hk_mem
    have hik_ne : i ≠ k := by
      intro heq
      apply hnot
      refine ⟨i, fun j hji => ?_⟩
      by_contra hcj
      have hj : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hcj⟩
      have h1 : i ≤ j := Finset.min'_le S j hj
      have h2 : j ≤ k := Finset.le_max' S j hj
      rw [← heq] at h2
      exact hji (le_antisymm h2 h1)
    have hik : i.val < k.val := lt_of_le_of_ne hik_le (Fin.val_ne_of_ne hik_ne)
    have hc_outside : ∀ j : Fin (N + 1), j.val < i.val ∨ k.val < j.val → c j = 0 := by
      intro j hj_out
      by_contra hcj
      have hj : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hcj⟩
      have h1 : i ≤ j := Finset.min'_le S j hj
      have h2 : j ≤ k := Finset.le_max' S j hj
      rcases hj_out with hlt | hgt
      · exact not_lt_of_ge h1 hlt
      · exact not_lt_of_ge h2 hgt
    obtain ⟨M, hM⟩ := exists_nat_gt (‖c i‖ * (2 : ℝ) ^ (k.val - i.val) / ‖c k‖)
    let m : ℕ := max k.val (M + k.val)
    have hkm : k.val ≤ m := le_max_left _ _
    have hM_le : M ≤ m - k.val := by
      have : M + k.val ≤ m := le_max_right _ _
      omega
    have hconf : Confined (applyDiff c (X ^ m)) := h (X ^ m) (confined_X_pow m)
    let R : ℂ[X] := ∑ j : Fin (N + 1),
      if j.val ≤ k.val then C (c j * (m.descFactorial j.val : ℂ)) * X ^ (k.val - j.val) else 0
    have hfac : applyDiff c (X ^ m) = X ^ (m - k.val) * R := by
      unfold applyDiff
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [iterate_derivative_X_pow]
      by_cases hjk : j.val ≤ k.val
      · simp only [hjk, ite_true]
        have hexp : (m - k.val) + (k.val - j.val) = m - j.val := by omega
        calc C (c j) * (C (m.descFactorial j.val : ℂ) * X ^ (m - j.val))
            = C (c j * (m.descFactorial j.val : ℂ)) * (X ^ (m - k.val) * X ^ (k.val - j.val)) := by
              rw [← pow_add, hexp, map_mul, mul_assoc]
          _ = X ^ (m - k.val) * (C (c j * (m.descFactorial j.val : ℂ)) * X ^ (k.val - j.val)) := by ring
      · simp only [hjk, ite_false, mul_zero]
        have hcj0 : c j = 0 := hc_outside j (Or.inr (lt_of_not_ge hjk))
        simp [hcj0]
    have hR_deg_le : R.natDegree ≤ k.val - i.val := by
      apply natDegree_sum_le_of_forall_le
      intro j _
      by_cases hjk : j.val ≤ k.val
      · simp only [hjk, ite_true]
        by_cases hij : j.val < i.val
        · have hcj0 : c j = 0 := hc_outside j (Or.inl hij)
          simp [hcj0]
        · calc (C (c j * (m.descFactorial j.val : ℂ)) * X ^ (k.val - j.val)).natDegree
              ≤ (C (c j * (m.descFactorial j.val : ℂ))).natDegree + (X ^ (k.val - j.val)).natDegree :=
                natDegree_mul_le
            _ ≤ 0 + (k.val - j.val) := by
                rw [natDegree_C, natDegree_X_pow]
            _ ≤ k.val - i.val := by omega
      · simp [hjk]
    have hR_coeff_top : R.coeff (k.val - i.val) = c i * (m.descFactorial i.val : ℂ) := by
      dsimp only [R]
      rw [finsetSum_coeff, Finset.sum_eq_single i]
      · have hik_le' : i.val ≤ k.val := le_of_lt hik
        simp only [hik_le', ite_true, coeff_C_mul, coeff_X_pow_self, mul_one]
      · intro j _ hji
        by_cases hjk : j.val ≤ k.val
        · simp only [hjk, ite_true, coeff_C_mul, coeff_X_pow]
          by_cases hij : j.val < i.val
          · have hcj0 : c j = 0 := hc_outside j (Or.inl hij)
            simp [hcj0]
          · have hij_gt : i.val < j.val := by
              have : i.val ≠ j.val := fun heq => hji (Fin.ext heq).symm
              omega
            have hne : k.val - j.val ≠ k.val - i.val := by omega
            simp only [hne.symm, ite_false, mul_zero]
        · simp [hjk]
      · intro hi_not
        exact (hi_not (Finset.mem_univ i)).elim
    have hR_top_ne : R.coeff (k.val - i.val) ≠ 0 := by
      rw [hR_coeff_top]
      apply mul_ne_zero hci
      exact Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp (Nat.descFactorial_pos.mpr (le_trans (le_of_lt hik) hkm)))
    have hR_ne : R ≠ 0 := by
      intro h0
      apply hR_top_ne
      simp [h0]
    have hR_deg : R.natDegree = k.val - i.val :=
      le_antisymm hR_deg_le (le_natDegree_of_ne_zero hR_top_ne)
    have hR_lc : R.leadingCoeff = c i * (m.descFactorial i.val : ℂ) := by
      rw [leadingCoeff, hR_deg, hR_coeff_top]
    have hR_coeff_zero : R.coeff 0 = c k * (m.descFactorial k.val : ℂ) := by
      dsimp only [R]
      rw [finsetSum_coeff, Finset.sum_eq_single k]
      · simp only [le_rfl, ite_true, tsub_self, pow_zero, mul_one, coeff_C_zero]
      · intro j _ hjk_ne
        by_cases hjk : j.val ≤ k.val
        · simp only [hjk, ite_true, coeff_C_mul, coeff_X_pow]
          have hjk_lt : j.val < k.val := lt_of_le_of_ne hjk (fun heq => hjk_ne (Fin.ext heq))
          have hne : k.val - j.val ≠ 0 := by omega
          simp only [hne.symm, ite_false, mul_zero]
        · simp [hjk]
      · intro hk_not
        exact (hk_not (Finset.mem_univ k)).elim
    have hroots_bound : ∀ z ∈ R.roots, ‖z‖ ≤ 1 := by
      intro z hz
      have hz_root : R.IsRoot z := (mem_roots hR_ne).mp hz
      have hdiff_ne : applyDiff c (X ^ m) ≠ 0 := by
        rw [hfac]
        exact mul_ne_zero (pow_ne_zero _ X_ne_zero) hR_ne
      have hdiff_root : (applyDiff c (X ^ m)).IsRoot z := by
        rw [IsRoot, hfac, eval_mul, hz_root, mul_zero]
      have hz_seg : z ∈ OMA.S_mo_102456.segment := hconf (mem_rootSet.mpr ⟨hdiff_ne, hdiff_root⟩)
      rcases hz_seg with ⟨x, hx, rfl⟩
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx.1]
      exact hx.2
    have hsplits_R : R.Splits := IsAlgClosed.splits R
    have hR_prod : R = C R.leadingCoeff * (R.roots.map (fun z => X - C z)).prod :=
      hsplits_R.eq_prod_roots
    have hR_card : R.roots.card = k.val - i.val := by
      rw [← hsplits_R.natDegree_eq_card_roots, hR_deg]
    have hbound : ‖R.coeff 0‖ ≤ ‖R.leadingCoeff‖ * (2 : ℝ) ^ (k.val - i.val) := by
      conv_lhs => rw [hR_prod, coeff_C_mul, norm_mul]
      rw [← hR_card]
      exact mul_le_mul_of_nonneg_left (norm_coeff_prod_linear_le R.roots hroots_bound 0) (norm_nonneg _)
    rw [hR_coeff_zero, hR_lc, norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_natCast] at hbound
    have hdesc_le : (m.descFactorial i.val : ℝ) * ((m - k.val + 1 : ℕ) : ℝ) ≤ (m.descFactorial k.val : ℝ) := by
      exact_mod_cast descFactorial_mul_le hik hkm
    have hdesc_i_pos : (0 : ℝ) < (m.descFactorial i.val : ℝ) := by
      exact_mod_cast Nat.descFactorial_pos.mpr (le_trans (le_of_lt hik) hkm)
    have hck_pos : (0 : ℝ) < ‖c k‖ := norm_pos_iff.mpr hck
    have hmul_le : ‖c k‖ * ((m.descFactorial i.val : ℝ) * ((m - k.val + 1 : ℕ) : ℝ)) ≤
        ‖c i‖ * (m.descFactorial i.val : ℝ) * (2 : ℝ) ^ (k.val - i.val) :=
      le_trans (mul_le_mul_of_nonneg_left hdesc_le (norm_nonneg _)) hbound
    have hcancel : ‖c k‖ * ((m - k.val + 1 : ℕ) : ℝ) ≤ ‖c i‖ * (2 : ℝ) ^ (k.val - i.val) := by
      have : (m.descFactorial i.val : ℝ) * (‖c k‖ * ((m - k.val + 1 : ℕ) : ℝ)) ≤
          (m.descFactorial i.val : ℝ) * (‖c i‖ * (2 : ℝ) ^ (k.val - i.val)) := by
        linarith
      exact le_of_mul_le_mul_left this hdesc_i_pos
    have hM_lt : ‖c i‖ * (2 : ℝ) ^ (k.val - i.val) < ‖c k‖ * ((m - k.val + 1 : ℕ) : ℝ) := by
      have h1 : (M : ℝ) < ((m - k.val + 1 : ℕ) : ℝ) := by
        exact_mod_cast Nat.lt_succ_of_le hM_le
      have h2 : ‖c i‖ * (2 : ℝ) ^ (k.val - i.val) / ‖c k‖ < ((m - k.val + 1 : ℕ) : ℝ) :=
        lt_trans hM h1
      linarith [(div_lt_iff₀ hck_pos).mp h2]
    linarith
  · rintro ⟨i, hi⟩ p hp
    have heq : applyDiff c p = C (c i) * derivative^[i.val] p := by
      unfold applyDiff
      rw [Finset.sum_eq_single i]
      · intro j _ hji
        simp [hi j hji]
      · intro hi_not
        exact (hi_not (Finset.mem_univ i)).elim
    rw [heq]
    exact confined_C_mul (c i) (derivative^[i.val] p) (confined_iterate_derivative i.val p hp)

end
