import OMAStatements.S_oeis_a296056

open scoped BigOperators

namespace OMA.A296056Proof

open OMA.S_oeis_a296056

/-! ### Pochhammer symbols and Catalan numbers -/

private def poch (a : ℚ) : ℕ → ℚ
  | 0 => 1
  | n + 1 => poch a n * (a + n)

private lemma poch_zero (a : ℚ) : poch a 0 = 1 := rfl

private lemma poch_succ (a : ℚ) (n : ℕ) : poch a (n + 1) = poch a n * (a + n) := rfl

private lemma poch_add (a : ℚ) (m n : ℕ) : poch a (m + n) = poch a m * poch (a + m) n := by
  induction n with
  | zero => simp [poch]
  | succ k ih =>
    rw [← Nat.add_assoc, poch_succ, poch_succ, ih]
    push_cast; ring

private lemma poch_succ_left (a : ℚ) (n : ℕ) : poch a (n + 1) = a * poch (a + 1) n := by
  have h := poch_add a 1 n
  rw [add_comm 1 n] at h
  simpa [poch] using h

private lemma poch_pos {a : ℚ} (ha : 0 < a) (n : ℕ) : 0 < poch a n := by
  induction n with
  | zero => simp [poch]
  | succ k ih =>
    rw [poch_succ]
    have hpos : (0 : ℚ) < a + k := by positivity
    exact mul_pos ih hpos

private lemma poch_ne_zero {a : ℚ} (ha : 0 < a) (n : ℕ) : poch a n ≠ 0 :=
  (poch_pos ha n).ne'

private lemma poch_half_mul (m : ℕ) :
    (4 : ℚ) ^ m * (m.factorial : ℚ) * poch (1 / 2) m = ((2 * m).factorial : ℚ) := by
  induction m with
  | zero => simp [poch]
  | succ k ih =>
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by omega, Nat.factorial_succ, Nat.factorial_succ,
      pow_succ, Nat.factorial_succ, poch_succ]
    push_cast
    have h : (4 : ℚ) ^ k * 4 * ((k + 1) * (k.factorial : ℚ)) * (poch (1 / 2) k * (1 / 2 + k)) =
        (2 * k + 1 + 1) * (2 * k + 1) * ((4 : ℚ) ^ k * (k.factorial : ℚ) * poch (1 / 2) k) := by ring
    rw [h, ih]; ring

private lemma catalan_mul_succ (m : ℕ) :
    (m + 1) * catalanNum m = Nat.choose (2 * m) m := by
  unfold catalanNum
  apply Nat.mul_div_cancel'
  have hrel : (m + 1) * Nat.choose (2 * m) (m + 1) = m * Nat.choose (2 * m) m := by
    have h1 := Nat.choose_succ_right_eq (2 * m) m
    have h2 : 2 * m - m = m := by omega
    rw [h2] at h1
    linarith
  have hle : Nat.choose (2 * m) (m + 1) ≤ Nat.choose (2 * m) m := by nlinarith
  refine ⟨Nat.choose (2 * m) m - Nat.choose (2 * m) (m + 1), ?_⟩
  zify [hle] at hrel ⊢
  linarith

private lemma inv_catalanNum (m : ℕ) :
    (1 : ℚ) / (catalanNum m : ℚ) = ((m + 1).factorial : ℚ) / ((4 : ℚ) ^ m * poch (1 / 2) m) := by
  have hc_pos : 0 < catalanNum m := by
    have h1 : 0 < Nat.choose (2 * m) m := Nat.choose_pos (by omega)
    have h2 := catalan_mul_succ m
    nlinarith
  have hch_eq : (Nat.choose (2 * m) m : ℚ) * (m.factorial : ℚ) * (m.factorial : ℚ) =
      ((2 * m).factorial : ℚ) := by
    have h := Nat.choose_mul_factorial_mul_factorial (show m ≤ 2 * m by omega)
    rw [show 2 * m - m = m by omega] at h
    exact_mod_cast h
  have hcat_q : ((m + 1 : ℕ) : ℚ) * (catalanNum m : ℚ) = (Nat.choose (2 * m) m : ℚ) := by
    exact_mod_cast catalan_mul_succ m
  have h4ne : (4 : ℚ) ^ m * poch (1 / 2) m ≠ 0 :=
    mul_ne_zero (by positivity) (poch_ne_zero (by norm_num) m)
  have hcne : (catalanNum m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hfne : (m.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  rw [div_eq_div_iff hcne h4ne, one_mul, Nat.factorial_succ]
  push_cast
  have hmul : (m.factorial : ℚ) * ((4 : ℚ) ^ m * poch (1 / 2) m) =
      (m.factorial : ℚ) * (((m : ℚ) + 1) * (m.factorial : ℚ) * (catalanNum m : ℚ)) := by
    have h1 := poch_half_mul m
    rw [← hch_eq, ← hcat_q] at h1
    push_cast at h1
    linarith
  exact mul_left_cancel₀ hfne hmul

private lemma poch_eq_prod (a : ℚ) (n : ℕ) :
    poch a n = ∏ t ∈ Finset.range n, (a + t) := by
  induction n with
  | zero => simp [poch]
  | succ k ih => rw [poch_succ, Finset.prod_range_succ, ih]

/-! ### Finite difference identities in `ℚ` -/

private lemma fin_diff_shift (k : ℕ) (f : ℕ → ℚ) :
    ∑ j ∈ Finset.range (k + 2), (-1 : ℚ) ^ (k + 1 - j) * (Nat.choose (k + 1) j : ℚ) * f j =
      ∑ j ∈ Finset.range (k + 1), (-1 : ℚ) ^ (k - j) * (Nat.choose k j : ℚ) * (f (j + 1) - f j) := by
  rw [Finset.sum_range_succ']
  have h1 : ∑ j ∈ Finset.range (k + 1),
      (-1 : ℚ) ^ (k + 1 - (j + 1)) * (Nat.choose (k + 1) (j + 1) : ℚ) * f (j + 1) =
      ∑ j ∈ Finset.range (k + 1),
        (-1 : ℚ) ^ (k - j) * (Nat.choose k j : ℚ) * f (j + 1) +
      ∑ j ∈ Finset.range (k + 1),
        (-1 : ℚ) ^ (k - j) * (Nat.choose k (j + 1) : ℚ) * f (j + 1) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [show k + 1 - (j + 1) = k - j by omega, Nat.choose_succ_succ]
    push_cast; ring
  rw [h1]
  have h2 : ∑ j ∈ Finset.range (k + 1),
        (-1 : ℚ) ^ (k - j) * (Nat.choose k (j + 1) : ℚ) * f (j + 1) +
      (-1 : ℚ) ^ (k + 1 - 0) * (Nat.choose (k + 1) 0 : ℚ) * f 0 =
      -(∑ j ∈ Finset.range (k + 1), (-1 : ℚ) ^ (k - j) * (Nat.choose k j : ℚ) * f j) := by
    rw [Finset.sum_range_succ' (fun j => (-1 : ℚ) ^ (k - j) * (Nat.choose k j : ℚ) * f j) k]
    rw [Finset.sum_range_succ (fun j => (-1 : ℚ) ^ (k - j) * (Nat.choose k (j + 1) : ℚ) * f (j + 1)) k]
    have hc0 : Nat.choose k (k + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
    rw [hc0]
    simp only [Nat.choose_zero_right, Nat.sub_zero, Nat.cast_zero, Nat.cast_one,
      mul_zero, zero_mul, add_zero, mul_one]
    have hneg : ∑ j ∈ Finset.range k,
        (-1 : ℚ) ^ (k - j) * (Nat.choose k (j + 1) : ℚ) * f (j + 1) =
        -(∑ j ∈ Finset.range k, (-1 : ℚ) ^ (k - (j + 1)) * (Nat.choose k (j + 1) : ℚ) * f (j + 1)) := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro j hj
      have hjlt : j < k := Finset.mem_range.mp hj
      rw [show k - j = (k - (j + 1)) + 1 by omega, pow_succ]
      ring
    rw [hneg, pow_succ]
    ring
  rw [add_assoc, h2, ← sub_eq_add_neg, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _; ring

private lemma fin_diff_poly_zero :
    ∀ (k : ℕ) (P : Polynomial ℚ), P.degree < (k : WithBot ℕ) →
      ∑ j ∈ Finset.range (k + 1), (-1 : ℚ) ^ (k - j) * (Nat.choose k j : ℚ) * P.eval (j : ℚ) = 0 := by
  intro k
  induction k with
  | zero =>
    intro P hP
    have hP0 : P = 0 := by
      by_contra hne
      have h0 : (0 : WithBot ℕ) ≤ P.degree := by
        rw [Polynomial.degree_eq_natDegree hne]; exact WithBot.coe_le_coe.mpr (Nat.zero_le _)
      exact not_lt_of_ge h0 hP
    simp [hP0]
  | succ k ih =>
    intro P hP
    rw [fin_diff_shift]
    set Q : Polynomial ℚ := P.comp (Polynomial.X + 1) - P
    have hQeval : ∀ j : ℕ, P.eval ((j + 1 : ℕ) : ℚ) - P.eval (j : ℚ) = Q.eval (j : ℚ) := by
      intro j
      simp [Q, Polynomial.eval_sub, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X,
        Polynomial.eval_one]
    simp_rw [hQeval]
    apply ih Q
    by_cases hP0 : P = 0
    · simp [Q, hP0]
    · have hnd : P.natDegree ≤ k := by
        rw [Polynomial.degree_eq_natDegree hP0] at hP
        exact Nat.lt_succ_iff.mp (WithBot.coe_lt_coe.mp hP)
      by_cases hQ0 : Q = 0
      · simp [hQ0]
      · rw [Polynomial.degree_eq_natDegree hQ0]
        apply WithBot.coe_lt_coe.mpr
        -- Every coefficient of Q of degree >= k is 0!
        have hcoeff : ∀ d ≥ k, Q.coeff d = 0 := by
          intro d hd
          by_cases hdk : d = k
          · rw [hdk]
            have hcomp : (P.comp (Polynomial.X + 1)).coeff k = P.coeff k := by
              rw [Polynomial.comp_eq_sum_left, Polynomial.sum_def, Polynomial.finsetSum_coeff]
              rw [Finset.sum_eq_single k]
              · rw [Polynomial.coeff_C_mul]
                have hmon : ((Polynomial.X + 1 : Polynomial ℚ) ^ k).coeff k = 1 := by
                  have h1C : (Polynomial.X + 1 : Polynomial ℚ) = Polynomial.X + Polynomial.C 1 := rfl
                  rw [h1C]
                  have hm : ((Polynomial.X + Polynomial.C (1 : ℚ)) ^ k).Monic :=
                    (Polynomial.monic_X_add_C 1).pow k
                  have hd1 : ((Polynomial.X + Polynomial.C (1 : ℚ)) ^ k).natDegree = k := by
                    rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_add_C, mul_one]
                  have hlc := hm.leadingCoeff
                  rwa [Polynomial.leadingCoeff, hd1] at hlc
                rw [hmon, mul_one]
              · intro b hb hbk
                have hblt : b < k := by
                  have hle : b ≤ P.natDegree := Polynomial.le_natDegree_of_mem_supp b hb
                  omega
                rw [Polynomial.coeff_C_mul]
                have hcz : ((Polynomial.X + 1 : Polynomial ℚ) ^ b).coeff k = 0 := by
                  apply Polynomial.coeff_eq_zero_of_natDegree_lt
                  have h1C : (Polynomial.X + 1 : Polynomial ℚ) = Polynomial.X + Polynomial.C 1 := rfl
                  rw [h1C, Polynomial.natDegree_pow, Polynomial.natDegree_X_add_C, mul_one]
                  exact hblt
                rw [hcz, mul_zero]
              · intro hk_not
                have hz : P.coeff k = 0 := Polynomial.notMem_support_iff.mp hk_not
                simp [hz]
            simp [Q, hcomp]
          · have hdgt : P.natDegree < d := by omega
            have h1 : P.coeff d = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt hdgt
            have h2 : (P.comp (Polynomial.X + 1)).coeff d = 0 := by
              apply Polynomial.coeff_eq_zero_of_natDegree_lt
              have h1C : (Polynomial.X + 1 : Polynomial ℚ) = Polynomial.X + Polynomial.C 1 := rfl
              rw [h1C, Polynomial.natDegree_comp, Polynomial.natDegree_X_add_C, mul_one]
              exact hdgt
            simp [Q, h1, h2]
        by_contra hge
        have hle : k ≤ Q.natDegree := Nat.le_of_not_lt hge
        exact (Polynomial.leadingCoeff_ne_zero.mpr hQ0) (hcoeff Q.natDegree hle)

private lemma fin_diff_inv :
    ∀ (k : ℕ) (a : ℚ), (∀ j ≤ k, a + j ≠ 0) →
      ∑ j ∈ Finset.range (k + 1), (-1 : ℚ) ^ (k - j) * (Nat.choose k j : ℚ) / (a + j) =
        (-1 : ℚ) ^ k * (k.factorial : ℚ) / poch a (k + 1) := by
  intro k
  induction k with
  | zero =>
    intro a _
    simp [poch]
  | succ k ih =>
    intro a ha
    have hshift := fin_diff_shift k (fun j => (1 : ℚ) / (a + j))
    simp only [mul_one_div] at hshift
    rw [hshift]
    have hsplit : ∑ j ∈ Finset.range (k + 1),
        (-1 : ℚ) ^ (k - j) * (Nat.choose k j : ℚ) * (1 / (a + ↑(j + 1)) - 1 / (a + ↑j)) =
        (∑ j ∈ Finset.range (k + 1), (-1 : ℚ) ^ (k - j) * (Nat.choose k j : ℚ) / ((a + 1) + j)) -
        (∑ j ∈ Finset.range (k + 1), (-1 : ℚ) ^ (k - j) * (Nat.choose k j : ℚ) / (a + j)) := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro j _
      push_cast; ring
    rw [hsplit,
      ih (a + 1) (fun j hj => by
        have := ha (j + 1) (by omega)
        intro h; apply this; push_cast; linarith),
      ih a (fun j hj => ha j (by omega))]
    have hp1 : poch (a + 1) (k + 1) ≠ 0 := by
      rw [poch_eq_prod]
      apply Finset.prod_ne_zero_iff.mpr
      intro t ht
      have := ha (t + 1) (by have := Finset.mem_range.mp ht; omega)
      intro h; apply this; push_cast; linarith
    have hp0 : poch a (k + 1) ≠ 0 := by
      rw [poch_eq_prod]
      apply Finset.prod_ne_zero_iff.mpr
      intro t ht
      exact ha t (by have := Finset.mem_range.mp ht; omega)
    have hrel1 : poch a (k + 2) = a * poch (a + 1) (k + 1) := poch_succ_left a (k + 1)
    have hrel2 : poch a (k + 2) = poch a (k + 1) * (a + ↑(k + 1)) := poch_succ a (k + 1)
    have ha0 : a ≠ 0 := by simpa using ha 0 (Nat.zero_le _)
    have hp2 : poch a (k + 2) ≠ 0 := by rw [hrel1]; exact mul_ne_zero ha0 hp1
    rw [div_sub_div _ _ hp1 hp0, div_eq_div_iff (mul_ne_zero hp1 hp0) hp2]
    rw [Nat.factorial_succ, pow_succ, hrel1]
    push_cast
    have hcomb2 : a * poch (a + 1) (k + 1) = poch a (k + 1) * (a + (k + 1)) := by
      rw [← hrel1, hrel2]; push_cast; rfl
    linear_combination -((-1 : ℚ) ^ k * (k.factorial : ℚ) * poch (a + 1) (k + 1)) * hcomb2

/-! ### Lower-triangular orthogonalization `L * A_n = U` -/

private def Lcoeff (k j : ℕ) : ℚ :=
  if k = 0 then if j = 0 then 1 else 0
  else if k = 1 then if j = 0 then -1 else if j = 1 then 1 else 0
  else if j ≤ k then
    (-1 : ℚ) ^ (k - j) * (Nat.choose k j : ℚ) * poch ((k : ℚ) - 1 / 2) j * (4 : ℚ) ^ j /
      ((j + 1).factorial : ℚ)
  else 0

private lemma Lcoeff_eq_zero_of_gt {k j : ℕ} (h : k < j) : Lcoeff k j = 0 := by
  unfold Lcoeff
  split_ifs <;> first | rfl | omega

private lemma Lcoeff_diag_ge2 {k : ℕ} (hk : 2 ≤ k) :
    Lcoeff k k = poch ((k : ℚ) - 1 / 2) k * (4 : ℚ) ^ k / ((k + 1).factorial : ℚ) := by
  unfold Lcoeff
  rw [if_neg (by omega), if_neg (by omega), if_pos (le_refl k), Nat.sub_self, pow_zero,
    Nat.choose_self, Nat.cast_one, one_mul, one_mul]

private lemma factorial_add_eq_mul_prod (m j : ℕ) :
    ((m + j + 1).factorial : ℚ) =
      ((j + 1).factorial : ℚ) * (∏ t ∈ Finset.range m, ((j : ℚ) + (2 + (t : ℚ)))) := by
  induction m with
  | zero => simp
  | succ r ihr =>
    rw [show r + 1 + j + 1 = (r + j + 1) + 1 by omega, Nat.factorial_succ, Finset.prod_range_succ]
    push_cast
    rw [ihr]; ring

private lemma prod_poch_eval_rem {k : ℕ} (hk : 2 ≤ k) :
    (-1 : ℚ) ^ k * (∏ t ∈ Finset.range k, ((1 / 2 - (k : ℚ)) + (2 + (t : ℚ)))) =
      (3 / 4 : ℚ) * poch (1 / 2) (k - 2) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [Nat.add_sub_cancel_left]
  clear hk
  induction m with
  | zero =>
    simp [Finset.prod_range_succ, poch]
    norm_num
  | succ r ih =>
    rw [show 2 + (r + 1) = (2 + r) + 1 by omega, Finset.prod_range_succ', poch_succ, pow_succ]
    have hshift : ∏ t ∈ Finset.range (2 + r),
        ((1 / 2 - ((2 + r + 1 : ℕ) : ℚ)) + (2 + ((t + 1 : ℕ) : ℚ))) =
        ∏ t ∈ Finset.range (2 + r),
          ((1 / 2 - ((2 + r : ℕ) : ℚ)) + (2 + (t : ℚ))) := by
      apply Finset.prod_congr rfl
      intro t _; push_cast; ring
    rw [hshift]
    have h0 : ((1 / 2 - ((2 + r + 1 : ℕ) : ℚ)) + (2 + ((0 : ℕ) : ℚ))) = -((1 / 2 : ℚ) + (r : ℚ)) := by
      push_cast; ring
    rw [h0]
    linear_combination ((1 / 2 : ℚ) + (r : ℚ)) * ih

private lemma U_below_diag {k i : ℕ} (hik : i < k) :
    ∑ j ∈ Finset.range (k + 1), Lcoeff k j * ((1 : ℚ) / (catalanNum (i + j) : ℚ)) = 0 := by
  by_cases hk1 : k = 1
  · subst hk1
    have hi0 : i = 0 := by omega
    subst hi0
    simp [Finset.sum_range_succ, Lcoeff, catalanNum]
  · have hk2 : 2 ≤ k := by omega
    have hterm : ∀ j ∈ Finset.range (k + 1),
        Lcoeff k j * ((1 : ℚ) / (catalanNum (i + j) : ℚ)) =
        (1 / ((4 : ℚ) ^ i * poch (1 / 2) (k - 1))) *
          ((-1 : ℚ) ^ (k - j) * (Nat.choose k j : ℚ) *
            ((∏ t ∈ Finset.range (k - 1 - i), ((j : ℚ) + (1 / 2 + (i : ℚ) + (t : ℚ)))) *
             (∏ t ∈ Finset.range i, ((j : ℚ) + (2 + (t : ℚ)))))) := by
      intro j hj
      have hjle : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      unfold Lcoeff
      rw [if_neg (by omega), if_neg (by omega), if_pos hjle, inv_catalanNum]
      have hfac := factorial_add_eq_mul_prod i j
      have hpoch1 : poch (1 / 2) (k - 1 + j) = poch (1 / 2) (k - 1) * poch ((k : ℚ) - 1 / 2) j := by
        rw [poch_add]
        congr 2
        have : ((k - 1 : ℕ) : ℚ) = (k : ℚ) - 1 := by
          rw [Nat.cast_sub (by omega)]; norm_num
        rw [this]; ring
      have hpoch2 : poch (1 / 2) (k - 1 + j) =
          poch (1 / 2) (i + j) * (∏ t ∈ Finset.range (k - 1 - i), ((j : ℚ) + (1 / 2 + (i : ℚ) + (t : ℚ)))) := by
        rw [show k - 1 + j = (i + j) + (k - 1 - i) by omega, poch_add]
        congr 1
        rw [poch_eq_prod]
        apply Finset.prod_congr rfl
        intro t _; push_cast; ring
      have h4pow : (4 : ℚ) ^ (i + j) = (4 : ℚ) ^ i * (4 : ℚ) ^ j := pow_add 4 i j
      have hne1 : ((j + 1).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hne2 : (4 : ℚ) ^ i ≠ 0 := by positivity
      have hne3 : (4 : ℚ) ^ j ≠ 0 := by positivity
      have hne4 : poch (1 / 2) (i + j) ≠ 0 := poch_ne_zero (by norm_num) _
      have hne5 : poch (1 / 2) (k - 1) ≠ 0 := poch_ne_zero (by norm_num) _
      rw [hfac, h4pow]
      set Pj := poch ((k : ℚ) - 1 / 2) j
      set Prod1 := ∏ t ∈ Finset.range (k - 1 - i), ((j : ℚ) + (1 / 2 + (i : ℚ) + (t : ℚ)))
      set Prod2 := ∏ t ∈ Finset.range i, ((j : ℚ) + (2 + (t : ℚ)))
      have hcomb : Pj * poch (1 / 2) (k - 1) = poch (1 / 2) (i + j) * Prod1 := by
        rw [mul_comm, ← hpoch1, hpoch2]
      field_simp [hne1, hne2, hne3, hne4, hne5]
      linear_combination ((Nat.choose k j : ℚ) * Prod2) * hcomb
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    set P : Polynomial ℚ :=
      (∏ t ∈ Finset.range (k - 1 - i), (Polynomial.X + Polynomial.C (1 / 2 + (i : ℚ) + (t : ℚ)))) *
      (∏ t ∈ Finset.range i, (Polynomial.X + Polynomial.C (2 + (t : ℚ))))
    have hPeval : ∀ j : ℕ, P.eval (j : ℚ) =
        (∏ t ∈ Finset.range (k - 1 - i), ((j : ℚ) + (1 / 2 + (i : ℚ) + (t : ℚ)))) *
        (∏ t ∈ Finset.range i, ((j : ℚ) + (2 + (t : ℚ)))) := by
      intro j
      simp [P, Polynomial.eval_mul, Polynomial.eval_prod]
    simp_rw [← hPeval]
    have hPdeg : P.degree < (k : WithBot ℕ) := by
      have hdeg_prod : ∀ (s : Finset ℕ) (f : ℕ → ℚ),
          (∏ t ∈ s, (Polynomial.X + Polynomial.C (f t))).degree ≤ (s.card : WithBot ℕ) := by
        intro s f
        classical
        induction s using Finset.induction with
        | empty => simp
        | insert a s ha ihs =>
          rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
          calc ((Polynomial.X + Polynomial.C (f a)) * ∏ t ∈ s, (Polynomial.X + Polynomial.C (f t))).degree
              ≤ (Polynomial.X + Polynomial.C (f a)).degree + (∏ t ∈ s, (Polynomial.X + Polynomial.C (f t))).degree :=
                Polynomial.degree_mul_le _ _
            _ ≤ (1 : WithBot ℕ) + (s.card : WithBot ℕ) := by
                have hd1 : (Polynomial.X + Polynomial.C (f a)).degree = 1 := Polynomial.degree_X_add_C _
                rw [hd1]; exact add_le_add (le_refl 1) ihs
            _ = ((s.card + 1 : ℕ) : WithBot ℕ) := by norm_cast; omega
      have hd1 := hdeg_prod (Finset.range (k - 1 - i)) (fun t => 1 / 2 + (i : ℚ) + (t : ℚ))
      have hd2 := hdeg_prod (Finset.range i) (fun t => 2 + (t : ℚ))
      simp only [Finset.card_range] at hd1 hd2
      have hmul_le : P.degree ≤ ((k - 1 - i : ℕ) : WithBot ℕ) + (i : WithBot ℕ) :=
        le_trans (Polynomial.degree_mul_le _ _) (add_le_add hd1 hd2)
      have hsum_lt : ((k - 1 - i : ℕ) : WithBot ℕ) + (i : WithBot ℕ) < (k : WithBot ℕ) := by
        norm_cast; omega
      exact lt_of_le_of_lt hmul_le hsum_lt
    rw [fin_diff_poly_zero k P hPdeg, mul_zero]

private lemma U_diag_ge2 {k : ℕ} (hk : 2 ≤ k) :
    ∑ j ∈ Finset.range (k + 1), Lcoeff k j * ((1 : ℚ) / (catalanNum (k + j) : ℚ)) =
      (3 / 4 : ℚ) * (k.factorial : ℚ) /
        ((4 : ℚ) ^ k * ((k : ℚ) - 3 / 2) * poch ((k : ℚ) - 1 / 2) (k + 1)) := by
  set Q : Polynomial ℚ := ∏ t ∈ Finset.range k, (Polynomial.X + Polynomial.C (2 + (t : ℚ)))
  set r : ℚ := 1 / 2 - (k : ℚ)
  -- Polynomial division: Q = (X - C r) * q + C (Q.eval r) with q.degree < k
  have hdvd : (Polynomial.X - Polynomial.C r) ∣ (Q - Polynomial.C (Q.eval r)) := by
    rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_C, sub_self]
  rcases hdvd with ⟨q, hq⟩
  have hQ_decomp : ∀ j : ℕ, Q.eval (j : ℚ) = ((j : ℚ) + ((k : ℚ) - 1 / 2)) * q.eval (j : ℚ) + Q.eval r := by
    intro j
    have h := congrArg (Polynomial.eval (j : ℚ)) hq
    simp only [Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X, r] at h
    linarith
  have hq_deg : q.degree < (k : WithBot ℕ) := by
    have hQdeg : Q.degree = (k : WithBot ℕ) := by
      have hmon : Q.Monic := Polynomial.monic_prod_of_monic _ _ (fun t _ => Polynomial.monic_X_add_C _)
      rw [Polynomial.degree_eq_natDegree hmon.ne_zero]
      have hnd : Q.natDegree = k := by
        rw [Polynomial.natDegree_prod_of_monic _ _ (fun t _ => Polynomial.monic_X_add_C _)]
        simp_rw [Polynomial.natDegree_X_add_C]
        simp
      rw [hnd]
    by_cases hq0 : q = 0
    · simp [hq0]
    · have hsub_deg : (Q - Polynomial.C (Q.eval r)).degree ≤ (k : WithBot ℕ) := by
        calc (Q - Polynomial.C (Q.eval r)).degree
            ≤ max Q.degree (Polynomial.C (Q.eval r)).degree := Polynomial.degree_sub_le _ _
          _ ≤ (k : WithBot ℕ) := max_le (le_of_eq hQdeg) (le_trans Polynomial.degree_C_le (WithBot.coe_le_coe.mpr (Nat.zero_le k)))
      have hmul_deg : ((Polynomial.X - Polynomial.C r) * q).degree = 1 + q.degree := by
        rw [Polynomial.degree_mul, Polynomial.degree_X_sub_C]
      rw [hq, hmul_deg] at hsub_deg
      rw [Polynomial.degree_eq_natDegree hq0] at hsub_deg ⊢
      norm_cast at hsub_deg ⊢
      omega
  have hterm : ∀ j ∈ Finset.range (k + 1),
      Lcoeff k j * ((1 : ℚ) / (catalanNum (k + j) : ℚ)) =
      (1 / ((4 : ℚ) ^ k * poch (1 / 2) (k - 1))) *
        ((-1 : ℚ) ^ (k - j) * (Nat.choose k j : ℚ) * q.eval (j : ℚ) +
         Q.eval r * ((-1 : ℚ) ^ (k - j) * (Nat.choose k j : ℚ) / (((k : ℚ) - 1 / 2) + (j : ℚ)))) := by
    intro j hj
    have hjle : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    unfold Lcoeff
    rw [if_neg (by omega), if_neg (by omega), if_pos hjle, inv_catalanNum]
    have hfac : ((k + j + 1).factorial : ℚ) = ((j + 1).factorial : ℚ) * Q.eval (j : ℚ) := by
      have hQe : Q.eval (j : ℚ) = ∏ t ∈ Finset.range k, ((j : ℚ) + (2 + (t : ℚ))) := by
        simp [Q, Polynomial.eval_prod]
      rw [hQe]
      exact factorial_add_eq_mul_prod k j
    have hpoch_k : poch (1 / 2) (k + j) =
        poch (1 / 2) (k - 1) * poch ((k : ℚ) - 1 / 2) j * (((k : ℚ) - 1 / 2) + (j : ℚ)) := by
      rw [show k + j = (k - 1) + (j + 1) by omega, poch_add, poch_succ]
      have hcast : (1 / 2 : ℚ) + ((k - 1 : ℕ) : ℚ) = (k : ℚ) - 1 / 2 := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      rw [hcast, ← mul_assoc]
    have h4pow : (4 : ℚ) ^ (k + j) = (4 : ℚ) ^ k * (4 : ℚ) ^ j := pow_add 4 k j
    have hne1 : ((j + 1).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hne2 : (4 : ℚ) ^ k ≠ 0 := by positivity
    have hne3 : (4 : ℚ) ^ j ≠ 0 := by positivity
    have hne4 : poch (1 / 2) (k - 1) ≠ 0 := poch_ne_zero (by norm_num) _
    have hne5 : poch ((k : ℚ) - 1 / 2) j ≠ 0 := poch_ne_zero (by
      have : (2 : ℚ) ≤ (k : ℚ) := by exact_mod_cast hk
      linarith) _
    have hne6 : ((k : ℚ) - 1 / 2) + (j : ℚ) ≠ 0 := by
      have : (2 : ℚ) ≤ (k : ℚ) := by exact_mod_cast hk
      linarith
    rw [hfac, hQ_decomp j, hpoch_k, h4pow]
    set Pj := poch ((k : ℚ) - 1 / 2) j
    set dkj := ((k : ℚ) - 1 / 2) + (j : ℚ)
    have hdkj : (j : ℚ) + ((k : ℚ) - 1 / 2) = dkj := add_comm _ _
    rw [hdkj]
    field_simp [hne1, hne2, hne3, hne4, hne5, hne6]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, Finset.sum_add_distrib,
    fin_diff_poly_zero k q hq_deg, zero_add, ← Finset.mul_sum]
  rw [fin_diff_inv k ((k : ℚ) - 1 / 2) (fun j _ => by
    have : (2 : ℚ) ≤ (k : ℚ) := by exact_mod_cast hk
    linarith)]
  have hQeval_r : Q.eval r = ∏ t ∈ Finset.range k, ((1 / 2 - (k : ℚ)) + (2 + (t : ℚ))) := by
    simp [Q, r, Polynomial.eval_prod]
  have hrem := prod_poch_eval_rem hk
  rw [← hQeval_r] at hrem
  have hpoch_split : poch (1 / 2) (k - 1) = poch (1 / 2) (k - 2) * ((k : ℚ) - 3 / 2) := by
    rw [show k - 1 = (k - 2) + 1 by omega, poch_succ]
    congr 1
    rw [Nat.cast_sub hk]; push_cast; ring
  have hne_p2 : poch (1 / 2) (k - 2) ≠ 0 := poch_ne_zero (by norm_num) _
  have hne_k3 : (k : ℚ) - 3 / 2 ≠ 0 := by
    have : (2 : ℚ) ≤ (k : ℚ) := by exact_mod_cast hk
    linarith
  have hne_4k : (4 : ℚ) ^ k ≠ 0 := by positivity
  have hne_pk : poch ((k : ℚ) - 1 / 2) (k + 1) ≠ 0 := poch_ne_zero (by
    have : (2 : ℚ) ≤ (k : ℚ) := by exact_mod_cast hk
    linarith) _
  rw [hpoch_split]
  set Pk := poch ((k : ℚ) - 1 / 2) (k + 1)
  set K3 := (k : ℚ) - 3 / 2
  have hQr : Q.eval r * ((-1 : ℚ) ^ k * (k.factorial : ℚ) / Pk) =
      (3 / 4 : ℚ) * poch (1 / 2) (k - 2) * (k.factorial : ℚ) / Pk := by
    rw [mul_div_assoc', ← mul_assoc, mul_comm (Q.eval r), hrem]
  rw [hQr]
  field_simp [hne_p2, hne_k3, hne_4k, hne_pk]

/-! ### Exact integrality of each pivot inverse `L[k,k] / U[k,k]` -/

private lemma pivot_inv_is_int_ge2 {k : ℕ} (hk : 2 ≤ k) :
    ∃ z : ℤ,
      Lcoeff k k /
        ((3 / 4 : ℚ) * (k.factorial : ℚ) /
          ((4 : ℚ) ^ k * ((k : ℚ) - 3 / 2) * poch ((k : ℚ) - 1 / 2) (k + 1))) = (z : ℚ) := by
  -- First express poch (k - 1/2) k * 4^k / k! = 2 * C(4k - 2, 2k - 2)!
  have hpoch_binom :
      (4 : ℚ) ^ k * poch ((k : ℚ) - 1 / 2) k =
        2 * (k.factorial : ℚ) * (Nat.choose (4 * k - 2) (2 * k - 2) : ℚ) := by
    -- Multiply both sides by poch (1/2) (k - 1) * (k - 1)! * 4^(k - 1) = (2k - 2)!
    have hmul : (4 : ℚ) ^ (k - 1) * ((k - 1).factorial : ℚ) * poch (1 / 2) (k - 1) =
        ((2 * (k - 1)).factorial : ℚ) := poch_half_mul (k - 1)
    have hmul2 : (4 : ℚ) ^ (2 * k - 1) * ((2 * k - 1).factorial : ℚ) * poch (1 / 2) (2 * k - 1) =
        ((2 * (2 * k - 1)).factorial : ℚ) := poch_half_mul (2 * k - 1)
    have hpoch_split : poch (1 / 2) (2 * k - 1) = poch (1 / 2) (k - 1) * poch ((k : ℚ) - 1 / 2) k := by
      rw [show 2 * k - 1 = (k - 1) + k by omega, poch_add]
      congr 2
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    have hchoose : (Nat.choose (4 * k - 2) (2 * k - 2) : ℚ) * ((2 * k - 2).factorial : ℚ) * ((2 * k).factorial : ℚ) =
        ((4 * k - 2).factorial : ℚ) := by
      have h := Nat.choose_mul_factorial_mul_factorial (show 2 * k - 2 ≤ 4 * k - 2 by omega)
      rw [show 4 * k - 2 - (2 * k - 2) = 2 * k by omega] at h
      exact_mod_cast h
    have h2k_fac : ((2 * k).factorial : ℚ) = (2 * (k : ℚ)) * ((2 * k - 1).factorial : ℚ) := by
      have : 2 * k = (2 * k - 1) + 1 := by omega
      conv_lhs => rw [this, Nat.factorial_succ]
      push_cast; rw [Nat.cast_sub (by omega)]; push_cast; ring
    have hk_fac : (k.factorial : ℚ) = (k : ℚ) * ((k - 1).factorial : ℚ) := by
      have : k = (k - 1) + 1 := by omega
      conv_lhs => rw [this, Nat.factorial_succ]
      push_cast; rw [Nat.cast_sub (by omega)]; push_cast; ring
    have h4pow : (4 : ℚ) ^ (2 * k - 1) = (4 : ℚ) ^ (k - 1) * (4 : ℚ) ^ k := by
      rw [← pow_add, show k - 1 + k = 2 * k - 1 by omega]
    rw [show 2 * (k - 1) = 2 * k - 2 by omega] at hmul
    rw [show 2 * (2 * k - 1) = 4 * k - 2 by omega, h4pow, hpoch_split] at hmul2
    have hne : ((2 * k - 2).factorial : ℚ) * ((2 * k).factorial : ℚ) ≠ 0 :=
      mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
        (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
    apply mul_right_cancel₀ hne
    rw [mul_assoc (2 * (k.factorial : ℚ)), ← mul_assoc (Nat.choose (4 * k - 2) (2 * k - 2) : ℚ),
      hchoose, ← hmul2, ← hmul, h2k_fac, hk_fac]
    ring
  -- Now prove the exact ℕ divisibility: 3 * (k + 1) ∣ 4 * (2*k - 3) * (4*k - 1) * C(4k - 2, 2k - 2)^2!
  set B := Nat.choose (4 * k - 2) (2 * k - 2)
  have hdvd_k1 : (k + 1) ∣ 2 * (4 * k - 1) * B := by
    -- Identity: (k + 1) * (2*k + 1) * C(4k, 2k + 2) = k * (2 * (4k - 1) * B)
    have hid : (k + 1) * (2 * k + 1) * Nat.choose (4 * k) (2 * k + 2) = k * (2 * (4 * k - 1) * B) := by
      have h1 := Nat.choose_mul_factorial_mul_factorial (show 2 * k + 2 ≤ 4 * k by omega)
      have h2 := Nat.choose_mul_factorial_mul_factorial (show 2 * k - 2 ≤ 4 * k - 2 by omega)
      rw [show 4 * k - (2 * k + 2) = 2 * k - 2 by omega] at h1
      rw [show 4 * k - 2 - (2 * k - 2) = 2 * k by omega] at h2
      have h4k : (4 * k).factorial = (4 * k) * (4 * k - 1) * (4 * k - 2).factorial := by
        have ha : 4 * k = (4 * k - 1) + 1 := by omega
        have hb : 4 * k - 1 = (4 * k - 2) + 1 := by omega
        conv_lhs => rw [ha, Nat.factorial_succ, hb, Nat.factorial_succ]
        rw [← hb, ← ha]
        ring
      have h2k2 : (2 * k + 2).factorial = (2 * k + 2) * (2 * k + 1) * (2 * k).factorial := by
        rw [Nat.factorial_succ, Nat.factorial_succ]; ring
      have hne : (2 * k - 2).factorial * (2 * k).factorial ≠ 0 :=
        mul_ne_zero (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _)
      have hmul_eq : (k + 1) * (2 * k + 1) * Nat.choose (4 * k) (2 * k + 2) * ((2 * k - 2).factorial * (2 * k).factorial) =
          k * (2 * (4 * k - 1) * B) * ((2 * k - 2).factorial * (2 * k).factorial) := by
        have hl : 2 * ((k + 1) * (2 * k + 1) * Nat.choose (4 * k) (2 * k + 2) * ((2 * k - 2).factorial * (2 * k).factorial)) =
            Nat.choose (4 * k) (2 * k + 2) * (2 * k + 2).factorial * (2 * k - 2).factorial := by
          rw [h2k2]; ring
        have hr : 2 * (k * (2 * (4 * k - 1) * B) * ((2 * k - 2).factorial * (2 * k).factorial)) =
            (4 * k) * (4 * k - 1) * (B * (2 * k - 2).factorial * (2 * k).factorial) := by ring
        rw [h1, h4k] at hl
        rw [h2] at hr
        omega
      exact Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hne) hmul_eq
    have hcop : Nat.Coprime (k + 1) k := by
      simpa [Nat.coprime_self_add_left] using (Nat.coprime_one_left k)
    exact hcop.dvd_of_dvd_mul_left ⟨(2 * k + 1) * Nat.choose (4 * k) (2 * k + 2), by linarith⟩
  have hdvd_all : 3 * (k + 1) ∣ 4 * (2 * k - 3) * (4 * k - 1) * B ^ 2 := by
    have hmod : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
    rcases hmod with h0 | h1 | h2
    · set t := k / 3
      have hk3 : k = 3 * t := by omega
      have h3 : 3 ∣ 2 * (2 * k - 3) * B := by
        rw [hk3]
        refine ⟨2 * (2 * t - 1) * B, ?_⟩
        zify [show 3 ≤ 2 * (3 * t) by omega, show 1 ≤ 2 * t by omega]
        ring
      have hmul := mul_dvd_mul h3 hdvd_k1
      rwa [show 2 * (2 * k - 3) * B * (2 * (4 * k - 1) * B) =
        4 * (2 * k - 3) * (4 * k - 1) * B ^ 2 by ring] at hmul
    · set t := k / 3
      have hk3 : k = 3 * t + 1 := by omega
      have h3 : 3 ∣ 2 * (4 * k - 1) * B := by
        rw [hk3]
        refine ⟨2 * (4 * t + 1) * B, ?_⟩
        zify [show 1 ≤ 4 * (3 * t + 1) by omega]
        ring
      have hcop3 : Nat.Coprime 3 (k + 1) := by
        rw [Nat.Prime.coprime_iff_not_dvd (by norm_num)]
        omega
      have h3k1 : 3 * (k + 1) ∣ 2 * (4 * k - 1) * B := hcop3.mul_dvd_of_dvd_of_dvd h3 hdvd_k1
      exact dvd_mul_of_dvd_left h3k1 (2 * (2 * k - 3) * B) |> fun h => by
        rwa [show 2 * (4 * k - 1) * B * (2 * (2 * k - 3) * B) =
          4 * (2 * k - 3) * (4 * k - 1) * B ^ 2 by ring] at h
    · have h3B : 3 ∣ B := by
        -- (2k - 2) * C(4k - 2, 2k - 2) = (4k - 2) * C(4k - 3, 2k - 3)
        have hrec : (2 * k - 2) * B = (4 * k - 2) * Nat.choose (4 * k - 3) (2 * k - 3) := by
          have h := Nat.add_one_mul_choose_eq (4 * k - 3) (2 * k - 3)
          rw [show 4 * k - 3 + 1 = 4 * k - 2 by omega, show 2 * k - 3 + 1 = 2 * k - 2 by omega] at h
          linarith
        have h3dvd : 3 ∣ (2 * k - 2) * B := by
          rw [hrec]
          refine dvd_mul_of_dvd_left ⟨4 * (k / 3) + 2, by omega⟩ _
        have hcop : Nat.Coprime 3 (2 * k - 2) := by
          rw [Nat.Prime.coprime_iff_not_dvd (by norm_num)]
          omega
        exact hcop.dvd_of_dvd_mul_left h3dvd
      have h3 : 3 ∣ 2 * (2 * k - 3) * B := dvd_mul_of_dvd_right h3B _
      have hmul := mul_dvd_mul h3 hdvd_k1
      rwa [show 2 * (2 * k - 3) * B * (2 * (4 * k - 1) * B) =
        4 * (2 * k - 3) * (4 * k - 1) * B ^ 2 by ring] at hmul
  rcases hdvd_all with ⟨q, hq⟩
  refine ⟨(q : ℤ), ?_⟩
  rw [Lcoeff_diag_ge2 hk]
  have hpoch_k1 : poch ((k : ℚ) - 1 / 2) (k + 1) =
      poch ((k : ℚ) - 1 / 2) k * ((4 * (k : ℚ) - 1) / 2) := by
    rw [poch_succ]; ring
  have hq_rat : (4 * ((2 * k - 3 : ℕ) : ℚ) * ((4 * k - 1 : ℕ) : ℚ) * (B : ℚ) ^ 2) =
      3 * ((k + 1 : ℕ) : ℚ) * (q : ℚ) := by
    exact_mod_cast hq
  have hcast1 : ((2 * k - 3 : ℕ) : ℚ) = 2 * (k : ℚ) - 3 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have hcast2 : ((4 * k - 1 : ℕ) : ℚ) = 4 * (k : ℚ) - 1 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [hcast1, hcast2] at hq_rat
  have hfac_k1 : ((k + 1).factorial : ℚ) = ((k : ℚ) + 1) * (k.factorial : ℚ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hne1 : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hne2 : ((k : ℚ) + 1) ≠ 0 := by positivity
  have hne3 : (4 : ℚ) ^ k ≠ 0 := by positivity
  have hne4 : (k : ℚ) - 3 / 2 ≠ 0 := by
    have : (2 : ℚ) ≤ (k : ℚ) := by exact_mod_cast hk
    linarith
  have hne6 : (4 * (k : ℚ) - 1) / 2 ≠ 0 := by
    have : (2 : ℚ) ≤ (k : ℚ) := by exact_mod_cast hk
    linarith
  have hP_eq : poch ((k : ℚ) - 1 / 2) k = 2 * (k.factorial : ℚ) * (B : ℚ) / (4 : ℚ) ^ k := by
    rw [eq_div_iff hne3, mul_comm]; exact hpoch_binom
  have hB_ne : (B : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  rw [hpoch_k1, hfac_k1, hP_eq]
  field_simp [hne1, hne2, hne3, hne4, hne6, hB_ne]
  push_cast at hq_rat ⊢
  linear_combination hq_rat

/-! ### Main theorem -/

theorem main_proof :
    ∀ n : ℕ, 1 ≤ n →
      (catbertMatrix n).det ≠ 0 ∧ ∃ m : ℤ, ((catbertMatrix n)⁻¹).det = (m : ℚ) := by
  intro n _
  let L : Matrix (Fin n) (Fin n) ℚ := Matrix.of fun k j => Lcoeff k.1 j.1
  let U : Matrix (Fin n) (Fin n) ℚ := L * catbertMatrix n
  have hL_tri : L.BlockTriangular OrderDual.toDual := by
    intro k j hkj
    exact Lcoeff_eq_zero_of_gt hkj
  have hU_tri : U.BlockTriangular id := by
    intro k i hik
    dsimp only [U, L, catbertMatrix]
    rw [Matrix.mul_apply]
    have hsum : ∑ j : Fin n, Lcoeff k.1 j.1 * ((1 : ℚ) / (catalanNum (j.1 + i.1) : ℚ)) =
        ∑ j ∈ Finset.range (k.1 + 1), Lcoeff k.1 j * ((1 : ℚ) / (catalanNum (i.1 + j) : ℚ)) := by
      have hsub : Finset.range (k.1 + 1) ⊆ Finset.range n := Finset.range_mono k.2
      rw [Fin.sum_univ_eq_sum_range (fun j => Lcoeff k.1 j * ((1 : ℚ) / (catalanNum (j + i.1) : ℚ))) n]
      symm
      rw [Finset.sum_subset hsub]
      · apply Finset.sum_congr rfl; intro j _; rw [add_comm]
      · intro j _ hnot
        have hjgt : k.1 < j := by rw [Finset.mem_range] at hnot; omega
        rw [Lcoeff_eq_zero_of_gt hjgt, zero_mul]
    simp only [Matrix.of_apply]
    rw [hsum, U_below_diag (show i.1 < k.1 from hik)]
  have hL_det : L.det = ∏ k : Fin n, Lcoeff k.1 k.1 := by
    simpa [L] using Matrix.det_of_lowerTriangular L hL_tri
  have hU_det : U.det = ∏ k : Fin n, U k k := Matrix.det_of_upperTriangular hU_tri
  have hU_diag_eq : ∀ k : Fin n,
      U k k = ∑ j ∈ Finset.range (k.1 + 1), Lcoeff k.1 j * ((1 : ℚ) / (catalanNum (k.1 + j) : ℚ)) := by
    intro k
    dsimp only [U, L, catbertMatrix]
    rw [Matrix.mul_apply]
    simp only [Matrix.of_apply]
    rw [Fin.sum_univ_eq_sum_range (fun j => Lcoeff k.1 j * ((1 : ℚ) / (catalanNum (j + k.1) : ℚ))) n]
    have hsub : Finset.range (k.1 + 1) ⊆ Finset.range n := Finset.range_mono k.2
    symm
    rw [Finset.sum_subset hsub]
    · apply Finset.sum_congr rfl; intro j _; rw [add_comm]
    · intro j _ hnot
      have hjgt : k.1 < j := by rw [Finset.mem_range] at hnot; omega
      rw [Lcoeff_eq_zero_of_gt hjgt, zero_mul]
  -- Each diagonal entry is nonzero and L[k,k] / U[k,k] is an integer!
  have hfactor : ∀ k : Fin n, Lcoeff k.1 k.1 ≠ 0 ∧ U k k ≠ 0 ∧ ∃ z : ℤ, Lcoeff k.1 k.1 / U k k = (z : ℚ) := by
    intro k
    by_cases hk0 : k.1 = 0
    · have hL0 : Lcoeff k.1 k.1 = 1 := by simp [Lcoeff, hk0]
      have hU0 : U k k = 1 := by
        rw [hU_diag_eq k, hk0]
        simp [Lcoeff, catalanNum]
      exact ⟨by rw [hL0]; norm_num, by rw [hU0]; norm_num, ⟨1, by rw [hL0, hU0]; norm_num⟩⟩
    · by_cases hk1 : k.1 = 1
      · have hL1 : Lcoeff k.1 k.1 = 1 := by simp [Lcoeff, hk1]
        have hU1 : U k k = -1 / 2 := by
          rw [hU_diag_eq k, hk1]
          simp [Finset.sum_range_succ, Lcoeff, catalanNum]
          have hc42 : Nat.choose 4 2 = 6 := by decide
          rw [hc42]; norm_num
        exact ⟨by rw [hL1]; norm_num, by rw [hU1]; norm_num, ⟨-2, by rw [hL1, hU1]; norm_num⟩⟩
      · have hk2 : 2 ≤ k.1 := by omega
        have hk2q : (2 : ℚ) ≤ (k.1 : ℚ) := by exact_mod_cast hk2
        have hLne : Lcoeff k.1 k.1 ≠ 0 := by
          rw [Lcoeff_diag_ge2 hk2]
          apply div_ne_zero
          · exact mul_ne_zero (poch_ne_zero (by linarith) _) (by positivity)
          · exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have hUne : U k k ≠ 0 := by
          rw [hU_diag_eq k, U_diag_ge2 hk2]
          apply div_ne_zero
          · exact mul_ne_zero (by norm_num) (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
          · exact mul_ne_zero (mul_ne_zero (by positivity) (by linarith)) (poch_ne_zero (by linarith) _)
        refine ⟨hLne, hUne, ?_⟩
        rw [hU_diag_eq k, U_diag_ge2 hk2]
        exact pivot_inv_is_int_ge2 hk2
  have hL_ne : L.det ≠ 0 := by
    rw [hL_det]; exact Finset.prod_ne_zero_iff.mpr (fun k _ => (hfactor k).1)
  have hU_ne : U.det ≠ 0 := by
    rw [hU_det]; exact Finset.prod_ne_zero_iff.mpr (fun k _ => (hfactor k).2.1)
  have hdet_mul : L.det * (catbertMatrix n).det = U.det := by
    rw [← Matrix.det_mul]
  have hA_ne : (catbertMatrix n).det ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hdet_mul
    exact hU_ne hdet_mul.symm
  refine ⟨hA_ne, ?_⟩
  rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
  have hinv_eq : (catbertMatrix n).det⁻¹ = ∏ k : Fin n, (Lcoeff k.1 k.1 / U k k) := by
    rw [Finset.prod_div_distrib, ← hL_det, ← hU_det, eq_div_iff hU_ne, ← hdet_mul]
    field_simp [hA_ne]
  rw [hinv_eq]
  choose z hz using fun k : Fin n => (hfactor k).2.2
  refine ⟨∏ k : Fin n, z k, ?_⟩
  push_cast
  exact Finset.prod_congr rfl (fun k _ => hz k)

end OMA.A296056Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a296056.main :=
  OMA.A296056Proof.main_proof
