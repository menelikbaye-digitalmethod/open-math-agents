import OMAStatements.S_oeis_a006702

namespace OMA.P_oeis_a006702

open OMA.S_oeis_a006702

/-- If `n` is not a square, then `2 ≤ n`. -/
private lemma two_le_of_not_isSquare {n : ℕ} (hn : ¬ IsSquare n) : 2 ≤ n := by
  by_contra h
  push Not at h
  interval_cases n
  · exact hn ⟨0, rfl⟩
  · exact hn ⟨1, rfl⟩

/-- If `n` is not a square, then `1` and `√n` are `ℤ`-linearly independent in `ℝ`. -/
private lemma sqrt_lin_indep {n : ℕ} (hn : ¬ IsSquare n) (a b : ℤ)
    (h : (a : ℝ) + (b : ℝ) * Real.sqrt n = 0) : a = 0 ∧ b = 0 := by
  have hb : b = 0 := by
    by_contra hb0
    have h1 : (a : ℝ) = -((b : ℝ) * Real.sqrt n) := by linarith
    have hsq : ((a : ℝ) ^ 2) = ((b : ℝ) ^ 2) * (n : ℝ) := by
      rw [h1]
      have hnn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      calc (-((b : ℝ) * Real.sqrt n)) ^ 2 = (b : ℝ) ^ 2 * (Real.sqrt n) ^ 2 := by ring
        _ = (b : ℝ) ^ 2 * (n : ℝ) := by rw [Real.sq_sqrt hnn]
    have hsqZ : a ^ 2 = b ^ 2 * (n : ℤ) := by exact_mod_cast hsq
    have hsqN : a.natAbs ^ 2 = b.natAbs ^ 2 * n := by
      have h1' : ((a.natAbs ^ 2 : ℕ) : ℤ) = ((b.natAbs ^ 2 * n : ℕ) : ℤ) := by
        push_cast
        rw [sq_abs, sq_abs]
        exact hsqZ
      exact_mod_cast h1'
    have hbpos : 0 < b.natAbs := Int.natAbs_pos.mpr hb0
    set g := Nat.gcd a.natAbs b.natAbs
    have hgpos : 0 < g := Nat.gcd_pos_of_pos_right _ hbpos
    set a' := a.natAbs / g
    set b' := b.natAbs / g
    have ha_eq : a.natAbs = g * a' := (Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)).symm
    have hb_eq : b.natAbs = g * b' := (Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)).symm
    have hcop : Nat.Coprime a' b' := Nat.coprime_div_gcd_div_gcd hgpos
    have hsq' : a' ^ 2 = b' ^ 2 * n := by
      have hmul : g ^ 2 * a' ^ 2 = g ^ 2 * (b' ^ 2 * n) := by
        calc g ^ 2 * a' ^ 2 = (g * a') ^ 2 := by ring
          _ = a.natAbs ^ 2 := by rw [← ha_eq]
          _ = b.natAbs ^ 2 * n := hsqN
          _ = (g * b') ^ 2 * n := by rw [hb_eq]
          _ = g ^ 2 * (b' ^ 2 * n) := by ring
      exact Nat.eq_of_mul_eq_mul_left (by positivity) hmul
    have hdvd : b' ^ 2 ∣ a' ^ 2 := ⟨n, by linarith⟩
    have hcop2 : Nat.Coprime (b' ^ 2) (a' ^ 2) := (hcop.symm).pow 2 2
    have hb1 : b' ^ 2 = 1 := Nat.eq_one_of_dvd_one (hcop2.dvd_of_dvd_mul_right (by simpa using hdvd))
    rw [hb1, one_mul] at hsq'
    exact hn ⟨a', by linarith⟩
  subst hb
  simp only [Int.cast_zero, zero_mul, add_zero, Int.cast_eq_zero] at h
  exact ⟨h, rfl⟩

/-- `k`-th iterate of `cfStep`. -/
private noncomputable def cfRem (x : ℝ) (k : ℕ) : ℝ :=
  Nat.iterate cfStep k x

private lemma cfRem_zero (x : ℝ) : cfRem x 0 = x := rfl

private lemma cfRem_succ (x : ℝ) (k : ℕ) : cfRem x (k + 1) = cfStep (cfRem x k) :=
  Function.iterate_succ_apply' cfStep k x

private lemma cfRem_add (x : ℝ) (j k : ℕ) : cfRem (cfRem x j) k = cfRem x (j + k) := by
  unfold cfRem
  rw [← Function.iterate_add_apply, add_comm]

private lemma cfCoeff_cfRem (x : ℝ) (j k : ℕ) : cfCoeff (cfRem x j) k = cfCoeff x (j + k) := by
  unfold cfCoeff
  change ⌊cfRem (cfRem x j) k⌋ = ⌊cfRem x (j + k)⌋
  rw [cfRem_add]

/-- Quadratic surd parameters `(P_k, Q_k)` for the continued fraction of `√n`. -/
private noncomputable def PQ (n : ℕ) : ℕ → ℤ × ℤ
  | 0 => (0, 1)
  | k + 1 =>
    let (P, Q) := PQ n k
    let P' := cfCoeff (Real.sqrt n) k * Q - P
    (P', ((n : ℤ) - P' ^ 2) / Q)

private noncomputable def P (n k : ℕ) : ℤ := (PQ n k).1
private noncomputable def Q (n k : ℕ) : ℤ := (PQ n k).2

private lemma P_zero (n : ℕ) : P n 0 = 0 := rfl
private lemma Q_zero (n : ℕ) : Q n 0 = 1 := rfl

private lemma P_succ (n k : ℕ) :
    P n (k + 1) = cfCoeff (Real.sqrt n) k * Q n k - P n k := rfl

private lemma Q_succ (n k : ℕ) :
    Q n (k + 1) = ((n : ℤ) - (P n (k + 1)) ^ 2) / Q n k := rfl

private lemma sqrt_gt_one {n : ℕ} (hn : ¬ IsSquare n) : (1 : ℝ) < Real.sqrt n := by
  have h2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast two_le_of_not_isSquare hn
  have h1 : (1 : ℝ) < (n : ℝ) := by linarith
  calc (1 : ℝ) = Real.sqrt 1 := by simp
    _ < Real.sqrt n := Real.sqrt_lt_sqrt (by norm_num) h1

/-- Core invariant of the quadratic surd recursion for `√n`. -/
private lemma pq_invariant {n : ℕ} (hn : ¬ IsSquare n) :
    ∀ k : ℕ,
      0 < Q n k ∧
      Q n k ∣ (n : ℤ) - (P n k) ^ 2 ∧
      cfRem (Real.sqrt n) k = (Real.sqrt n + (P n k : ℝ)) / (Q n k : ℝ) ∧
      (1 ≤ k → 1 < cfRem (Real.sqrt n) k ∧
        -1 < (-Real.sqrt n + (P n k : ℝ)) / (Q n k : ℝ) ∧
        (-Real.sqrt n + (P n k : ℝ)) / (Q n k : ℝ) < 0) := by
  intro k
  induction k with
  | zero =>
    refine ⟨by simp [Q_zero], by simp [P_zero, Q_zero], ?_, by omega⟩
    simp [cfRem_zero, P_zero, Q_zero]
  | succ k ih =>
    rcases ih with ⟨hQpos, hQdvd, hrem, hred⟩
    set ak := cfCoeff (Real.sqrt n) k
    set Pk := P n k
    set Qk := Q n k
    set P' := P n (k + 1)
    set Q' := Q n (k + 1)
    have hP' : P' = ak * Qk - Pk := rfl
    have hQposR : (0 : ℝ) < (Qk : ℝ) := by exact_mod_cast hQpos
    have hne : cfRem (Real.sqrt n) k ≠ (ak : ℝ) := by
      intro heq
      have hlin : ((Pk - ak * Qk : ℤ) : ℝ) + ((1 : ℤ) : ℝ) * Real.sqrt n = 0 := by
        rw [hrem] at heq
        have hmul := congrArg (fun t => t * (Qk : ℝ)) heq
        field_simp [hQposR.ne'] at hmul
        push_cast
        linarith
      have h1 := (sqrt_lin_indep hn (Pk - ak * Qk) 1 hlin).2
      omega
    have hak_def : ak = ⌊cfRem (Real.sqrt n) k⌋ := rfl
    have hdiff_pos : 0 < cfRem (Real.sqrt n) k - (ak : ℝ) := by
      have hle : (ak : ℝ) ≤ cfRem (Real.sqrt n) k := Int.floor_le _
      exact lt_of_le_of_ne (sub_nonneg.mpr hle) (sub_ne_zero.mpr hne).symm
    have hdiff_lt : cfRem (Real.sqrt n) k - (ak : ℝ) < 1 := by
      have hlt : cfRem (Real.sqrt n) k < (ak : ℝ) + 1 := Int.lt_floor_add_one _
      linarith
    have hstep : cfRem (Real.sqrt n) (k + 1) = 1 / (cfRem (Real.sqrt n) k - (ak : ℝ)) := by
      have hne' : cfRem (Real.sqrt n) k ≠ (⌊cfRem (Real.sqrt n) k⌋ : ℝ) := hne
      rw [cfRem_succ, cfStep, if_neg hne']; rfl
    have hx_gt1 : 1 < cfRem (Real.sqrt n) (k + 1) := by
      rw [hstep, one_lt_div hdiff_pos]
      exact hdiff_lt
    have hdiff_eq : cfRem (Real.sqrt n) k - (ak : ℝ) = (Real.sqrt n - (P' : ℝ)) / (Qk : ℝ) := by
      rw [hrem, hP']
      field_simp [hQposR.ne']
      push_cast
      ring
    have hP'_lt_sqrt : (P' : ℝ) < Real.sqrt n := by
      rw [hdiff_eq, div_pos_iff_of_pos_right hQposR] at hdiff_pos
      linarith
    have hQdvd' : Qk ∣ (n : ℤ) - P' ^ 2 := by
      have hident : (n : ℤ) - P' ^ 2 = ((n : ℤ) - Pk ^ 2) + Qk * (2 * ak * Pk - ak ^ 2 * Qk) := by
        rw [hP']; ring
      rw [hident]
      exact dvd_add hQdvd (dvd_mul_right Qk _)
    have hQ'mul : Q' * Qk = (n : ℤ) - P' ^ 2 := Int.ediv_mul_cancel hQdvd'
    have hQ'mulR : (Q' : ℝ) * (Qk : ℝ) = (n : ℝ) - (P' : ℝ) ^ 2 := by exact_mod_cast hQ'mul
    have hconj_lt_neg1 : (-Real.sqrt n - (P' : ℝ)) / (Qk : ℝ) < -1 := by
      cases k with
      | zero =>
        have hP0 : Pk = 0 := rfl
        have hQ0 : Qk = 1 := rfl
        have h1 : (1 : ℝ) < Real.sqrt n := sqrt_gt_one hn
        have hak_ge1 : (1 : ℤ) ≤ ak := by
          rw [hak_def, cfRem_zero]
          exact Int.le_floor.mpr (by exact_mod_cast h1.le)
        have hP'_ge1 : (1 : ℝ) ≤ (P' : ℝ) := by
          have : (1 : ℤ) ≤ P' := by rw [hP', hP0, hQ0]; linarith
          exact_mod_cast this
        rw [hQ0]
        simp only [Int.cast_one, div_one]
        linarith
      | succ k' =>
        rcases hred (Nat.succ_pos k') with ⟨hxk_gt1, _, hconj_neg⟩
        have hak_ge1 : (1 : ℤ) ≤ ak := Int.le_floor.mpr (by exact_mod_cast hxk_gt1.le)
        have hakR : (1 : ℝ) ≤ (ak : ℝ) := by exact_mod_cast hak_ge1
        have heq : (-Real.sqrt n - (P' : ℝ)) / (Qk : ℝ) =
            (-Real.sqrt n + (Pk : ℝ)) / (Qk : ℝ) - (ak : ℝ) := by
          rw [hP']
          field_simp [hQposR.ne']
          push_cast
          ring
        linarith
    have hneg_sqrt_lt_P' : -Real.sqrt n < (P' : ℝ) := by
      have h1 : -Real.sqrt n - (P' : ℝ) < -(Qk : ℝ) := by
        have := (div_lt_iff₀ hQposR).mp hconj_lt_neg1
        linarith
      linarith
    have hdiff_sq_pos : (0 : ℝ) < (n : ℝ) - (P' : ℝ) ^ 2 := by
      have hnn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      have hfact : (n : ℝ) - (P' : ℝ) ^ 2 = (Real.sqrt n - (P' : ℝ)) * (Real.sqrt n + (P' : ℝ)) := by
        nlinarith [Real.sq_sqrt hnn]
      rw [hfact]
      exact mul_pos (by linarith) (by linarith)
    have hQ'posR : (0 : ℝ) < (Q' : ℝ) := by
      nlinarith [hQ'mulR, hQposR, hdiff_sq_pos]
    have hQ'pos : 0 < Q' := by exact_mod_cast hQ'posR
    have hQ'dvd : Q' ∣ (n : ℤ) - P' ^ 2 := ⟨Qk, by linarith⟩
    have hrem' : cfRem (Real.sqrt n) (k + 1) = (Real.sqrt n + (P' : ℝ)) / (Q' : ℝ) := by
      rw [hstep, hdiff_eq]
      have hden_ne : Real.sqrt n - (P' : ℝ) ≠ 0 := by linarith
      have hnn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      field_simp [hQposR.ne', hQ'posR.ne', hden_ne]
      nlinarith [Real.sq_sqrt hnn, hQ'mulR]
    have hconj_prod : ((-Real.sqrt n + (P' : ℝ)) / (Q' : ℝ)) * ((-Real.sqrt n - (P' : ℝ)) / (Qk : ℝ)) = 1 := by
      have hnn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      field_simp [hQposR.ne', hQ'posR.ne']
      nlinarith [Real.sq_sqrt hnn, hQ'mulR]
    have hconj_neg' : (-Real.sqrt n + (P' : ℝ)) / (Q' : ℝ) < 0 := by
      rw [div_lt_iff₀ hQ'posR, zero_mul]
      linarith
    have hconj_gt_neg1 : -1 < (-Real.sqrt n + (P' : ℝ)) / (Q' : ℝ) := by
      nlinarith [hconj_prod, hconj_lt_neg1, hconj_neg']
    exact ⟨hQ'pos, hQ'dvd, hrem', fun _ => ⟨hx_gt1, hconj_gt_neg1, hconj_neg'⟩⟩

private lemma PQ_eq_of_cfRem_eq {n : ℕ} (hn : ¬ IsSquare n) {j k : ℕ}
    (h : cfRem (Real.sqrt n) j = cfRem (Real.sqrt n) k) :
    P n j = P n k ∧ Q n j = Q n k := by
  have hj := pq_invariant hn j
  have hk := pq_invariant hn k
  rw [hj.2.2.1, hk.2.2.1] at h
  have hQj : (Q n j : ℝ) ≠ 0 := by exact_mod_cast hj.1.ne'
  have hQk : (Q n k : ℝ) ≠ 0 := by exact_mod_cast hk.1.ne'
  have hcross : (Real.sqrt n + (P n j : ℝ)) * (Q n k : ℝ) = (Real.sqrt n + (P n k : ℝ)) * (Q n j : ℝ) := by
    field_simp [hQj, hQk] at h
    linarith
  have hlin : ((P n j * Q n k - P n k * Q n j : ℤ) : ℝ) + ((Q n k - Q n j : ℤ) : ℝ) * Real.sqrt n = 0 := by
    push_cast
    linarith
  have h0 := sqrt_lin_indep hn _ _ hlin
  have hQeq : Q n j = Q n k := by omega
  have hPeq : P n j = P n k := by
    have h1 : P n j * Q n k = P n k * Q n j := by omega
    rw [hQeq] at h1
    exact mul_right_cancel₀ hk.1.ne' h1
  exact ⟨hPeq, hQeq⟩

/-- Backward injectivity of `cfRem` on reduced indices `k ≥ 1`. -/
private lemma cfRem_pred_eq {n : ℕ} (hn : ¬ IsSquare n) {j k : ℕ} (hj : 1 ≤ j) (hk : 1 ≤ k)
    (h : cfRem (Real.sqrt n) (j + 1) = cfRem (Real.sqrt n) (k + 1)) :
    cfRem (Real.sqrt n) j = cfRem (Real.sqrt n) k := by
  have hPQ := PQ_eq_of_cfRem_eq hn h
  have hinv_j := pq_invariant hn j
  have hinv_k := pq_invariant hn k
  have hinv_j1 := pq_invariant hn (j + 1)
  have hinv_k1 := pq_invariant hn (k + 1)
  have hconj_eq : (-Real.sqrt n + (P n (j + 1) : ℝ)) / (Q n (j + 1) : ℝ) =
      (-Real.sqrt n + (P n (k + 1) : ℝ)) / (Q n (k + 1) : ℝ) := by
    rw [hPQ.1, hPQ.2]
  -- For any r ≥ 1, (-1) / conj(r+1) = a_r - conj(r) ∈ (a_r, a_r + 1)
  have hfloor : ∀ r : ℕ, 1 ≤ r →
      cfCoeff (Real.sqrt n) r = ⌊-1 / ((-Real.sqrt n + (P n (r + 1) : ℝ)) / (Q n (r + 1) : ℝ))⌋ := by
    intro r hr
    have hr0 := pq_invariant hn r
    have hr1 := pq_invariant hn (r + 1)
    rcases hr0.2.2.2 hr with ⟨_, hcg, hcl⟩
    have hQrR : (0 : ℝ) < (Q n r : ℝ) := by exact_mod_cast hr0.1
    have hQr1R : (0 : ℝ) < (Q n (r + 1) : ℝ) := by exact_mod_cast hr1.1
    have hQmul : Q n (r + 1) * Q n r = (n : ℤ) - (P n (r + 1)) ^ 2 := by
      have hdvd : Q n r ∣ (n : ℤ) - (P n (r + 1)) ^ 2 := by
        have hident : (n : ℤ) - (P n (r + 1)) ^ 2 =
            ((n : ℤ) - (P n r) ^ 2) + Q n r * (2 * cfCoeff (Real.sqrt n) r * P n r -
              (cfCoeff (Real.sqrt n) r) ^ 2 * Q n r) := by
          rw [P_succ]; ring
        rw [hident]
        exact dvd_add hr0.2.1 (dvd_mul_right _ _)
      exact Int.ediv_mul_cancel hdvd
    have hQmulR : (Q n (r + 1) : ℝ) * (Q n r : ℝ) = (n : ℝ) - (P n (r + 1) : ℝ) ^ 2 := by
      exact_mod_cast hQmul
    have hconj_ne : (-Real.sqrt n + (P n (r + 1) : ℝ)) / (Q n (r + 1) : ℝ) ≠ 0 :=
      (hr1.2.2.2 (Nat.succ_pos r)).2.2.ne
    have hrec : -1 / ((-Real.sqrt n + (P n (r + 1) : ℝ)) / (Q n (r + 1) : ℝ)) =
        (cfCoeff (Real.sqrt n) r : ℝ) - (-Real.sqrt n + (P n r : ℝ)) / (Q n r : ℝ) := by
      have hnn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      have hP' : (P n (r + 1) : ℝ) = (cfCoeff (Real.sqrt n) r : ℝ) * (Q n r : ℝ) - (P n r : ℝ) := by
        exact_mod_cast P_succ n r
      have hnum_ne : -Real.sqrt n + (P n (r + 1) : ℝ) ≠ 0 := by
        intro hz
        apply hconj_ne
        rw [hz, zero_div]
      field_simp [hQrR.ne', hQr1R.ne', hnum_ne]
      have hsub : (cfCoeff (Real.sqrt n) r : ℝ) * (Q n r : ℝ) - (-Real.sqrt n + (P n r : ℝ)) =
          (P n (r + 1) : ℝ) + Real.sqrt n := by linarith
      rw [hsub]
      nlinarith [Real.sq_sqrt hnn, hQmulR]
    rw [hrec]
    symm
    exact Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩
  have ha_eq : cfCoeff (Real.sqrt n) j = cfCoeff (Real.sqrt n) k := by
    rw [hfloor j hj, hfloor k hk, hconj_eq]
  have hstep_of : ∀ r : ℕ, 1 ≤ r →
      cfRem (Real.sqrt n) r = (cfCoeff (Real.sqrt n) r : ℝ) + 1 / cfRem (Real.sqrt n) (r + 1) := by
    intro r hr
    have hr0 := pq_invariant hn r
    have hne : cfRem (Real.sqrt n) r ≠ (cfCoeff (Real.sqrt n) r : ℝ) := by
      intro heq
      have hQposR : (0 : ℝ) < (Q n r : ℝ) := by exact_mod_cast hr0.1
      rw [hr0.2.2.1] at heq
      have hmul := congrArg (fun t => t * (Q n r : ℝ)) heq
      field_simp [hQposR.ne'] at hmul
      have hlin : ((P n r - cfCoeff (Real.sqrt n) r * Q n r : ℤ) : ℝ) +
          ((1 : ℤ) : ℝ) * Real.sqrt n = 0 := by push_cast; linarith
      exact absurd (sqrt_lin_indep hn _ 1 hlin).2 (by omega)
    have hst : cfRem (Real.sqrt n) (r + 1) = 1 / (cfRem (Real.sqrt n) r - (cfCoeff (Real.sqrt n) r : ℝ)) := by
      have hne' : cfRem (Real.sqrt n) r ≠ (⌊cfRem (Real.sqrt n) r⌋ : ℝ) := hne
      rw [cfRem_succ, cfStep, if_neg hne']; rfl
    have hsub : cfRem (Real.sqrt n) r - (cfCoeff (Real.sqrt n) r : ℝ) ≠ 0 := sub_ne_zero.mpr hne
    rw [hst]
    field_simp [hsub]
    ring
  rw [hstep_of j hj, hstep_of k hk, ha_eq, h]

/-- Existence of a positive period of the continued fraction of `√n`. -/
private lemma exists_period {n : ℕ} (hn : ¬ IsSquare n) :
    ∃ m : ℕ, 0 < m ∧ ∀ k : ℕ, 1 ≤ k →
      cfCoeff (Real.sqrt n) (k + m) = cfCoeff (Real.sqrt n) k := by
  have hbound : ∀ k : ℕ, 0 ≤ P n (k + 1) ∧ P n (k + 1) < n + 1 ∧
      0 ≤ Q n (k + 1) ∧ Q n (k + 1) < 2 * n + 2 := by
    intro k
    have hinv := pq_invariant hn (k + 1)
    rcases hinv.2.2.2 (Nat.succ_pos k) with ⟨hgt1, hcg, hcl⟩
    have hQposR : (0 : ℝ) < (Q n (k + 1) : ℝ) := by exact_mod_cast hinv.1
    rw [hinv.2.2.1] at hgt1
    have h1 : (Q n (k + 1) : ℝ) < Real.sqrt n + (P n (k + 1) : ℝ) := (one_lt_div hQposR).mp hgt1
    have h2 : -(Q n (k + 1) : ℝ) < -Real.sqrt n + (P n (k + 1) : ℝ) := by
      have := (lt_div_iff₀ hQposR).mp hcg; linarith
    have h3 : -Real.sqrt n + (P n (k + 1) : ℝ) < 0 := (div_lt_iff₀ hQposR).mp hcl |>.trans_eq (zero_mul _)
    have hsqrt_le : Real.sqrt n ≤ (n : ℝ) := by
      have hnn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_trans (by norm_num) (two_le_of_not_isSquare hn)
      rw [Real.sqrt_le_iff]
      exact ⟨hnn, by nlinarith⟩
    have hPpos : (0 : ℝ) < (P n (k + 1) : ℝ) := by linarith
    have hPlt : (P n (k + 1) : ℝ) < (n : ℝ) + 1 := by linarith
    have hQlt : (Q n (k + 1) : ℝ) < 2 * (n : ℝ) + 2 := by linarith
    refine ⟨?_, ?_, le_of_lt hinv.1, ?_⟩
    · exact_mod_cast hPpos.le
    · exact_mod_cast hPlt
    · exact_mod_cast hQlt
  let f : ℕ → Fin (n + 1) × Fin (2 * n + 2) := fun k =>
    (⟨(P n (k + 1)).toNat, by have := hbound k; omega⟩,
     ⟨(Q n (k + 1)).toNat, by have := hbound k; omega⟩)
  obtain ⟨i, j, hij, hfeq⟩ := Finite.exists_ne_map_eq_of_infinite f
  wlog hlt : i < j generalizing i j
  · exact this j i hij.symm hfeq.symm (by omega)
  have hPeq : P n (i + 1) = P n (j + 1) := by
    have h1 : (f i).1.val = (f j).1.val := congrArg (fun p => p.1.val) hfeq
    have hi := (hbound i).1; have hj := (hbound j).1
    dsimp [f] at h1
    omega
  have hQeq : Q n (i + 1) = Q n (j + 1) := by
    have h1 : (f i).2.val = (f j).2.val := congrArg (fun p => p.2.val) hfeq
    have hi := (hbound i).2.2.1; have hj := (hbound j).2.2.1
    dsimp [f] at h1
    omega
  have hrem_eq : cfRem (Real.sqrt n) (i + 1) = cfRem (Real.sqrt n) (j + 1) := by
    rw [(pq_invariant hn (i + 1)).2.2.1, (pq_invariant hn (j + 1)).2.2.1, hPeq, hQeq]
  set m := j - i
  have hm_pos : 0 < m := by omega
  have hrem_shift : ∀ t : ℕ, t ≤ i →
      cfRem (Real.sqrt n) (i - t + 1) = cfRem (Real.sqrt n) (i - t + 1 + m) := by
    intro t ht
    induction t with
    | zero =>
      simp only [Nat.sub_zero]
      have : i + 1 + m = j + 1 := by omega
      rw [this]
      exact hrem_eq
    | succ t ih =>
      have hih := ih (by omega)
      have h1 : i - t + 1 = (i - (t + 1) + 1) + 1 := by omega
      have h2 : i - t + 1 + m = (i - (t + 1) + 1 + m) + 1 := by omega
      rw [h2, h1] at hih
      exact cfRem_pred_eq hn (by omega) (by omega) hih
  have hrem1 : cfRem (Real.sqrt n) 1 = cfRem (Real.sqrt n) (1 + m) := by
    have := hrem_shift i (le_refl i)
    simpa using this
  refine ⟨m, hm_pos, ?_⟩
  intro k hk
  have hremk : cfRem (Real.sqrt n) (k + m) = cfRem (Real.sqrt n) k := by
    have h1 : k + m = (1 + m) + (k - 1) := by omega
    have h2 : k = 1 + (k - 1) := by omega
    rw [h1, ← cfRem_add, ← hrem1, cfRem_add, ← h2]
  unfold cfCoeff
  change ⌊cfRem (Real.sqrt n) (k + m)⌋ = ⌊cfRem (Real.sqrt n) k⌋
  rw [hremk]

/-- Step matrix `E(c) = !![c, 1; 1, 0]`. -/
private def stepMat (c : ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
  !![c, 1; 1, 0]

private lemma det_stepMat (c : ℤ) : (stepMat c).det = -1 := by
  simp [stepMat, Matrix.det_fin_two]

/-- Convergent matrix `M x k = E(a_0) * ... * E(a_k)`. -/
private noncomputable def convMat (x : ℝ) : ℕ → Matrix (Fin 2) (Fin 2) ℤ
  | 0 => stepMat (cfCoeff x 0)
  | k + 1 => convMat x k * stepMat (cfCoeff x (k + 1))

private lemma det_convMat (x : ℝ) (k : ℕ) : (convMat x k).det = (-1) ^ (k + 1) := by
  induction k with
  | zero => simp [convMat, det_stepMat]
  | succ k ih =>
    rw [convMat, Matrix.det_mul, ih, det_stepMat]
    ring

private lemma convMat_entries (x : ℝ) :
    ∀ k : ℕ,
      (convMat x k 0 0 = convNum x k ∧ convMat x k 1 0 = convDen x k) ∧
      (∀ j : ℕ, k = j + 1 → convMat x k 0 1 = convNum x j ∧ convMat x k 1 1 = convDen x j) := by
  intro k
  induction k with
  | zero =>
    refine ⟨⟨?_, ?_⟩, fun j hj => by omega⟩ <;> simp [convMat, stepMat, convNum, convDen]
  | succ k ih =>
    rcases ih with ⟨⟨h00, h10⟩, hprev⟩
    have hmul : ∀ i : Fin 2,
        convMat x (k + 1) i 0 = cfCoeff x (k + 1) * convMat x k i 0 + convMat x k i 1 ∧
        convMat x (k + 1) i 1 = convMat x k i 0 := by
      intro i
      simp only [convMat, Matrix.mul_apply, Fin.sum_univ_two, stepMat, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      constructor <;> ring
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [(hmul 0).1, h00]
      cases k with
      | zero =>
        simp [convMat, stepMat, convNum]
      | succ j =>
        rw [(hprev j rfl).1]
        rfl
    · rw [(hmul 1).1, h10]
      cases k with
      | zero =>
        simp [convMat, stepMat, convDen]
      | succ j =>
        rw [(hprev j rfl).2]
        rfl
    · intro j hj
      have hkj : k = j := by omega
      subst hkj
      rw [(hmul 0).2, (hmul 1).2]
      exact ⟨h00, h10⟩

private lemma convMat_00 (x : ℝ) (k : ℕ) : convMat x k 0 0 = convNum x k :=
  (convMat_entries x k).1.1

private lemma convMat_10 (x : ℝ) (k : ℕ) : convMat x k 1 0 = convDen x k :=
  (convMat_entries x k).1.2

private lemma convMat_01_succ (x : ℝ) (k : ℕ) : convMat x (k + 1) 0 1 = convNum x k :=
  (convMat_entries x (k + 1)).2 k rfl |>.1

private lemma convMat_11_succ (x : ℝ) (k : ℕ) : convMat x (k + 1) 1 1 = convDen x k :=
  (convMat_entries x (k + 1)).2 k rfl |>.2

/-- Fundamental identity `x * (x_{k+1} * v_k + v'_k) = x_{k+1} * u_k + u'_k` for any irrational-like `x`. -/
private lemma cfRem_convMat_eq (x : ℝ) (hne : ∀ k : ℕ, cfRem x k ≠ (cfCoeff x k : ℝ)) :
    ∀ k : ℕ,
      x * (cfRem x (k + 1) * (convMat x k 1 0 : ℝ) + (convMat x k 1 1 : ℝ)) =
        cfRem x (k + 1) * (convMat x k 0 0 : ℝ) + (convMat x k 0 1 : ℝ) := by
  intro k
  induction k with
  | zero =>
    have hst : cfRem x 1 = 1 / (x - (cfCoeff x 0 : ℝ)) := by
      have hne0 : x ≠ (⌊x⌋ : ℝ) := hne 0
      rw [cfRem_succ, cfRem_zero, cfStep, if_neg hne0]; rfl
    have hsub : x - (cfCoeff x 0 : ℝ) ≠ 0 := sub_ne_zero.mpr (hne 0)
    simp only [convMat, stepMat, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Int.cast_one, Int.cast_zero, mul_one, add_zero]
    rw [hst]
    field_simp [hsub]
    ring
  | succ k ih =>
    have hst : cfRem x (k + 2) = 1 / (cfRem x (k + 1) - (cfCoeff x (k + 1) : ℝ)) := by
      have hne1 : cfRem x (k + 1) ≠ (⌊cfRem x (k + 1)⌋ : ℝ) := hne (k + 1)
      rw [cfRem_succ, cfStep, if_neg hne1]; rfl
    have hsub : cfRem x (k + 1) - (cfCoeff x (k + 1) : ℝ) ≠ 0 := sub_ne_zero.mpr (hne (k + 1))
    have hrem_eq : cfRem x (k + 1) * cfRem x (k + 2) =
        (cfCoeff x (k + 1) : ℝ) * cfRem x (k + 2) + 1 := by
      rw [hst]
      field_simp [hsub]
      ring
    have hmul : ∀ i : Fin 2,
        (convMat x (k + 1) i 0 : ℝ) =
          (cfCoeff x (k + 1) : ℝ) * (convMat x k i 0 : ℝ) + (convMat x k i 1 : ℝ) ∧
        (convMat x (k + 1) i 1 : ℝ) = (convMat x k i 0 : ℝ) := by
      intro i
      have h1 : convMat x (k + 1) i 0 =
          cfCoeff x (k + 1) * convMat x k i 0 + convMat x k i 1 := by
        simp only [convMat, Matrix.mul_apply, Fin.sum_univ_two, stepMat, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one]; ring
      have h2 : convMat x (k + 1) i 1 = convMat x k i 0 := by
        simp only [convMat, Matrix.mul_apply, Fin.sum_univ_two, stepMat, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one]; ring
      exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
    rw [(hmul 1).1, (hmul 1).2, (hmul 0).1, (hmul 0).2]
    have hih2 := congrArg (fun t => t * cfRem x (k + 2)) ih
    linear_combination hih2 -
      (x * (convMat x k 1 0 : ℝ) - (convMat x k 0 0 : ℝ)) * hrem_eq

/-- Exact error identity: `(p_k - q_k * x) * (x_{k+1} * q_k + q_{k-1}) = (-1)^(k+1)`. -/
private lemma conv_error_eq (x : ℝ) (hne : ∀ k : ℕ, cfRem x k ≠ (cfCoeff x k : ℝ)) (k : ℕ) :
    ((convMat x k 0 0 : ℝ) - (convMat x k 1 0 : ℝ) * x) *
      (cfRem x (k + 1) * (convMat x k 1 0 : ℝ) + (convMat x k 1 1 : ℝ)) = (-1) ^ (k + 1) := by
  have heq := cfRem_convMat_eq x hne k
  have hdet : (convMat x k 0 0 : ℝ) * (convMat x k 1 1 : ℝ) -
      (convMat x k 0 1 : ℝ) * (convMat x k 1 0 : ℝ) = (-1) ^ (k + 1) := by
    have hd := det_convMat x k
    rw [Matrix.det_fin_two] at hd
    exact_mod_cast hd
  linear_combination -(convMat x k 1 0 : ℝ) * heq + hdet

/-- Non-integrality of all iterates `cfRem (√n) k`. -/
private lemma cfRem_sqrt_ne_floor {n : ℕ} (hn : ¬ IsSquare n) (k : ℕ) :
    cfRem (Real.sqrt n) k ≠ (cfCoeff (Real.sqrt n) k : ℝ) := by
  intro heq
  have hinv := pq_invariant hn k
  have hQposR : (0 : ℝ) < (Q n k : ℝ) := by exact_mod_cast hinv.1
  rw [hinv.2.2.1] at heq
  have hmul := congrArg (fun t => t * (Q n k : ℝ)) heq
  field_simp [hQposR.ne'] at hmul
  have hlin : ((P n k - cfCoeff (Real.sqrt n) k * Q n k : ℤ) : ℝ) +
      ((1 : ℤ) : ℝ) * Real.sqrt n = 0 := by push_cast; linarith
  exact absurd (sqrt_lin_indep hn _ 1 hlin).2 (by omega)

/-- Positivity and growth of convergent denominators when `cfCoeff x k ≥ 1` for `k ≥ 1`. -/
private lemma convDen_growth (x : ℝ) (ha : ∀ k : ℕ, 1 ≤ k → 1 ≤ cfCoeff x k) :
    ∀ k : ℕ, (k : ℤ) ≤ convDen x k ∧ 1 ≤ convDen x k ∧
      (0 ≤ convMat x k 1 1) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    match k with
    | 0 =>
      simp [convDen, convMat, stepMat]
    | 1 =>
      have h1 := ha 1 (le_refl 1)
      simp only [convDen, convMat_11_succ, Nat.cast_one]
      exact ⟨h1, h1, by simp [convDen]⟩
    | j + 2 =>
      have ih1 := ih (j + 1) (by omega)
      have ih0 := ih j (by omega)
      have ha2 := ha (j + 2) (by omega)
      have hden : convDen x (j + 2) = cfCoeff x (j + 2) * convDen x (j + 1) + convDen x j := rfl
      rw [convMat_11_succ]
      push_cast at ih1 ih0 ⊢
      refine ⟨?_, ?_, by omega⟩
      · nlinarith
      · nlinarith

/-- Two numbers with the same partial quotients (and `cfRem > 1` for `k ≥ 1`) are equal. -/
private lemma eq_of_cfCoeff_eq {x y : ℝ}
    (hx : ∀ k : ℕ, cfRem x k ≠ (cfCoeff x k : ℝ))
    (hy : ∀ k : ℕ, cfRem y k ≠ (cfCoeff y k : ℝ))
    (hx1 : ∀ k : ℕ, 1 ≤ k → 1 < cfRem x k)
    (hy1 : ∀ k : ℕ, 1 ≤ k → 1 < cfRem y k)
    (hcoeff : ∀ k : ℕ, cfCoeff x k = cfCoeff y k) : x = y := by
  have hM : ∀ k : ℕ, convMat x k = convMat y k := by
    intro k
    induction k with
    | zero => simp [convMat, hcoeff 0]
    | succ k ih => simp [convMat, ih, hcoeff (k + 1)]
  have hax : ∀ k : ℕ, 1 ≤ k → 1 ≤ cfCoeff x k := fun k hk =>
    Int.le_floor.mpr (by exact_mod_cast (hx1 k hk).le)
  have hden := convDen_growth x hax
  by_contra hxy
  have hpos : 0 < |x - y| := abs_pos.mpr (sub_ne_zero.mpr hxy)
  obtain ⟨k, hk⟩ := exists_nat_gt (2 / |x - y|)
  have hk1 : 1 ≤ k + 1 := by omega
  set m := k + 1
  have hq_ge : (m : ℝ) ≤ (convDen x m : ℝ) := by exact_mod_cast (hden m).1
  have hq_pos : (0 : ℝ) < (convDen x m : ℝ) := by
    have : (1 : ℝ) ≤ (convDen x m : ℝ) := by exact_mod_cast (hden m).2.1
    linarith
  have hq'_nn : (0 : ℝ) ≤ (convMat x m 1 1 : ℝ) := by exact_mod_cast (hden m).2.2
  have hbound : ∀ z : ℝ, (∀ j, cfRem z j ≠ (cfCoeff z j : ℝ)) →
      (∀ j, 1 ≤ j → 1 < cfRem z j) → convMat z m = convMat x m →
      |z - (convNum x m : ℝ) / (convDen x m : ℝ)| ≤ 1 / (convDen x m : ℝ) := by
    intro z hz hz1 hMz
    have herr := conv_error_eq z hz m
    rw [hMz, convMat_00, convMat_10] at herr
    have hD_ge : (convDen x m : ℝ) ≤ cfRem z (m + 1) * (convDen x m : ℝ) + (convMat x m 1 1 : ℝ) := by
      have h1 := hz1 (m + 1) (Nat.succ_pos m)
      nlinarith
    have hD_pos : (0 : ℝ) < cfRem z (m + 1) * (convDen x m : ℝ) + (convMat x m 1 1 : ℝ) := by linarith
    have habs : |(convNum x m : ℝ) - (convDen x m : ℝ) * z| *
        (cfRem z (m + 1) * (convDen x m : ℝ) + (convMat x m 1 1 : ℝ)) = 1 := by
      have := congrArg abs herr
      rw [abs_mul, abs_of_pos hD_pos, abs_pow, abs_neg, abs_one, one_pow] at this
      exact this
    have h1 : |(convNum x m : ℝ) - (convDen x m : ℝ) * z| ≤ 1 / (convDen x m : ℝ) := by
      rw [le_div_iff₀ hq_pos]
      nlinarith [abs_nonneg ((convNum x m : ℝ) - (convDen x m : ℝ) * z)]
    have h2 : |z - (convNum x m : ℝ) / (convDen x m : ℝ)| =
        |(convNum x m : ℝ) - (convDen x m : ℝ) * z| / (convDen x m : ℝ) := by
      rw [abs_sub_comm]
      have heq : (convNum x m : ℝ) / (convDen x m : ℝ) - z =
          ((convNum x m : ℝ) - (convDen x m : ℝ) * z) / (convDen x m : ℝ) := by
        field_simp [hq_pos.ne']
      rw [heq, abs_div, abs_of_pos hq_pos]
    rw [h2, div_le_iff₀ hq_pos]
    have hq_ge1 : (1 : ℝ) ≤ (convDen x m : ℝ) := by exact_mod_cast (hden m).2.1
    calc |(convNum x m : ℝ) - (convDen x m : ℝ) * z|
        ≤ 1 / (convDen x m : ℝ) := h1
      _ ≤ 1 := div_le_one_of_le₀ hq_ge1 hq_pos.le
      _ = (1 / (convDen x m : ℝ)) * (convDen x m : ℝ) := by field_simp [hq_pos.ne']
  have hbx := hbound x hx hx1 rfl
  have hby := hbound y hy hy1 (hM m).symm
  have htri : |x - y| ≤ 2 / (convDen x m : ℝ) := by
    have h1 := abs_sub_le x ((convNum x m : ℝ) / (convDen x m : ℝ)) y
    rw [abs_sub_comm ((convNum x m : ℝ) / (convDen x m : ℝ)) y] at h1
    have hadd : 1 / (convDen x m : ℝ) + 1 / (convDen x m : ℝ) = 2 / (convDen x m : ℝ) := by ring
    linarith
  have hm_gt : 2 / |x - y| < (m : ℝ) := by
    have : (k : ℝ) < (m : ℝ) := by exact_mod_cast Nat.lt_succ_self k
    linarith
  have h2lt : 2 < |x - y| * (convDen x m : ℝ) := by
    have h1 : 2 < |x - y| * (m : ℝ) := by rwa [div_lt_iff₀ hpos, mul_comm] at hm_gt
    nlinarith
  have hle2 : |x - y| * (convDen x m : ℝ) ≤ 2 := (le_div_iff₀ hq_pos).mp htri
  linarith

/-- Exact Pell identity: `p_k^2 - n * q_k^2 = (-1)^(k+1) * Q_{k+1}`. -/
private lemma pell_conv_eq {n : ℕ} (hn : ¬ IsSquare n) (k : ℕ) :
    (convNum (Real.sqrt n) k) ^ 2 - (n : ℤ) * (convDen (Real.sqrt n) k) ^ 2 =
      (-1) ^ (k + 1) * Q n (k + 1) ∧
    P n (k + 1) * convDen (Real.sqrt n) k + Q n (k + 1) * convMat (Real.sqrt n) k 1 1 =
      convNum (Real.sqrt n) k := by
  have heq := cfRem_convMat_eq (Real.sqrt n) (cfRem_sqrt_ne_floor hn) k
  have hinv := pq_invariant hn (k + 1)
  have hQposR : (0 : ℝ) < (Q n (k + 1) : ℝ) := by exact_mod_cast hinv.1
  rw [hinv.2.2.1] at heq
  have hmul := congrArg (fun t => t * (Q n (k + 1) : ℝ)) heq
  field_simp [hQposR.ne'] at hmul
  have hnn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hsq : Real.sqrt n * Real.sqrt n = (n : ℝ) := Real.mul_self_sqrt hnn
  set u := convMat (Real.sqrt n) k 0 0
  set u' := convMat (Real.sqrt n) k 0 1
  set v := convMat (Real.sqrt n) k 1 0
  set v' := convMat (Real.sqrt n) k 1 1
  have hlin : (((n : ℤ) * v - P n (k + 1) * u - Q n (k + 1) * u' : ℤ) : ℝ) +
      ((P n (k + 1) * v + Q n (k + 1) * v' - u : ℤ) : ℝ) * Real.sqrt n = 0 := by
    push_cast
    linear_combination hmul - (v : ℝ) * hsq
  rcases sqrt_lin_indep hn _ _ hlin with ⟨hA, hB⟩
  have h1 : P n (k + 1) * v + Q n (k + 1) * v' = u := by omega
  have h2 : (n : ℤ) * v = P n (k + 1) * u + Q n (k + 1) * u' := by omega
  have hdet : u * v' - u' * v = (-1) ^ (k + 1) := by
    have hd := det_convMat (Real.sqrt n) k
    rwa [Matrix.det_fin_two] at hd
  have hu : u = convNum (Real.sqrt n) k := convMat_00 _ k
  have hv : v = convDen (Real.sqrt n) k := convMat_10 _ k
  refine ⟨?_, ?_⟩
  · rw [← hu, ← hv]
    linear_combination u * h1.symm - v * h2 + Q n (k + 1) * hdet
  · rw [← hu, ← hv]
    exact h1

/-- Characterization of `Q n k = 1` for `k ≥ 1`: equivalent to `cfRem (√n) (k + 1) = cfRem (√n) 1`. -/
private lemma Q_eq_one_iff {n : ℕ} (hn : ¬ IsSquare n) {k : ℕ} (hk : 1 ≤ k) :
    Q n k = 1 ↔ cfRem (Real.sqrt n) (k + 1) = cfRem (Real.sqrt n) 1 := by
  constructor
  · intro hQ1
    have hinv := pq_invariant hn k
    rcases hinv.2.2.2 hk with ⟨_, hcg, hcl⟩
    rw [hQ1] at hcg hcl
    simp only [Int.cast_one, div_one] at hcg hcl
    have hPk : P n k = cfCoeff (Real.sqrt n) 0 := by
      unfold cfCoeff
      change P n k = ⌊Real.sqrt n⌋
      symm
      exact Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩
    have hxk : cfRem (Real.sqrt n) k = Real.sqrt n + (cfCoeff (Real.sqrt n) 0 : ℝ) := by
      rw [hinv.2.2.1, hQ1, hPk]
      simp
    have hak : cfCoeff (Real.sqrt n) k = 2 * cfCoeff (Real.sqrt n) 0 := by
      unfold cfCoeff
      change ⌊cfRem (Real.sqrt n) k⌋ = 2 * ⌊Real.sqrt n⌋
      rw [hxk, Int.floor_add_intCast]
      change ⌊Real.sqrt n⌋ + ⌊Real.sqrt n⌋ = 2 * ⌊Real.sqrt n⌋
      ring
    have hne_k : cfRem (Real.sqrt n) k ≠ (⌊cfRem (Real.sqrt n) k⌋ : ℝ) := cfRem_sqrt_ne_floor hn k
    have hne_0 : Real.sqrt n ≠ (⌊Real.sqrt n⌋ : ℝ) := cfRem_sqrt_ne_floor hn 0
    rw [cfRem_succ, cfStep, if_neg hne_k, cfRem_succ, cfRem_zero, cfStep, if_neg hne_0]
    have hfl_k : (⌊cfRem (Real.sqrt n) k⌋ : ℤ) = cfCoeff (Real.sqrt n) k := rfl
    have hfl_0 : (⌊Real.sqrt n⌋ : ℤ) = cfCoeff (Real.sqrt n) 0 := rfl
    rw [hfl_k, hfl_0, hxk, hak]
    congr 1
    push_cast
    ring
  · intro hrem_eq
    have hst : ∀ r : ℕ, cfRem (Real.sqrt n) (r + 1) =
        1 / (cfRem (Real.sqrt n) r - (cfCoeff (Real.sqrt n) r : ℝ)) := fun r => by
      have hne_r : cfRem (Real.sqrt n) r ≠ (⌊cfRem (Real.sqrt n) r⌋ : ℝ) := cfRem_sqrt_ne_floor hn r
      rw [cfRem_succ, cfStep, if_neg hne_r]
      rfl
    rw [hst k, hst 0, cfRem_zero] at hrem_eq
    have hsubk : cfRem (Real.sqrt n) k - (cfCoeff (Real.sqrt n) k : ℝ) ≠ 0 :=
      sub_ne_zero.mpr (cfRem_sqrt_ne_floor hn k)
    have hsub0 : Real.sqrt n - (cfCoeff (Real.sqrt n) 0 : ℝ) ≠ 0 :=
      sub_ne_zero.mpr (cfRem_sqrt_ne_floor hn 0)
    have hdiff : cfRem (Real.sqrt n) k - (cfCoeff (Real.sqrt n) k : ℝ) =
        Real.sqrt n - (cfCoeff (Real.sqrt n) 0 : ℝ) := by
      field_simp [hsubk, hsub0] at hrem_eq
      linarith
    have hinv := pq_invariant hn k
    have hQposR : (0 : ℝ) < (Q n k : ℝ) := by exact_mod_cast hinv.1
    rw [hinv.2.2.1] at hdiff
    have hmul := congrArg (fun t => t * (Q n k : ℝ)) hdiff
    field_simp [hQposR.ne'] at hmul
    have hlin : ((P n k - cfCoeff (Real.sqrt n) k * Q n k + cfCoeff (Real.sqrt n) 0 * Q n k : ℤ) : ℝ) +
        ((1 - Q n k : ℤ) : ℝ) * Real.sqrt n = 0 := by
      push_cast; linarith
    have h0 := (sqrt_lin_indep hn _ _ hlin).2
    omega

/-- Periodicity of partial quotients is equivalent to `Q n m = 1`. -/
private lemma period_iff_Q_eq_one {n : ℕ} (hn : ¬ IsSquare n) {m : ℕ} (hm : 0 < m) :
    (∀ k : ℕ, 1 ≤ k → cfCoeff (Real.sqrt n) (k + m) = cfCoeff (Real.sqrt n) k) ↔
      Q n m = 1 := by
  constructor
  · intro hper
    rw [Q_eq_one_iff hn hm]
    apply eq_of_cfCoeff_eq
    · intro j; rw [cfRem_add, cfCoeff_cfRem]; exact cfRem_sqrt_ne_floor hn _
    · intro j; rw [cfRem_add, cfCoeff_cfRem]; exact cfRem_sqrt_ne_floor hn _
    · intro j hj; rw [cfRem_add]; exact ((pq_invariant hn _).2.2.2 (by omega)).1
    · intro j hj; rw [cfRem_add]; exact ((pq_invariant hn _).2.2.2 (by omega)).1
    · intro j
      rw [cfCoeff_cfRem, cfCoeff_cfRem]
      have h1 : m + 1 + j = (1 + j) + m := by omega
      rw [h1]
      exact hper (1 + j) (by omega)
  · intro hQ1
    have hrem1 : cfRem (Real.sqrt n) (m + 1) = cfRem (Real.sqrt n) 1 :=
      (Q_eq_one_iff hn hm).mp hQ1
    intro k hk
    have hremk : cfRem (Real.sqrt n) (k + m) = cfRem (Real.sqrt n) k := by
      have h1 : k + m = (m + 1) + (k - 1) := by omega
      have h2 : k = 1 + (k - 1) := by omega
      rw [h1, ← cfRem_add, hrem1, cfRem_add, ← h2]
    unfold cfCoeff
    change ⌊cfRem (Real.sqrt n) (k + m)⌋ = ⌊cfRem (Real.sqrt n) k⌋
    rw [hremk]

/-- Pure algebraic core of Legendre's theorem: `s ≠ 0` implies `1 ≤ 2 * y * |r * δk - s * δk1|`. -/
private lemma legendre_s_eq_zero {y qk qk1 r s : ℤ} {δk δk1 err : ℝ}
    (hqk_pos : 0 < qk) (hqk_le : qk ≤ y) (hqk1_gt : y < qk1)
    (hy_comb : y = r * qk + s * qk1)
    (hδk : 0 < δk) (hδk1 : 0 < δk1)
    (hsum1 : (qk1 : ℝ) * δk + (qk : ℝ) * δk1 = 1)
    (herr : err = |(r : ℝ) * δk - (s : ℝ) * δk1|)
    (happrox : (y : ℝ) * err < 1 / 2) : s = 0 := by
  by_contra hs_ne
  have hy_pos : 0 < y := lt_of_lt_of_le hqk_pos hqk_le
  have hqkR : (qk : ℝ) ≤ (y : ℝ) := by exact_mod_cast hqk_le
  have hyR : (0 : ℝ) < (y : ℝ) := by exact_mod_cast hy_pos
  rcases lt_or_gt_of_ne hs_ne with hs_neg | hs_pos
  · have hs1Z : 1 ≤ -s := by omega
    have hr1Z : 1 ≤ r := by
      have : r * qk = y + (-s) * qk1 := by linarith
      have : 0 < r * qk := by nlinarith
      nlinarith
    have hrqZ : qk1 ≤ r * qk := by
      have : r * qk = y + (-s) * qk1 := by linarith
      nlinarith
    have h1Z : qk1 ≤ 2 * y * r := by
      have : r * qk ≤ r * y := by nlinarith
      nlinarith
    have h2Z : qk ≤ 2 * y * (-s) := by nlinarith
    have h1 : (qk1 : ℝ) ≤ 2 * (y : ℝ) * (r : ℝ) := by exact_mod_cast h1Z
    have h2 : (qk : ℝ) ≤ 2 * (y : ℝ) * (-(s : ℝ)) := by exact_mod_cast h2Z
    have hrR : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1Z
    have hsR : (1 : ℝ) ≤ -(s : ℝ) := by exact_mod_cast hs1Z
    have herr_eq : err = (r : ℝ) * δk + (-(s : ℝ)) * δk1 := by
      rw [herr, abs_of_pos (by nlinarith)]
      ring
    have h1' : (qk1 : ℝ) * δk ≤ 2 * (y : ℝ) * (r : ℝ) * δk :=
      mul_le_mul_of_nonneg_right h1 hδk.le
    have h2' : (qk : ℝ) * δk1 ≤ 2 * (y : ℝ) * (-(s : ℝ)) * δk1 :=
      mul_le_mul_of_nonneg_right h2 hδk1.le
    linarith [show 2 * (y : ℝ) * err = 2 * (y : ℝ) * (r : ℝ) * δk + 2 * (y : ℝ) * (-(s : ℝ)) * δk1 by
      rw [herr_eq]; ring]
  · have hs1Z : 1 ≤ s := by omega
    have hr1Z : 1 ≤ -r := by
      have : (-r) * qk = s * qk1 - y := by linarith
      have : 0 < (-r) * qk := by nlinarith
      nlinarith
    have h1Z : qk1 ≤ 2 * y * (-r) := by
      have ha : qk1 ≤ s * qk1 := by nlinarith
      have hb : s * qk1 = y + (-r) * qk := by linarith
      have hc : (-r) * qk ≤ (-r) * y := by nlinarith
      nlinarith
    have h2Z : qk ≤ 2 * y * s := by nlinarith
    have h1 : (qk1 : ℝ) ≤ 2 * (y : ℝ) * (-(r : ℝ)) := by exact_mod_cast h1Z
    have h2 : (qk : ℝ) ≤ 2 * (y : ℝ) * (s : ℝ) := by exact_mod_cast h2Z
    have hrR : (1 : ℝ) ≤ -(r : ℝ) := by exact_mod_cast hr1Z
    have hsR : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs1Z
    have herr_eq : err = (-(r : ℝ)) * δk + (s : ℝ) * δk1 := by
      rw [herr, abs_of_neg (by nlinarith)]
      ring
    have h1' : (qk1 : ℝ) * δk ≤ 2 * (y : ℝ) * (-(r : ℝ)) * δk :=
      mul_le_mul_of_nonneg_right h1 hδk.le
    have h2' : (qk : ℝ) * δk1 ≤ 2 * (y : ℝ) * (s : ℝ) * δk1 :=
      mul_le_mul_of_nonneg_right h2 hδk1.le
    linarith [show 2 * (y : ℝ) * err = 2 * (y : ℝ) * (-(r : ℝ)) * δk + 2 * (y : ℝ) * (s : ℝ) * δk1 by
      rw [herr_eq]; ring]

/-- Every positive Pell solution `(x, y)` with `x^2 - n*y^2 = ±1` is a convergent `(p_k, q_k)`. -/
private lemma pell_is_convergent {n : ℕ} (hn : ¬ IsSquare n) {x y : ℕ} (hy : 0 < y)
    (hpell : (x : ℤ) ^ 2 - (n : ℤ) * (y : ℤ) ^ 2 = 1 ∨
      (x : ℤ) ^ 2 - (n : ℤ) * (y : ℤ) ^ 2 = -1) :
    ∃ k : ℕ, (x : ℤ) = convNum (Real.sqrt n) k ∧ (y : ℤ) = convDen (Real.sqrt n) k := by
  have h2 : 2 ≤ n := two_le_of_not_isSquare hn
  have hsqrt_gt1 : (1 : ℝ) < Real.sqrt n := sqrt_gt_one hn
  -- Show y * |x - y * √n| < 1/2
  have hxy_ge : (y : ℤ) ≤ (x : ℤ) := by
    have h2Z : (2 : ℤ) ≤ (n : ℤ) := by exact_mod_cast h2
    have hyZ : (1 : ℤ) ≤ (y : ℤ) := by omega
    have hsq : (y : ℤ) ^ 2 ≤ (x : ℤ) ^ 2 := by
      rcases hpell with h | h <;> nlinarith
    nlinarith
  have happrox : (y : ℝ) * |(x : ℝ) - (y : ℝ) * Real.sqrt n| < 1 / 2 := by
    have hnn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have hprod : ((x : ℝ) - (y : ℝ) * Real.sqrt n) * ((x : ℝ) + (y : ℝ) * Real.sqrt n) =
        (x : ℝ) ^ 2 - (n : ℝ) * (y : ℝ) ^ 2 := by
      nlinarith [Real.sq_sqrt hnn]
    have habs_eq : |(x : ℝ) - (y : ℝ) * Real.sqrt n| * ((x : ℝ) + (y : ℝ) * Real.sqrt n) = 1 := by
      have hpos_sum : 0 < (x : ℝ) + (y : ℝ) * Real.sqrt n := by
        have hyR : (0 : ℝ) < (y : ℝ) := by exact_mod_cast hy
        nlinarith [Real.sqrt_nonneg n]
      have h1 : |(x : ℝ) ^ 2 - (n : ℝ) * (y : ℝ) ^ 2| = 1 := by
        rcases hpell with h | h
        · have : (x : ℝ) ^ 2 - (n : ℝ) * (y : ℝ) ^ 2 = 1 := by exact_mod_cast h
          rw [this, abs_one]
        · have : (x : ℝ) ^ 2 - (n : ℝ) * (y : ℝ) ^ 2 = -1 := by exact_mod_cast h
          rw [this, abs_neg, abs_one]
      rw [← h1, ← hprod, abs_mul, abs_of_pos hpos_sum]
    have hyR : (0 : ℝ) < (y : ℝ) := by exact_mod_cast hy
    have hxyR : (y : ℝ) ≤ (x : ℝ) := by exact_mod_cast hxy_ge
    have hsum_gt : 2 * (y : ℝ) < (x : ℝ) + (y : ℝ) * Real.sqrt n := by nlinarith
    have habs_pos : 0 < |(x : ℝ) - (y : ℝ) * Real.sqrt n| := by
      by_contra h0
      push Not at h0
      have h0' : |(x : ℝ) - (y : ℝ) * Real.sqrt n| = 0 := le_antisymm h0 (abs_nonneg _)
      rw [h0', zero_mul] at habs_eq
      norm_num at habs_eq
    nlinarith
  -- Choose k such that q_k ≤ y < q_{k+1}
  have hax : ∀ k : ℕ, 1 ≤ k → 1 ≤ cfCoeff (Real.sqrt n) k := fun k hk =>
    Int.le_floor.mpr (by exact_mod_cast ((pq_invariant hn k).2.2.2 hk).1.le)
  have hden := convDen_growth (Real.sqrt n) hax
  have hex_gt : ∃ j : ℕ, (y : ℤ) < convDen (Real.sqrt n) j := ⟨y + 1, by
    have := (hden (y + 1)).1; omega⟩
  set j := Nat.find hex_gt
  have hj_lt : (y : ℤ) < convDen (Real.sqrt n) j := Nat.find_spec hex_gt
  have hj_pos : 0 < j := by
    by_contra h0
    have hj0 : j = 0 := by omega
    rw [hj0] at hj_lt
    simp [convDen] at hj_lt
    omega
  set k := j - 1
  have hk_succ : k + 1 = j := by omega
  have hqk_le : convDen (Real.sqrt n) k ≤ (y : ℤ) := by
    have hnot := Nat.find_min hex_gt (show k < j by omega)
    omega
  have hqk1_gt : (y : ℤ) < convDen (Real.sqrt n) (k + 1) := by rwa [hk_succ]
  -- Express (x, y) = r * (p_k, q_k) + s * (p_{k+1}, q_{k+1})
  set pk := convNum (Real.sqrt n) k
  set qk := convDen (Real.sqrt n) k
  set pk1 := convNum (Real.sqrt n) (k + 1)
  set qk1 := convDen (Real.sqrt n) (k + 1)
  have hdet : pk1 * qk - pk * qk1 = (-1) ^ (k + 2) := by
    have hd := det_convMat (Real.sqrt n) (k + 1)
    rw [Matrix.det_fin_two, convMat_00, convMat_10, convMat_01_succ, convMat_11_succ] at hd
    exact hd
  set ε : ℤ := (-1) ^ (k + 2)
  have hε2 : ε * ε = 1 := by
    dsimp [ε]
    rw [← pow_add, show k + 2 + (k + 2) = 2 * (k + 2) by ring, pow_mul]
    norm_num
  set r : ℤ := ε * (pk1 * (y : ℤ) - (x : ℤ) * qk1)
  set s : ℤ := ε * ((x : ℤ) * qk - pk * (y : ℤ))
  have hx_comb : (x : ℤ) = r * pk + s * pk1 := by
    have h1 : (r * pk + s * pk1) = (ε * ε) * (x : ℤ) := by
      dsimp [r, s]
      linear_combination (x : ℤ) * ε * hdet
    rw [hε2, one_mul] at h1
    exact h1.symm
  have hy_comb : (y : ℤ) = r * qk + s * qk1 := by
    have h1 : (r * qk + s * qk1) = (ε * ε) * (y : ℤ) := by
      dsimp [r, s]
      linear_combination (y : ℤ) * ε * hdet
    rw [hε2, one_mul] at h1
    exact h1.symm
  have hs0 : s = 0 := by
    by_contra hs_ne
    have hqk_pos : 0 < qk := by have := (hden k).2.1; omega
    -- Compute δ_k and δ_{k+1}
    set δk : ℝ := |(pk : ℝ) - (qk : ℝ) * Real.sqrt n|
    set δk1 : ℝ := |(pk1 : ℝ) - (qk1 : ℝ) * Real.sqrt n|
    have herr_k := conv_error_eq (Real.sqrt n) (cfRem_sqrt_ne_floor hn) k
    have herr_k1 := conv_error_eq (Real.sqrt n) (cfRem_sqrt_ne_floor hn) (k + 1)
    rw [convMat_00, convMat_10] at herr_k herr_k1
    have hDk_pos : 0 < cfRem (Real.sqrt n) (k + 1) * (qk : ℝ) + (convMat (Real.sqrt n) k 1 1 : ℝ) := by
      have h1 := ((pq_invariant hn (k + 1)).2.2.2 (Nat.succ_pos k)).1
      have h2 : (0 : ℝ) < (qk : ℝ) := by exact_mod_cast hqk_pos
      have h3 : (0 : ℝ) ≤ (convMat (Real.sqrt n) k 1 1 : ℝ) := by exact_mod_cast (hden k).2.2
      nlinarith
    have hDk1_pos : 0 < cfRem (Real.sqrt n) (k + 2) * (qk1 : ℝ) + (convMat (Real.sqrt n) (k + 1) 1 1 : ℝ) := by
      have h1 := ((pq_invariant hn (k + 2)).2.2.2 (Nat.succ_pos (k + 1))).1
      have h2 : (0 : ℝ) < (qk1 : ℝ) := by
        have := (hden (k + 1)).2.1; exact_mod_cast (show 0 < qk1 by omega)
      have h3 : (0 : ℝ) ≤ (convMat (Real.sqrt n) (k + 1) 1 1 : ℝ) := by exact_mod_cast (hden (k + 1)).2.2
      nlinarith
    -- Sign identities: (-1)^(k+1) * (pk - qk*√n) = δk > 0 and (-1)^(k+2) * (pk1 - qk1*√n) = δk1 > 0
    have hsign_k : ((-1 : ℝ) ^ (k + 1)) * ((pk : ℝ) - (qk : ℝ) * Real.sqrt n) = δk ∧ 0 < δk := by
      have hm : ((-1 : ℝ) ^ (k + 1)) * ((pk : ℝ) - (qk : ℝ) * Real.sqrt n) *
          (cfRem (Real.sqrt n) (k + 1) * (qk : ℝ) + (convMat (Real.sqrt n) k 1 1 : ℝ)) = 1 := by
        calc _ = ((-1 : ℝ) ^ (k + 1)) * (((pk : ℝ) - (qk : ℝ) * Real.sqrt n) *
              (cfRem (Real.sqrt n) (k + 1) * (qk : ℝ) + (convMat (Real.sqrt n) k 1 1 : ℝ))) := by ring
          _ = ((-1 : ℝ) ^ (k + 1)) * ((-1 : ℝ) ^ (k + 1)) := by rw [herr_k]
          _ = 1 := by rw [← pow_add, show k + 1 + (k + 1) = 2 * (k + 1) by ring, pow_mul]; norm_num
      have hpos : 0 < ((-1 : ℝ) ^ (k + 1)) * ((pk : ℝ) - (qk : ℝ) * Real.sqrt n) := by nlinarith
      have habs : |((-1 : ℝ) ^ (k + 1)) * ((pk : ℝ) - (qk : ℝ) * Real.sqrt n)| = δk := by
        rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      rw [abs_of_pos hpos] at habs
      exact ⟨habs, habs ▸ hpos⟩
    have hsign_k1 : ((-1 : ℝ) ^ (k + 2)) * ((pk1 : ℝ) - (qk1 : ℝ) * Real.sqrt n) = δk1 ∧ 0 < δk1 := by
      have hm : ((-1 : ℝ) ^ (k + 2)) * ((pk1 : ℝ) - (qk1 : ℝ) * Real.sqrt n) *
          (cfRem (Real.sqrt n) (k + 2) * (qk1 : ℝ) + (convMat (Real.sqrt n) (k + 1) 1 1 : ℝ)) = 1 := by
        calc _ = ((-1 : ℝ) ^ (k + 2)) * (((pk1 : ℝ) - (qk1 : ℝ) * Real.sqrt n) *
              (cfRem (Real.sqrt n) (k + 2) * (qk1 : ℝ) + (convMat (Real.sqrt n) (k + 1) 1 1 : ℝ))) := by ring
          _ = ((-1 : ℝ) ^ (k + 2)) * ((-1 : ℝ) ^ (k + 2)) := by rw [herr_k1]
          _ = 1 := by rw [← pow_add, show k + 2 + (k + 2) = 2 * (k + 2) by ring, pow_mul]; norm_num
      have hpos : 0 < ((-1 : ℝ) ^ (k + 2)) * ((pk1 : ℝ) - (qk1 : ℝ) * Real.sqrt n) := by nlinarith
      have habs : |((-1 : ℝ) ^ (k + 2)) * ((pk1 : ℝ) - (qk1 : ℝ) * Real.sqrt n)| = δk1 := by
        rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      rw [abs_of_pos hpos] at habs
      exact ⟨habs, habs ▸ hpos⟩
    -- Exact identity: qk1 * δk + qk * δk1 = 1
    have hsum1 : (qk1 : ℝ) * δk + (qk : ℝ) * δk1 = 1 := by
      rw [← hsign_k.1, ← hsign_k1.1]
      have hpow1 : (-1 : ℝ) ^ (k + 2) = -((-1 : ℝ) ^ (k + 1)) := by rw [pow_succ]; ring
      have hdetR : (pk1 : ℝ) * (qk : ℝ) - (pk : ℝ) * (qk1 : ℝ) = (-1 : ℝ) ^ (k + 2) := by
        exact_mod_cast hdet
      have h1 : (qk1 : ℝ) * (((-1 : ℝ) ^ (k + 1)) * ((pk : ℝ) - (qk : ℝ) * Real.sqrt n)) +
          (qk : ℝ) * (((-1 : ℝ) ^ (k + 2)) * ((pk1 : ℝ) - (qk1 : ℝ) * Real.sqrt n)) =
          ((-1 : ℝ) ^ (k + 2)) * ((pk1 : ℝ) * (qk : ℝ) - (pk : ℝ) * (qk1 : ℝ)) := by
        rw [hpow1]; ring
      rw [h1, hdetR, ← pow_add, show k + 2 + (k + 2) = 2 * (k + 2) by ring, pow_mul]
      norm_num
    -- Opposite signs of r and s
    have hcombR : (x : ℝ) - (y : ℝ) * Real.sqrt n =
        (r : ℝ) * ((pk : ℝ) - (qk : ℝ) * Real.sqrt n) +
        (s : ℝ) * ((pk1 : ℝ) - (qk1 : ℝ) * Real.sqrt n) := by
      have hxR : (x : ℝ) = (r : ℝ) * (pk : ℝ) + (s : ℝ) * (pk1 : ℝ) := by exact_mod_cast hx_comb
      have hyR : (y : ℝ) = (r : ℝ) * (qk : ℝ) + (s : ℝ) * (qk1 : ℝ) := by exact_mod_cast hy_comb
      rw [hxR, hyR]; ring
    have hmul_sign : ((-1 : ℝ) ^ (k + 1)) * ((x : ℝ) - (y : ℝ) * Real.sqrt n) =
        (r : ℝ) * δk - (s : ℝ) * δk1 := by
      rw [hcombR, mul_add]
      have hpow1 : (-1 : ℝ) ^ (k + 2) = -((-1 : ℝ) ^ (k + 1)) := by rw [pow_succ]; ring
      calc (-1 : ℝ) ^ (k + 1) * ((r : ℝ) * ((pk : ℝ) - (qk : ℝ) * Real.sqrt n)) +
            (-1 : ℝ) ^ (k + 1) * ((s : ℝ) * ((pk1 : ℝ) - (qk1 : ℝ) * Real.sqrt n))
          = (r : ℝ) * ((-1 : ℝ) ^ (k + 1) * ((pk : ℝ) - (qk : ℝ) * Real.sqrt n)) -
            (s : ℝ) * ((-1 : ℝ) ^ (k + 2) * ((pk1 : ℝ) - (qk1 : ℝ) * Real.sqrt n)) := by
              rw [hpow1]; ring
        _ = (r : ℝ) * δk - (s : ℝ) * δk1 := by rw [hsign_k.1, hsign_k1.1]
    have habs_comb : |(x : ℝ) - (y : ℝ) * Real.sqrt n| = |(r : ℝ) * δk - (s : ℝ) * δk1| := by
      rw [← hmul_sign, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    exact absurd (legendre_s_eq_zero hqk_pos hqk_le hqk1_gt hy_comb
      hsign_k.2 hsign_k1.2 hsum1 habs_comb happrox) hs_ne
  -- Now s = 0, so x = r * pk and y = r * qk
  rw [hs0, zero_mul, add_zero] at hx_comb hy_comb
  have hr_pos : 0 < r := by
    have hqk_pos : 0 < qk := by have := (hden k).2.1; omega
    nlinarith
  have hr_sq : r ^ 2 ∣ 1 := by
    have h1 : r ^ 2 * (pk ^ 2 - (n : ℤ) * qk ^ 2) = (x : ℤ) ^ 2 - (n : ℤ) * (y : ℤ) ^ 2 := by
      rw [hx_comb, hy_comb]; ring
    rcases hpell with h | h
    · exact ⟨pk ^ 2 - (n : ℤ) * qk ^ 2, by linarith⟩
    · exact ⟨-(pk ^ 2 - (n : ℤ) * qk ^ 2), by linarith⟩
  have hr1 : r = 1 := by
    have hle : r ^ 2 ≤ 1 := Int.le_of_dvd (by norm_num) hr_sq
    nlinarith
  rw [hr1, one_mul] at hx_comb hy_comb
  exact ⟨k, hx_comb, hy_comb⟩

/-- Monotonicity of convergent numerators `convNum (√n)`. -/
private lemma convNum_mono {n : ℕ} (hn : ¬ IsSquare n) :
    ∀ j k : ℕ, j ≤ k → convNum (Real.sqrt n) j ≤ convNum (Real.sqrt n) k := by
  have ha0 : 1 ≤ cfCoeff (Real.sqrt n) 0 :=
    Int.le_floor.mpr (by exact_mod_cast (sqrt_gt_one hn).le)
  have ha : ∀ r : ℕ, 1 ≤ r → 1 ≤ cfCoeff (Real.sqrt n) r := fun r hr =>
    Int.le_floor.mpr (by exact_mod_cast ((pq_invariant hn r).2.2.2 hr).1.le)
  have hpos : ∀ r : ℕ, 1 ≤ convNum (Real.sqrt n) r := by
    intro r
    induction r using Nat.strong_induction_on with
    | h r ih =>
      match r with
      | 0 => exact ha0
      | 1 =>
        have h1 := ha 1 (le_refl 1)
        change 1 ≤ cfCoeff (Real.sqrt n) 1 * cfCoeff (Real.sqrt n) 0 + 1
        nlinarith
      | s + 2 =>
        have h1 := ih (s + 1) (by omega)
        have h0 := ih s (by omega)
        have ha2 := ha (s + 2) (by omega)
        change 1 ≤ cfCoeff (Real.sqrt n) (s + 2) * convNum (Real.sqrt n) (s + 1) + convNum (Real.sqrt n) s
        nlinarith
  have hstep : ∀ r : ℕ, convNum (Real.sqrt n) r ≤ convNum (Real.sqrt n) (r + 1) := by
    intro r
    match r with
    | 0 =>
      have h1 := ha 1 (le_refl 1)
      change cfCoeff (Real.sqrt n) 0 ≤ cfCoeff (Real.sqrt n) 1 * cfCoeff (Real.sqrt n) 0 + 1
      nlinarith
    | s + 1 =>
      have h1 := hpos (s + 1)
      have h0 := hpos s
      have ha2 := ha (s + 2) (by omega)
      change convNum (Real.sqrt n) (s + 1) ≤
        cfCoeff (Real.sqrt n) (s + 2) * convNum (Real.sqrt n) (s + 1) + convNum (Real.sqrt n) s
      nlinarith
  intro j k hjk
  induction hjk with
  | refl => exact le_refl _
  | @step m _ ih => exact le_trans ih (hstep m)

/-- The fundamental Pell solution `a n` equals `convNum (√n) (cfPeriod n - 1)`. -/
private lemma a_eq_convNum_period {n : ℕ} (hn : ¬ IsSquare n) :
    (a n : ℤ) = convNum (Real.sqrt n) (cfPeriod n - 1) := by
  set S := {m : ℕ | 0 < m ∧ ∀ k : ℕ, 1 ≤ k →
    cfCoeff (Real.sqrt n) (k + m) = cfCoeff (Real.sqrt n) k}
  have hSne : S.Nonempty := exists_period hn
  have hm_eq : cfPeriod n = sInf S := by unfold cfPeriod; rw [if_neg hn]
  set m := cfPeriod n
  have hm_mem : m ∈ S := hm_eq ▸ Nat.sInf_mem hSne
  have hm_pos : 0 < m := hm_mem.1
  have hQm : Q n m = 1 := (period_iff_Q_eq_one hn hm_pos).mp hm_mem.2
  have hm_le : ∀ r : ℕ, 0 < r → Q n r = 1 → m ≤ r := fun r hr hQr => by
    rw [hm_eq]
    exact Nat.sInf_le ⟨hr, (period_iff_Q_eq_one hn hr).mpr hQr⟩
  have hax : ∀ k : ℕ, 1 ≤ k → 1 ≤ cfCoeff (Real.sqrt n) k := fun k hk =>
    Int.le_floor.mpr (by exact_mod_cast ((pq_invariant hn k).2.2.2 hk).1.le)
  have hpm_pos : 0 < convNum (Real.sqrt n) (m - 1) := by
    have h0 : 1 ≤ convNum (Real.sqrt n) 0 :=
      Int.le_floor.mpr (by exact_mod_cast (sqrt_gt_one hn).le)
    have hle := convNum_mono hn 0 (m - 1) (Nat.zero_le _)
    omega
  have hqm_pos : 0 < convDen (Real.sqrt n) (m - 1) := by
    have := (convDen_growth (Real.sqrt n) hax (m - 1)).2.1
    omega
  set pm : ℕ := (convNum (Real.sqrt n) (m - 1)).toNat
  set qm : ℕ := (convDen (Real.sqrt n) (m - 1)).toNat
  have hpmZ : (pm : ℤ) = convNum (Real.sqrt n) (m - 1) := Int.toNat_of_nonneg hpm_pos.le
  have hqmZ : (qm : ℤ) = convDen (Real.sqrt n) (m - 1) := Int.toNat_of_nonneg hqm_pos.le
  have hpell_m : (pm : ℤ) ^ 2 - (n : ℤ) * (qm : ℤ) ^ 2 = 1 ∨
      (pm : ℤ) ^ 2 - (n : ℤ) * (qm : ℤ) ^ 2 = -1 := by
    rw [hpmZ, hqmZ]
    have hp := (pell_conv_eq hn (m - 1)).1
    have hm1 : m - 1 + 1 = m := by omega
    rw [hm1, hQm, mul_one] at hp
    rcases Nat.even_or_odd m with ⟨t, ht⟩ | ⟨t, ht⟩
    · left; rw [hp, ht, ← two_mul, pow_mul]; norm_num
    · right; rw [hp, ht, pow_succ, pow_mul]; norm_num
  have ha_eq : a n = pm := by
    unfold a
    rw [if_neg hn]
    apply IsLeast.csInf_eq
    refine ⟨⟨qm, by omega, hpell_m⟩, ?_⟩
    intro x hx
    rcases hx with ⟨y, hy, hpell⟩
    obtain ⟨k, hxk, hyk⟩ := pell_is_convergent hn hy hpell
    have hp := (pell_conv_eq hn k).1
    rw [← hxk, ← hyk] at hp
    have hQk1_pos : 0 < Q n (k + 1) := (pq_invariant hn (k + 1)).1
    have hQk1 : Q n (k + 1) = 1 := by
      have hsign : (-1 : ℤ) ^ (k + 1) = 1 ∨ (-1 : ℤ) ^ (k + 1) = -1 := by
        rcases Nat.even_or_odd (k + 1) with ⟨t, ht⟩ | ⟨t, ht⟩
        · left; rw [ht, ← two_mul, pow_mul]; norm_num
        · right; rw [ht, pow_succ, pow_mul]; norm_num
      rcases hpell with h | h <;> rw [h] at hp <;> rcases hsign with hs | hs <;> rw [hs] at hp <;> omega
    have hm_le_k1 : m ≤ k + 1 := hm_le (k + 1) (Nat.succ_pos k) hQk1
    have hmono := convNum_mono hn (m - 1) k (by omega)
    omega
  rw [ha_eq, hpmZ]

/-- Product of `r` consecutive step matrices starting at index `start + 1`. -/
private noncomputable def stepProd (x : ℝ) (start : ℕ) : ℕ → Matrix (Fin 2) (Fin 2) ℤ
  | 0 => 1
  | r + 1 => stepProd x start r * stepMat (cfCoeff x (start + r + 1))

private lemma convMat_add (x : ℝ) (k r : ℕ) :
    convMat x (k + r) = convMat x k * stepProd x k r := by
  induction r with
  | zero => simp [stepProd]
  | succ r ih =>
    rw [← Nat.add_assoc, convMat, ih, stepProd, Matrix.mul_assoc]

private lemma det_stepProd (x : ℝ) (k r : ℕ) :
    (stepProd x k r).det = (-1) ^ r := by
  induction r with
  | zero => simp [stepProd]
  | succ r ih =>
    rw [stepProd, Matrix.det_mul, ih, det_stepMat, pow_succ]

private lemma stepProd_congr {x : ℝ} {k₁ k₂ r : ℕ}
    (h : ∀ i : ℕ, i < r → cfCoeff x (k₁ + i + 1) = cfCoeff x (k₂ + i + 1)) :
    stepProd x k₁ r = stepProd x k₂ r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [stepProd, stepProd, ih (fun i hi => h i (by omega)), h r (Nat.lt_succ_self r)]

private lemma stepProd_succ_left (x : ℝ) (k r : ℕ) :
    stepProd x k (r + 1) = stepMat (cfCoeff x (k + 1)) * stepProd x (k + 1) r := by
  induction r with
  | zero => simp [stepProd]
  | succ r ih =>
    rw [stepProd, ih, stepProd, Matrix.mul_assoc]
    congr 2
    ring_nf

/-- 2×2 Cayley-Hamilton theorem over `ℤ`. -/
private lemma cayley_hamilton_two (T : Matrix (Fin 2) (Fin 2) ℤ) :
    T * T = (T.trace) • T - (T.det) • (1 : Matrix (Fin 2) (Fin 2) ℤ) := by
  ext i j
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
    Matrix.trace, Matrix.diag_apply, Matrix.det_fin_two, Fin.sum_univ_two, Matrix.one_apply]
  fin_cases i <;> fin_cases j <;> simp <;> ring

/-- Cyclic invariance of trace of `stepProd` under periodic partial quotients. -/
private lemma trace_stepProd_shift (x : ℝ) (m : ℕ) (hm : 0 < m)
    (hper : ∀ j : ℕ, 1 ≤ j → cfCoeff x (j + m) = cfCoeff x j) (k : ℕ) :
    (stepProd x k m).trace = (stepProd x 0 m).trace := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [← ih]
    cases m with
    | zero => omega
    | succ m' =>
      have h1 : stepProd x k (m' + 1) = stepMat (cfCoeff x (k + 1)) * stepProd x (k + 1) m' :=
        stepProd_succ_left x k m'
      have h2 : stepProd x (k + 1) (m' + 1) = stepProd x (k + 1) m' * stepMat (cfCoeff x (k + 1)) := by
        rw [stepProd]
        congr 2
        have heq : k + 1 + m' + 1 = (k + 1) + (m' + 1) := by omega
        rw [heq]
        exact hper (k + 1) (by omega)
      rw [h1, h2, Matrix.trace_mul_comm]

/-- Trace of the fundamental period transfer matrix `stepProd (√n) 0 m` equals `2 * a n`. -/
private lemma trace_stepProd_zero {n : ℕ} (hn : ¬ IsSquare n) :
    (stepProd (Real.sqrt n) 0 (cfPeriod n)).trace = 2 * (a n : ℤ) := by
  set S := {m : ℕ | 0 < m ∧ ∀ k : ℕ, 1 ≤ k →
    cfCoeff (Real.sqrt n) (k + m) = cfCoeff (Real.sqrt n) k}
  have hSne : S.Nonempty := exists_period hn
  have hm_eq : cfPeriod n = sInf S := by unfold cfPeriod; rw [if_neg hn]
  set m := cfPeriod n
  have hm_mem : m ∈ S := hm_eq ▸ Nat.sInf_mem hSne
  have hm_pos : 0 < m := hm_mem.1
  have hQm : Q n m = 1 := (period_iff_Q_eq_one hn hm_pos).mp hm_mem.2
  have hinv_m := pq_invariant hn m
  rcases hinv_m.2.2.2 hm_pos with ⟨_, hcg, hcl⟩
  rw [hQm] at hcg hcl
  simp only [Int.cast_one, div_one] at hcg hcl
  have hPm : P n m = cfCoeff (Real.sqrt n) 0 := by
    unfold cfCoeff
    change P n m = ⌊Real.sqrt n⌋
    symm
    exact Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩
  have ham : cfCoeff (Real.sqrt n) m = 2 * cfCoeff (Real.sqrt n) 0 := by
    have hxm : cfRem (Real.sqrt n) m = Real.sqrt n + (cfCoeff (Real.sqrt n) 0 : ℝ) := by
      rw [hinv_m.2.2.1, hQm, hPm]; simp
    unfold cfCoeff
    change ⌊cfRem (Real.sqrt n) m⌋ = 2 * ⌊Real.sqrt n⌋
    rw [hxm, Int.floor_add_intCast]
    change ⌊Real.sqrt n⌋ + ⌊Real.sqrt n⌋ = 2 * ⌊Real.sqrt n⌋
    ring
  set a0 := cfCoeff (Real.sqrt n) 0
  set T := stepProd (Real.sqrt n) 0 m
  have hMT : convMat (Real.sqrt n) m = stepMat a0 * T := by
    have := convMat_add (Real.sqrt n) 0 m
    simpa [convMat] using this
  -- Multiply on left by stepMat_inv = !![0, 1; 1, -a0]
  have hT_eq : T = !![0, 1; 1, -a0] * convMat (Real.sqrt n) m := by
    rw [hMT, ← Matrix.mul_assoc]
    have hinv : (!![0, 1; 1, -a0] : Matrix (Fin 2) (Fin 2) ℤ) * stepMat a0 = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [stepMat, Matrix.mul_apply, Fin.sum_univ_two]
    rw [hinv, Matrix.one_mul]
  have htr : T.trace = convMat (Real.sqrt n) m 1 0 +
      (convMat (Real.sqrt n) m 0 1 - a0 * convMat (Real.sqrt n) m 1 1) := by
    rw [hT_eq]
    simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, Matrix.mul_apply,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  -- Express convMat m entries via m - 1
  have hm1 : m = (m - 1) + 1 := by omega
  have h10 : convMat (Real.sqrt n) m 1 0 =
      2 * a0 * convDen (Real.sqrt n) (m - 1) + convMat (Real.sqrt n) (m - 1) 1 1 := by
    conv_lhs => rw [hm1, convMat]
    simp only [Matrix.mul_apply, Fin.sum_univ_two, stepMat, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, ← hm1, ham, convMat_10]
    ring
  have h01 : convMat (Real.sqrt n) m 0 1 = convNum (Real.sqrt n) (m - 1) := by
    conv_lhs => rw [hm1]; exact convMat_01_succ (Real.sqrt n) (m - 1)
  have h11 : convMat (Real.sqrt n) m 1 1 = convDen (Real.sqrt n) (m - 1) := by
    conv_lhs => rw [hm1]; exact convMat_11_succ (Real.sqrt n) (m - 1)
  have hrel := (pell_conv_eq hn (m - 1)).2
  rw [← hm1, hPm, hQm, one_mul] at hrel
  rw [htr, h10, h01, h11, a_eq_convNum_period hn]
  linarith

theorem main_proof :
    ∀ n : ℕ, ¬ IsSquare n →
      let m := cfPeriod n
      (∀ k : ℕ, (convDen (Real.sqrt n) (k + 2 * m) : ℚ) =
          2 * (a n : ℚ) * convDen (Real.sqrt n) (k + m) - (-1) ^ m * convDen (Real.sqrt n) k) ∧
      (∀ k : ℕ, (convNum (Real.sqrt n) (k + 2 * m) : ℚ) =
          2 * (a n : ℚ) * convNum (Real.sqrt n) (k + m) - (-1) ^ m * convNum (Real.sqrt n) k) := by
  intro n hn
  dsimp only
  set S := {m : ℕ | 0 < m ∧ ∀ k : ℕ, 1 ≤ k →
    cfCoeff (Real.sqrt n) (k + m) = cfCoeff (Real.sqrt n) k}
  have hSne : S.Nonempty := exists_period hn
  have hm_eq : cfPeriod n = sInf S := by unfold cfPeriod; rw [if_neg hn]
  set m := cfPeriod n
  have hm_mem : m ∈ S := hm_eq ▸ Nat.sInf_mem hSne
  have hm_pos : 0 < m := hm_mem.1
  have hper := hm_mem.2
  have hmat_rec : ∀ k : ℕ,
      convMat (Real.sqrt n) (k + 2 * m) =
        (2 * (a n : ℤ)) • convMat (Real.sqrt n) (k + m) -
        ((-1 : ℤ) ^ m) • convMat (Real.sqrt n) k := by
    intro k
    set T := stepProd (Real.sqrt n) k m
    have hTk : stepProd (Real.sqrt n) (k + m) m = T := by
      apply stepProd_congr
      intro i _
      have heq : k + m + i + 1 = (k + i + 1) + m := by omega
      rw [heq]
      exact hper (k + i + 1) (by omega)
    have hM1 : convMat (Real.sqrt n) (k + m) = convMat (Real.sqrt n) k * T :=
      convMat_add (Real.sqrt n) k m
    have hM2 : convMat (Real.sqrt n) (k + 2 * m) = convMat (Real.sqrt n) k * (T * T) := by
      have h2m : k + 2 * m = (k + m) + m := by omega
      rw [h2m, convMat_add, hTk, hM1, Matrix.mul_assoc]
    have hCH := cayley_hamilton_two T
    have htr : T.trace = 2 * (a n : ℤ) := by
      rw [trace_stepProd_shift (Real.sqrt n) m hm_pos hper k, trace_stepProd_zero hn]
    have hdet : T.det = (-1) ^ m := det_stepProd (Real.sqrt n) k m
    rw [htr, hdet] at hCH
    rw [hM2, hCH, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one, ← hM1]
  constructor
  · intro k
    have hZ : convDen (Real.sqrt n) (k + 2 * m) =
        2 * (a n : ℤ) * convDen (Real.sqrt n) (k + m) -
        (-1 : ℤ) ^ m * convDen (Real.sqrt n) k := by
      have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ => M 1 0) (hmat_rec k)
      simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, convMat_10] at h
      exact h
    exact_mod_cast hZ
  · intro k
    have hZ : convNum (Real.sqrt n) (k + 2 * m) =
        2 * (a n : ℤ) * convNum (Real.sqrt n) (k + m) -
        (-1 : ℤ) ^ m * convNum (Real.sqrt n) k := by
      have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ => M 0 0) (hmat_rec k)
      simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, convMat_00] at h
      exact h
    exact_mod_cast hZ

end OMA.P_oeis_a006702

theorem OMA.solution : type_of% @OMA.S_oeis_a006702.main :=
  OMA.P_oeis_a006702.main_proof
