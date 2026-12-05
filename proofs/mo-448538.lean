import OMAStatements.S_mo_448538

/-!
# Disproof of MO 448538: Bounds on the coin-flipping degree

We refute `OMA.S_mo_448538.main` by exhibiting the quadratic family
`p_M(x) = (4 - 1/M) * x * (1 - x)` for `M = B 2 + 1`. Every `p_M` has `natDegree = 2`, maps
`[0, 1]` into `[0, 1]`, and maps `(0, 1)` into `(0, 1)`. For `n ≥ 2`, linear independence of the
degree-`n` Bernstein basis forces the unique degree-`n` Bernstein coefficients to be
`b_k = (4 - 1/M) * k * (n - k) / (n * (n - 1))`. At `k = ⌊n/2⌋`, we have `b_k > 1` whenever
`2 ≤ n ≤ B 2`, while `n < 2` is impossible since `p_M.natDegree = 2`.
-/

namespace OMA.P448538

open OMA.S_mo_448538 Polynomial

private lemma bernstein_lin_indep (n : ℕ) (d : Fin (n + 1) → ℝ)
    (hsum : ∑ k : Fin (n + 1), C (d k) * X ^ k.val * (1 - X) ^ (n - k.val) = 0) :
    ∀ k : Fin (n + 1), d k = 0 := by
  have hstrong : ∀ m : ℕ, ∀ (hm : m < n + 1), d ⟨m, hm⟩ = 0 := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro hm
      have hfactor : ∑ j : Fin (n + 1), C (d j) * X ^ j.val * (1 - X) ^ (n - j.val) =
          X ^ m * ∑ j : Fin (n + 1),
            if m ≤ j.val then C (d j) * X ^ (j.val - m) * (1 - X) ^ (n - j.val) else 0 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        split_ifs with hj
        · have hpow : X ^ m * (C (d j) * X ^ (j.val - m) * (1 - X) ^ (n - j.val)) =
              C (d j) * (X ^ m * X ^ (j.val - m)) * (1 - X) ^ (n - j.val) := by ring
          rw [hpow, ← pow_add, Nat.add_sub_cancel' hj]
        · have hjlt : j.val < m := Nat.lt_of_not_ge hj
          rw [ih j.val hjlt j.isLt, map_zero, zero_mul, zero_mul, mul_zero]
      rw [hfactor] at hsum
      have hnz : (X : Polynomial ℝ) ^ m ≠ 0 := pow_ne_zero m X_ne_zero
      have hrem : ∑ j : Fin (n + 1),
          (if m ≤ j.val then C (d j) * X ^ (j.val - m) * (1 - X) ^ (n - j.val) else 0) = 0 :=
        (mul_eq_zero.mp hsum).resolve_left hnz
      have hev := congrArg (eval 0) hrem
      rw [eval_finsetSum, eval_zero] at hev
      have hterm : ∀ j : Fin (n + 1),
          eval 0 (if m ≤ j.val then C (d j) * X ^ (j.val - m) * (1 - X) ^ (n - j.val) else 0) =
            if j.val = m then d j else 0 := by
        intro j
        split_ifs with h1 h2 h2
        · simp [h2]
        · have hpos : 0 < j.val - m := Nat.sub_pos_of_lt (lt_of_le_of_ne h1 (Ne.symm h2))
          simp [zero_pow hpos.ne']
        · omega
        · simp
      simp_rw [hterm] at hev
      rw [Finset.sum_eq_single ⟨m, hm⟩] at hev
      · simpa using hev
      · intro j _ hjne
        have hval : j.val ≠ m := fun h => hjne (Fin.ext h)
        simp [hval]
      · intro hmem
        exact absurd (Finset.mem_univ _) hmem
  intro k
  exact hstrong k.val k.isLt

private lemma succ_mul_choose_eq : ∀ n k : ℕ,
    (n + 1) * n.choose k = (k + 1) * (n + 1).choose (k + 1) := by
  intro n
  induction n with
  | zero =>
    intro k
    cases k with
    | zero => simp
    | succ k => simp [Nat.choose_eq_zero_of_lt]
  | succ n ih =>
    intro k
    cases k with
    | zero => simp [Nat.choose_one_right]
    | succ k =>
      have h1 := ih k
      have h2 := ih (k + 1)
      have h3 : (n + 1).choose (k + 1) = n.choose k + n.choose (k + 1) :=
        Nat.choose_succ_succ n k
      have h4 : (n + 2).choose (k + 2) = (n + 1).choose (k + 1) + (n + 1).choose (k + 2) :=
        Nat.choose_succ_succ (n + 1) (k + 1)
      rw [h4]
      nlinarith

private lemma mul_choose_mul {n k : ℕ} (hn : 2 ≤ n) (hk1 : 1 ≤ k) (hkn : k ≤ n - 1) :
    k * (n - k) * n.choose k = n * (n - 1) * (n - 2).choose (k - 1) := by
  have h1 : n * (n - 1).choose (k - 1) = k * n.choose k := by
    have hs := succ_mul_choose_eq (n - 1) (k - 1)
    rwa [Nat.sub_add_cancel (by omega : 1 ≤ n), Nat.sub_add_cancel hk1] at hs
  have h2 : (n - 1) * (n - 2).choose (k - 1) = (n - k) * (n - 1).choose (k - 1) := by
    have hs := succ_mul_choose_eq (n - 2) (n - k - 1)
    have h21 : n - 2 + 1 = n - 1 := by omega
    have hnk : n - k - 1 + 1 = n - k := by omega
    rw [h21, hnk] at hs
    have hsym1 : (n - 2).choose (n - k - 1) = (n - 2).choose (k - 1) := by
      rw [← Nat.choose_symm (by omega : k - 1 ≤ n - 2)]
      congr 1
      omega
    have hsym2 : (n - 1).choose (n - k) = (n - 1).choose (k - 1) := by
      rw [← Nat.choose_symm (by omega : k - 1 ≤ n - 1)]
      congr 1
      omega
    rwa [hsym1, hsym2] at hs
  calc
    k * (n - k) * n.choose k = (n - k) * (k * n.choose k) := by ring
    _ = (n - k) * (n * (n - 1).choose (k - 1)) := by rw [h1]
    _ = n * ((n - k) * (n - 1).choose (k - 1)) := by ring
    _ = n * ((n - 1) * (n - 2).choose (k - 1)) := by rw [h2]
    _ = n * (n - 1) * (n - 2).choose (k - 1) := by ring

private lemma bernstein_quad (n : ℕ) (hn : 2 ≤ n) (r : ℝ) :
    ∑ k : Fin (n + 1),
      C (r * (k.val * (n - k.val) : ℝ) / (n * (n - 1) : ℝ) * (n.choose k.val : ℝ)) *
        X ^ k.val * (1 - X) ^ (n - k.val) = C r * X * (1 - X) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [Fin.sum_univ_succ]
  have h0 : (0 : Fin (m + 3)).val = 0 := rfl
  simp only [h0, Nat.cast_zero, zero_mul, mul_zero, zero_div, map_zero, zero_add]
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.val_succ, Fin.val_last, Nat.sub_self, sub_self, mul_zero, zero_mul, zero_div,
    map_zero, add_zero]
  trans C r * X * (1 - X) * ∑ j : Fin (m + 1),
        C (m.choose j.val : ℝ) * X ^ j.val * (1 - X) ^ (m - j.val)
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hk1 : 1 ≤ j.val + 1 := Nat.succ_le_succ (Nat.zero_le _)
    have hkn : j.val + 1 ≤ m + 1 := j.isLt
    have hmul := mul_choose_mul (n := m + 2) (k := j.val + 1) (by omega) hk1 (by omega)
    have hmulR : ((j.val + 1 : ℕ) : ℝ) * ((m + 2 - (j.val + 1) : ℕ) : ℝ) *
        ((m + 2).choose (j.val + 1) : ℝ) =
        ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * (m.choose j.val : ℝ) := by
      exact_mod_cast hmul
    have hden : ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hcast_num : ((m + 2 : ℕ) : ℝ) - ((j.val + 1 : ℕ) : ℝ) = ((m + 2 - (j.val + 1) : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega : j.val + 1 ≤ m + 2)]
    have hcast_den : ((m + 2 : ℕ) : ℝ) - 1 = ((m + 1 : ℕ) : ℝ) := by
      push_cast; ring
    have hcoeff : r * (((j.castSucc.val + 1 : ℕ) : ℝ) * (((m + 2 : ℕ) : ℝ) - ((j.castSucc.val + 1 : ℕ) : ℝ))) /
        (((m + 2 : ℕ) : ℝ) * (((m + 2 : ℕ) : ℝ) - 1)) * ((m + 2).choose (j.castSucc.val + 1) : ℝ) =
        r * (m.choose j.val : ℝ) := by
      have hjv : j.castSucc.val = j.val := rfl
      rw [hjv, hcast_num, hcast_den]
      calc
        r * (((j.val + 1 : ℕ) : ℝ) * ((m + 2 - (j.val + 1) : ℕ) : ℝ)) /
            (((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ)) * ((m + 2).choose (j.val + 1) : ℝ)
          = r * (((j.val + 1 : ℕ) : ℝ) * ((m + 2 - (j.val + 1) : ℕ) : ℝ) *
              ((m + 2).choose (j.val + 1) : ℝ)) /
              (((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ)) := by ring
        _ = r * (((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * (m.choose j.val : ℝ)) /
              (((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ)) := by rw [hmulR]
        _ = r * (m.choose j.val : ℝ) := by field_simp
    have hjv : j.castSucc.val = j.val := rfl
    have hexp : m + 2 - (j.val + 1) = (m - j.val) + 1 := by omega
    rw [hjv] at hcoeff ⊢
    rw [hcoeff, hexp, map_mul, pow_succ', pow_succ]
    ring
  · have hone : ∑ j : Fin (m + 1), C (m.choose j.val : ℝ) * X ^ j.val * (1 - X) ^ (m - j.val) = 1 := by
      rw [Fin.sum_univ_eq_sum_range (fun j => C (m.choose j : ℝ) * X ^ j * (1 - X) ^ (m - j))]
      have hb := add_pow (X : Polynomial ℝ) (1 - X) m
      have h1 : (X : Polynomial ℝ) + (1 - X) = 1 := by ring
      rw [h1, one_pow] at hb
      conv_rhs => rw [hb]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← map_natCast C (m.choose j)]
      ring
    rw [hone, mul_one]

private lemma quad_natDegree {r : ℝ} (hr : r ≠ 0) :
    (C r * X * (1 - X)).natDegree = 2 := by
  have heq : C r * X * (1 - X) = C (-r) * X ^ 2 + C r * X := by
    rw [map_neg]
    ring
  rw [heq]
  have hd1 : (C (-r) * X ^ 2).natDegree = 2 := by
    rw [natDegree_C_mul_X_pow 2 (-r) (neg_ne_zero.mpr hr)]
  have hd2 : (C r * X).natDegree < 2 := by
    rw [← pow_one (X : Polynomial ℝ), natDegree_C_mul_X_pow 1 r hr]
    norm_num
  rw [natDegree_add_eq_left_of_natDegree_lt (by rw [hd1]; exact hd2), hd1]

end OMA.P448538

open OMA.S_mo_448538 OMA.P448538 Polynomial in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_448538.main) := by
  rintro ⟨B, hB⟩
  let M : ℕ := B 2 + 1
  have hM : 1 ≤ M := Nat.succ_le_succ (Nat.zero_le _)
  let r : ℝ := 4 - 1 / (M : ℝ)
  have hr_ge : 3 ≤ r := by
    have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
    have hinv : 1 / (M : ℝ) ≤ 1 := div_le_one_of_le₀ hM1 (by positivity)
    linarith
  have hr_lt : r < 4 := by
    have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
    have hinv : 0 < 1 / (M : ℝ) := one_div_pos.mpr hMpos
    linarith
  let p : Polynomial ℝ := C r * X * (1 - X)
  have hp_deg : p.natDegree = 2 := quad_natDegree (by linarith)
  have hp_icc : ∀ x ∈ Set.Icc (0 : ℝ) 1, p.eval x ∈ Set.Icc (0 : ℝ) 1 := by
    rintro x ⟨hx0, hx1⟩
    simp only [p, eval_mul, eval_C, eval_X, eval_sub, eval_one, Set.mem_Icc]
    have hprod_nonneg : 0 ≤ x * (1 - x) := mul_nonneg hx0 (sub_nonneg.mpr hx1)
    have hprod_le : x * (1 - x) ≤ 1 / 4 := by
      have hsq : 0 ≤ (x - 1 / 2) ^ 2 := sq_nonneg _
      linarith
    constructor
    · nlinarith
    · nlinarith
  have hp_ioo : ∀ x ∈ Set.Ioo (0 : ℝ) 1, p.eval x ∈ Set.Ioo (0 : ℝ) 1 := by
    rintro x ⟨hx0, hx1⟩
    simp only [p, eval_mul, eval_C, eval_X, eval_sub, eval_one, Set.mem_Ioo]
    have hprod_pos : 0 < x * (1 - x) := mul_pos hx0 (sub_pos.mpr hx1)
    have hprod_le : x * (1 - x) ≤ 1 / 4 := by
      have hsq : 0 ≤ (x - 1 / 2) ^ 2 := sq_nonneg _
      linarith
    constructor
    · nlinarith
    · nlinarith
  obtain ⟨n, hnB, b, hb, hbp⟩ := hB p hp_icc hp_ioo
  rw [hp_deg] at hnB
  by_cases hn2 : n < 2
  · have hdeg_le : p.natDegree ≤ n := by
      rw [hbp]
      refine (natDegree_sum_le _ _).trans (Finset.sup_le fun k _ => ?_)
      refine (natDegree_mul_le).trans ?_
      have h1 : (C (b k * (n.choose k.val : ℝ)) * X ^ k.val).natDegree ≤ k.val :=
        (natDegree_C_mul_X_pow_le _ _).trans (le_refl _)
      have h2 : ((1 - X : Polynomial ℝ) ^ (n - k.val)).natDegree ≤ n - k.val := by
        refine (natDegree_pow_le).trans ?_
        have hdeg1X : (1 - X : Polynomial ℝ).natDegree ≤ 1 := by
          refine (natDegree_sub_le _ _).trans ?_
          simp
        exact le_trans (Nat.mul_le_mul_left _ hdeg1X) (by simp)
      have hk_le : k.val ≤ n := Nat.lt_succ_iff.mp k.isLt
      omega
    omega
  · push Not at hn2
    have hdiff : ∑ k : Fin (n + 1),
        C ((b k - r * (k.val * (n - k.val) : ℝ) / (n * (n - 1) : ℝ)) * (n.choose k.val : ℝ)) *
          X ^ k.val * (1 - X) ^ (n - k.val) = 0 := by
      have h2 := bernstein_quad n hn2 r
      calc
        ∑ k : Fin (n + 1),
            C ((b k - r * (k.val * (n - k.val) : ℝ) / (n * (n - 1) : ℝ)) *
                (n.choose k.val : ℝ)) *
              X ^ k.val * (1 - X) ^ (n - k.val)
          = (∑ k : Fin (n + 1), C (b k * (n.choose k.val : ℝ)) * X ^ k.val *
              (1 - X) ^ (n - k.val)) -
            (∑ k : Fin (n + 1),
              C (r * (k.val * (n - k.val) : ℝ) / (n * (n - 1) : ℝ) * (n.choose k.val : ℝ)) *
                X ^ k.val * (1 - X) ^ (n - k.val)) := by
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun k _ => ?_
            simp only [sub_mul, map_sub]
        _ = p - p := by rw [← hbp, h2]
        _ = 0 := sub_self p
    have hzero := bernstein_lin_indep n _ hdiff
    let k0 : Fin (n + 1) := ⟨n / 2, by omega⟩
    have hk0_eq : b k0 = r * (k0.val * (n - k0.val) : ℝ) / (n * (n - 1) : ℝ) := by
      have hz := hzero k0
      have hch : (n.choose k0.val : ℝ) ≠ 0 := by
        exact_mod_cast (Nat.choose_pos (by omega : k0.val ≤ n)).ne'
      have hsub : b k0 - r * (k0.val * (n - k0.val) : ℝ) / (n * (n - 1) : ℝ) = 0 :=
        (mul_eq_zero.mp hz).resolve_right hch
      linarith
    have hb_le : b k0 ≤ 1 := (hb k0).2
    rw [hk0_eq] at hb_le
    have hden_pos : (0 : ℝ) < (n : ℝ) * ((n : ℝ) - 1) := by
      have hn_real : (2 : ℝ) ≤ n := by exact_mod_cast hn2
      nlinarith
    have hprod_bound : r * ((k0.val : ℝ) * ((n : ℝ) - k0.val)) ≤ (n : ℝ) * ((n : ℝ) - 1) := by
      simpa [mul_assoc] using (div_le_one hden_pos).mp hb_le
    have h4prod : (n : ℝ) ^ 2 - 1 ≤ 4 * ((k0.val : ℝ) * ((n : ℝ) - k0.val)) := by
      have h4nat : n * n - 1 ≤ 4 * (k0.val * (n - k0.val)) := by
        rcases Nat.even_or_odd' n with ⟨q, rfl | rfl⟩
        · have hdiv : (2 * q) / 2 = q := by omega
          have hsub : 2 * q - q = q := by omega
          have hsq : (2 * q) * (2 * q) = 4 * (q * q) := by ring
          change (2 * q) * (2 * q) - 1 ≤ 4 * (((2 * q) / 2) * (2 * q - (2 * q) / 2))
          rw [hdiv, hsub, hsq]
          omega
        · have hdiv : (2 * q + 1) / 2 = q := by omega
          have hsub : 2 * q + 1 - q = q + 1 := by omega
          have hsq : (2 * q + 1) * (2 * q + 1) = 4 * (q * (q + 1)) + 1 := by ring
          change (2 * q + 1) * (2 * q + 1) - 1 ≤
            4 * (((2 * q + 1) / 2) * (2 * q + 1 - (2 * q + 1) / 2))
          rw [hdiv, hsub, hsq]
          omega
      have h1le : 1 ≤ n * n := by nlinarith
      have hcast1 : ((n * n - 1 : ℕ) : ℝ) = (n : ℝ) ^ 2 - 1 := by
        rw [Nat.cast_sub h1le]; push_cast; ring
      have hcast2 : ((4 * (k0.val * (n - k0.val)) : ℕ) : ℝ) =
          4 * ((k0.val : ℝ) * ((n : ℝ) - k0.val)) := by
        push_cast
        rw [Nat.cast_sub (by omega : k0.val ≤ n)]
      rw [← hcast1, ← hcast2]
      exact_mod_cast h4nat
    have hM_lt : (n : ℝ) + 1 ≤ M := by exact_mod_cast (by omega : n + 1 ≤ M)
    have hM_pos : (0 : ℝ) < M := by exact_mod_cast hM
    have hn_real : (2 : ℝ) ≤ n := by exact_mod_cast hn2
    have h4prod' : ((n : ℝ) ^ 2 - 1) / 4 ≤ (k0.val : ℝ) * ((n : ℝ) - k0.val) := by
      linarith
    have hfinal : r * (((n : ℝ) ^ 2 - 1) / 4) ≤ r * ((k0.val : ℝ) * ((n : ℝ) - k0.val)) :=
      mul_le_mul_of_nonneg_left h4prod' (by linarith)
    have hcomb : (4 - 1 / (M : ℝ)) * (((n : ℝ) ^ 2 - 1) / 4) ≤ (n : ℝ) * ((n : ℝ) - 1) := by
      linarith
    have hclear : (4 * (M : ℝ) - 1) * ((n : ℝ) ^ 2 - 1) ≤
        4 * (M : ℝ) * (n : ℝ) * ((n : ℝ) - 1) := by
      have h := mul_le_mul_of_nonneg_left hcomb (by positivity : (0 : ℝ) ≤ 4 * M)
      have hl : 4 * (M : ℝ) * ((4 - 1 / (M : ℝ)) * (((n : ℝ) ^ 2 - 1) / 4)) =
          (4 * (M : ℝ) - 1) * ((n : ℝ) ^ 2 - 1) := by
        field_simp
      linarith
    have hpos : 0 < ((n : ℝ) - 1) * (4 * (M : ℝ) - ((n : ℝ) + 1)) := by nlinarith
    linarith [show ((n : ℝ) - 1) * (4 * (M : ℝ) - ((n : ℝ) + 1)) =
      (4 * (M : ℝ) - 1) * ((n : ℝ) ^ 2 - 1) - 4 * (M : ℝ) * (n : ℝ) * ((n : ℝ) - 1) by ring]
