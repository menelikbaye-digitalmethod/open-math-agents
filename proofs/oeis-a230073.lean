import OMAStatements.S_oeis_a230073

/-!
Proof of `OMA.S_oeis_a230073.main`: for every `k ≥ 1`, letting `M = 2 ^ k`, the minimal polynomial
over `ℚ` of `sqLhat (2 * M) = (chordSum (2 * M) / (2 * M)) ^ 2` is
`∑ m ∈ Finset.range (M + 1), C ((-1 : ℚ) ^ m * ((2 * M).choose (2 * m) : ℚ)) * X ^ m`.
-/

namespace OEISA230073Proof

open OMA.S_oeis_a230073
open Polynomial

/-- Candidate minimal polynomial `P_M(X) = ∑_{m=0}^M (-1)^m C(2M, 2m) X^m`. -/
noncomputable def polyP (M : ℕ) : ℚ[X] :=
  ∑ m ∈ Finset.range (M + 1), C ((-1 : ℚ) ^ m * ((2 * M).choose (2 * m) : ℚ)) * X ^ m

/-- Homogenized Mobius transform `(2 - X)^m * R((2 + X) / (2 - X))`. -/
noncomputable def mob (R : ℚ[X]) (m : ℕ) : ℚ[X] :=
  ∑ j ∈ Finset.range (m + 1), C (R.coeff j) * (C 2 + X) ^ j * (C 2 - X) ^ (m - j)

/-- Iterated quadratic sequence `f_0 = X`, `f_{n+1} = f_n^2 - 2` in `ℤ[X]`. -/
noncomputable def eisenF : ℕ → ℤ[X]
  | 0 => X
  | n + 1 => eisenF n ^ 2 - C 2

section PolyPBasic

lemma polyP_coeff (M j : ℕ) :
    (polyP M).coeff j =
      if j ≤ M then (-1 : ℚ) ^ j * ((2 * M).choose (2 * j) : ℚ) else 0 := by
  simp only [polyP, finsetSum_coeff, coeff_C_mul_X_pow]
  by_cases hj : j ≤ M
  · rw [if_pos hj, Finset.sum_eq_single j]
    · simp
    · intro m _ hmj
      rw [if_neg hmj.symm]
    · intro hjn
      exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)) hjn
  · rw [if_neg hj]
    refine Finset.sum_eq_zero fun m hm => ?_
    have hne : j ≠ m := fun h => hj (h ▸ Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))
    rw [if_neg hne]

lemma polyP_natDegree (M : ℕ) (hM : Even M) : (polyP M).natDegree = M := by
  apply le_antisymm
  · refine natDegree_le_iff_coeff_eq_zero.mpr fun j hj => ?_
    rw [polyP_coeff, if_neg (not_le.mpr hj)]
  · refine le_natDegree_of_ne_zero ?_
    rw [polyP_coeff, if_pos le_rfl, hM.neg_one_pow, one_mul, Nat.choose_self]
    simp

lemma polyP_monic (M : ℕ) (hM : Even M) : (polyP M).Monic := by
  rw [Monic, leadingCoeff, polyP_natDegree M hM, polyP_coeff, if_pos le_rfl,
    hM.neg_one_pow, one_mul, Nat.choose_self]
  norm_num

lemma polyP_eval_neg_one (M : ℕ) : (polyP M).eval (-1) ≠ 0 := by
  simp only [polyP, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
  have hpos : (1 : ℚ) ≤
      ∑ m ∈ Finset.range (M + 1),
        (-1 : ℚ) ^ m * ((2 * M).choose (2 * m) : ℚ) * (-1 : ℚ) ^ m := by
    have h0 : (0 : ℕ) ∈ Finset.range (M + 1) := Finset.mem_range.mpr (Nat.succ_pos M)
    have hle := Finset.single_le_sum (f := fun m =>
        (-1 : ℚ) ^ m * ((2 * M).choose (2 * m) : ℚ) * (-1 : ℚ) ^ m)
      (fun m _ => by
        calc (0 : ℚ) ≤ ((2 * M).choose (2 * m) : ℚ) := Nat.cast_nonneg _
          _ = (-1 : ℚ) ^ m * ((2 * M).choose (2 * m) : ℚ) * (-1 : ℚ) ^ m := by
                rw [mul_right_comm, ← mul_pow]; norm_num) h0
    simpa using hle
  linarith

end PolyPBasic

section ChordSumEval

lemma sum_range_lt_reindex (n : ℕ) (f : ℕ → ℝ) :
    (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, if i < j then f (j - i) else 0) =
      ∑ d ∈ Finset.Ico 1 n, ((n - d : ℕ) : ℝ) * f d := by
  have hstep : ∀ i ∈ Finset.range n,
      (∑ j ∈ Finset.range n, if i < j then f (j - i) else 0) =
        ∑ d ∈ Finset.Ico 1 n, if i + d < n then f d else 0 := by
    intro i hi
    have hi_lt : i < n := Finset.mem_range.mp hi
    rw [← Finset.sum_filter, ← Finset.sum_filter]
    refine Finset.sum_nbij' (fun j => j - i) (fun d => i + d) ?_ ?_ ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico] at hj ⊢
      omega
    · intro d hd
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico] at hd ⊢
      omega
    · intro j hj
      simp only [Finset.mem_filter] at hj
      omega
    · intro d _
      omega
    · intro j _
      rfl
  rw [Finset.sum_congr rfl hstep, Finset.sum_comm]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hd_le : d ≤ n := (Finset.mem_Ico.mp hd).2.le
  rw [← Finset.sum_filter]
  have hfilt : (Finset.range n).filter (fun i => i + d < n) = Finset.range (n - d) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [hfilt, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

lemma chordSum_div_eq_sum_sin {n : ℕ} (hn : 1 ≤ n) :
    chordSum n / n = ∑ d ∈ Finset.Ico 1 n, Real.sin (Real.pi * d / n) := by
  have hcast_eq : chordSum n =
      ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
        if i < j then 2 * Real.sin (Real.pi * ((j - i : ℕ) : ℝ) / n) else 0 := by
    rw [chordSum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    split_ifs with hij
    · rw [Nat.cast_sub hij.le]
    · rfl
  have h1 : chordSum n =
      ∑ d ∈ Finset.Ico 1 n, ((n - d : ℕ) : ℝ) * (2 * Real.sin (Real.pi * d / n)) :=
    hcast_eq.trans (sum_range_lt_reindex n (fun d => 2 * Real.sin (Real.pi * d / n)))
  have h2 : chordSum n =
      ∑ d ∈ Finset.Ico 1 n, (d : ℝ) * (2 * Real.sin (Real.pi * d / n)) := by
    rw [h1]
    refine Finset.sum_nbij' (fun d => n - d) (fun d => n - d) ?_ ?_ ?_ ?_ ?_
    · intro d hd
      simp only [Finset.mem_Ico] at hd ⊢
      omega
    · intro d hd
      simp only [Finset.mem_Ico] at hd ⊢
      omega
    · intro d hd
      simp only [Finset.mem_Ico] at hd
      omega
    · intro d hd
      simp only [Finset.mem_Ico] at hd
      omega
    · intro d hd
      have hdn : d ≤ n := (Finset.mem_Ico.mp hd).2.le
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hsub2 : Real.pi * ((n - d : ℕ) : ℝ) / n = Real.pi - Real.pi * d / n := by
        rw [Nat.cast_sub hdn]
        field_simp
      rw [hsub2, Real.sin_pi_sub]
  have hdouble : 2 * chordSum n =
      ∑ d ∈ Finset.Ico 1 n, (2 * (n : ℝ)) * Real.sin (Real.pi * d / n) := by
    calc 2 * chordSum n = chordSum n + chordSum n := two_mul _
      _ = ∑ d ∈ Finset.Ico 1 n,
            (((n - d : ℕ) : ℝ) * (2 * Real.sin (Real.pi * d / n)) +
              (d : ℝ) * (2 * Real.sin (Real.pi * d / n))) := by
            conv_lhs => lhs; rw [h1]
            conv_lhs => rhs; rw [h2]
            rw [← Finset.sum_add_distrib]
      _ = ∑ d ∈ Finset.Ico 1 n, (2 * (n : ℝ)) * Real.sin (Real.pi * d / n) := by
            refine Finset.sum_congr rfl fun d hd => ?_
            have hdn : d ≤ n := (Finset.mem_Ico.mp hd).2.le
            rw [Nat.cast_sub hdn]
            ring
  rw [← Finset.mul_sum] at hdouble
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp
  linarith

lemma chordSum_div_eq_cot {n : ℕ} (hn : 1 ≤ n) :
    chordSum n / n = Real.cos (Real.pi / (2 * n)) / Real.sin (Real.pi / (2 * n)) := by
  rw [chordSum_div_eq_sum_sin hn]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hθ_pos : 0 < Real.pi / (2 * (n : ℝ)) := by positivity
  have hθ_lt : Real.pi / (2 * (n : ℝ)) < Real.pi := by
    have h1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
    rw [div_lt_iff₀ (by positivity)]
    nlinarith [Real.pi_pos]
  have hsin_pos : 0 < Real.sin (Real.pi / (2 * (n : ℝ))) :=
    Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt
  have hsin_ne : Real.sin (Real.pi / (2 * (n : ℝ))) ≠ 0 := hsin_pos.ne'
  let g : ℕ → ℝ := fun k => Real.cos (Real.pi * (2 * (k : ℝ) + 1) / (2 * n))
  have hterm : ∀ k ∈ Finset.range (n - 1),
      2 * Real.sin (Real.pi / (2 * n)) * Real.sin (Real.pi * ((k + 1 : ℕ) : ℝ) / n) =
        g k - g (k + 1) := by
    intro k _
    have hmul := Real.two_mul_sin_mul_sin (Real.pi * ((k + 1 : ℕ) : ℝ) / n) (Real.pi / (2 * n))
    rw [mul_right_comm]
    have hx1 : Real.pi * ((k + 1 : ℕ) : ℝ) / n - Real.pi / (2 * n) =
        Real.pi * (2 * (k : ℝ) + 1) / (2 * n) := by
      push_cast
      field_simp
      ring
    have hx2 : Real.pi * ((k + 1 : ℕ) : ℝ) / n + Real.pi / (2 * n) =
        Real.pi * (2 * ((k + 1 : ℕ) : ℝ) + 1) / (2 * n) := by
      push_cast
      field_simp
    dsimp only [g]
    rw [← hx1, ← hx2]
    linarith
  have hico : (∑ d ∈ Finset.Ico 1 n, Real.sin (Real.pi * d / n)) =
      ∑ k ∈ Finset.range (n - 1), Real.sin (Real.pi * ((k + 1 : ℕ) : ℝ) / n) := by
    rw [Finset.sum_Ico_eq_sum_range]
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 2
    rw [Nat.add_comm 1 k]
  have htele : 2 * Real.sin (Real.pi / (2 * n)) *
      ∑ d ∈ Finset.Ico 1 n, Real.sin (Real.pi * d / n) = 2 * Real.cos (Real.pi / (2 * n)) := by
    rw [hico, Finset.mul_sum, Finset.sum_congr rfl hterm, Finset.sum_range_sub' g (n - 1)]
    have hg0 : g 0 = Real.cos (Real.pi / (2 * n)) := by
      dsimp only [g]
      congr 1
      field_simp
      norm_num
    have hgn : g (n - 1) = -Real.cos (Real.pi / (2 * n)) := by
      dsimp only [g]
      have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
        rw [Nat.cast_sub hn, Nat.cast_one]
      rw [hcast]
      have hpi : Real.pi * (2 * ((n : ℝ) - 1) + 1) / (2 * n) =
          Real.pi - Real.pi / (2 * n) := by
        field_simp
        ring
      rw [hpi, Real.cos_pi_sub]
    rw [hg0, hgn]
    ring
  rw [eq_div_iff hsin_ne, mul_comm]
  linarith [htele]

lemma sum_range_even_add_odd {α : Type*} [AddCommMonoid α] (N : ℕ) (f : ℕ → α) :
    (∑ j ∈ Finset.range (2 * N + 1), f j) =
      (∑ m ∈ Finset.range (N + 1), f (2 * m)) + ∑ m ∈ Finset.range N, f (2 * m + 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
      have h1 : 2 * (N + 1) + 1 = (2 * N + 1) + 2 := by omega
      rw [h1, Finset.sum_range_succ, Finset.sum_range_succ, ih]
      rw [Finset.sum_range_succ (fun m => f (2 * m)) (N + 1),
        Finset.sum_range_succ (fun m => f (2 * m + 1)) N]
      have he1 : 2 * N + 1 + 1 = 2 * (N + 1) := by omega
      rw [he1]
      ac_rfl

lemma neg_one_pow_sub_eq {M m : ℕ} (hM : Even M) (hm : m ≤ M) :
    (-1 : ℝ) ^ (M - m) = (-1 : ℝ) ^ m := by
  have h1 : (-1 : ℝ) ^ (M - m) * (-1 : ℝ) ^ m = 1 := by
    rw [← pow_add, Nat.sub_add_cancel hm, hM.neg_one_pow]
  have h2 : (-1 : ℝ) ^ m * (-1 : ℝ) ^ m = 1 := by
    rw [← mul_pow]; norm_num
  have hne : (-1 : ℝ) ^ m ≠ 0 := pow_ne_zero m (by norm_num)
  exact mul_right_cancel₀ hne (h1.trans h2.symm)

lemma real_mul_I_re (r : ℝ) : ((r : ℂ) * Complex.I).re = 0 := by
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  ring

lemma polyP_aeval_sqLhat {k : ℕ} (hk : 1 ≤ k) :
    aeval (sqLhat (2 * 2 ^ k)) (polyP (2 ^ k)) = 0 := by
  let M : ℕ := 2 ^ k
  have hM_even : Even M := even_two.pow_of_ne_zero (by omega)
  have hM_ge2 : 2 ≤ M := by
    calc 2 = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  have hn_ge1 : 1 ≤ 2 * M := by omega
  let θ : ℝ := Real.pi / (4 * M)
  have hθ_eq : Real.pi / (2 * ((2 * M : ℕ) : ℝ)) = θ := by
    dsimp only [θ]; push_cast; ring
  have hcot : chordSum (2 * M) / ((2 * M : ℕ) : ℝ) = Real.cos θ / Real.sin θ := by
    rw [chordSum_div_eq_cot hn_ge1, hθ_eq]
  have hsq : sqLhat (2 * M) = (Real.cos θ / Real.sin θ) ^ 2 := by
    rw [sqLhat, hcot]
  let x : ℝ := Real.cos θ / Real.sin θ
  have hθ_pos : 0 < θ := by positivity
  have hθ_lt : θ < Real.pi := by
    have hM2 : (2 : ℝ) ≤ M := Nat.cast_le.mpr hM_ge2
    dsimp only [θ]
    rw [div_lt_iff₀ (by positivity)]
    nlinarith [Real.pi_pos]
  have hsin_ne : Real.sin θ ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt).ne'
  let z : ℂ := (x : ℂ) + Complex.I
  have hz_eq : z = Complex.exp ((θ : ℂ) * Complex.I) / (Real.sin θ : ℂ) := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    dsimp only [z, x]
    have hsinC : (Real.sin θ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsin_ne
    rw [Complex.ofReal_div]
    field_simp
  have hz_pow : z ^ (2 * M) = Complex.I / ((Real.sin θ : ℂ) ^ (2 * M)) := by
    rw [hz_eq, div_pow, ← Complex.exp_nat_mul]
    have hmul : ((2 * M : ℕ) : ℂ) * ((θ : ℂ) * Complex.I) = ((Real.pi / 2 : ℝ) : ℂ) * Complex.I := by
      dsimp only [θ]
      push_cast
      have hM0 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp
      ring
    rw [hmul, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_pi_div_two, Real.sin_pi_div_two]
    simp
  have hre_zero : (z ^ (2 * M)).re = 0 := by
    rw [hz_pow]
    have hr : (Real.sin θ : ℂ) ^ (2 * M) = ((Real.sin θ ^ (2 * M) : ℝ) : ℂ) := by push_cast; rfl
    rw [hr, Complex.div_ofReal_re]
    simp
  have hz_bin : z ^ (2 * M) =
      ∑ j ∈ Finset.range (2 * M + 1),
        ((2 * M).choose j : ℂ) * (x : ℂ) ^ j * Complex.I ^ (2 * M - j) := by
    dsimp only [z]
    rw [add_pow]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have hre_sum : (z ^ (2 * M)).re =
      ∑ m ∈ Finset.range (M + 1),
        ((2 * M).choose (2 * m) : ℝ) * (x ^ 2) ^ m * (-1 : ℝ) ^ (M - m) := by
    rw [hz_bin, Complex.re_sum, sum_range_even_add_odd M]
    have hodd : (∑ m ∈ Finset.range M,
        (((2 * M).choose (2 * m + 1) : ℂ) * (x : ℂ) ^ (2 * m + 1) *
          Complex.I ^ (2 * M - (2 * m + 1))).re) = 0 := by
      refine Finset.sum_eq_zero fun m hm => ?_
      have hm_lt : m < M := Finset.mem_range.mp hm
      have hexp : 2 * M - (2 * m + 1) = 2 * (M - m - 1) + 1 := by omega
      rw [hexp, pow_add (Complex.I), pow_one, pow_mul (Complex.I) 2, Complex.I_sq]
      have hreal : ((2 * M).choose (2 * m + 1) : ℂ) * (x : ℂ) ^ (2 * m + 1) * (-1 : ℂ) ^ (M - m - 1) =
          ((((2 * M).choose (2 * m + 1) : ℝ) * x ^ (2 * m + 1) * (-1 : ℝ) ^ (M - m - 1) : ℝ) : ℂ) := by
        push_cast; rfl
      rw [← mul_assoc, hreal]
      exact real_mul_I_re _
    rw [hodd, add_zero]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm_le : m ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    have hexp : 2 * M - 2 * m = 2 * (M - m) := by omega
    rw [hexp, pow_mul (Complex.I) 2 (M - m), Complex.I_sq, pow_mul (x : ℂ) 2 m]
    have hreal : ((2 * M).choose (2 * m) : ℂ) * ((x : ℂ) ^ 2) ^ m * (-1 : ℂ) ^ (M - m) =
        ((((2 * M).choose (2 * m) : ℝ) * (x ^ 2) ^ m * (-1 : ℝ) ^ (M - m) : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hreal, Complex.ofReal_re]
  rw [hre_zero] at hre_sum
  rw [aeval_def, polyP, eval₂_finsetSum]
  calc ∑ m ∈ Finset.range (M + 1),
        eval₂ (algebraMap ℚ ℝ) (sqLhat (2 * M))
          (C ((-1 : ℚ) ^ m * ((2 * M).choose (2 * m) : ℚ)) * X ^ m)
      = ∑ m ∈ Finset.range (M + 1),
          ((2 * M).choose (2 * m) : ℝ) * (x ^ 2) ^ m * (-1 : ℝ) ^ (M - m) := by
        refine Finset.sum_congr rfl fun m hm => ?_
        have hm_le : m ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
        simp only [eval₂_mul, eval₂_C, eval₂_X_pow, eq_ratCast, Rat.cast_mul,
          Rat.cast_pow, Rat.cast_neg, Rat.cast_one, Rat.cast_natCast]
        rw [hsq, neg_one_pow_sub_eq hM_even hm_le]
        dsimp only [x]
        ring
    _ = 0 := hre_sum.symm

end ChordSumEval

section EisensteinIrred

lemma eisenF_monic_and_natDegree (k : ℕ) :
    (eisenF k).Monic ∧ (eisenF k).natDegree = 2 ^ k := by
  induction k with
  | zero => exact ⟨monic_X, natDegree_X⟩
  | succ k ih =>
      have hsq_monic : (eisenF k ^ 2).Monic := ih.1.pow 2
      have hsq_deg : (eisenF k ^ 2).natDegree = 2 ^ (k + 1) := by
        rw [ih.1.natDegree_pow, ih.2]
        ring
      have hC_deg : (C (2 : ℤ)).natDegree < (eisenF k ^ 2).natDegree := by
        rw [natDegree_C, hsq_deg]
        exact Nat.pow_pos (by norm_num)
      have hdeg_lt : (C (2 : ℤ)).degree < (eisenF k ^ 2).degree := by
        have hne : eisenF k ^ 2 ≠ 0 := hsq_monic.ne_zero
        rw [degree_eq_natDegree hne]
        calc (C (2 : ℤ)).degree ≤ 0 := degree_C_le
          _ < ((eisenF k ^ 2).natDegree : WithBot ℕ) := by
                exact_mod_cast (by omega : 0 < (eisenF k ^ 2).natDegree)
      refine ⟨?_, ?_⟩
      · rw [eisenF, Monic, leadingCoeff_sub_of_degree_lt hdeg_lt]
        exact hsq_monic
      · rw [eisenF, natDegree_sub_eq_left_of_natDegree_lt hC_deg, hsq_deg]

lemma eisenF_monic (k : ℕ) : (eisenF k).Monic :=
  (eisenF_monic_and_natDegree k).1

lemma eisenF_natDegree (k : ℕ) : (eisenF k).natDegree = 2 ^ k :=
  (eisenF_monic_and_natDegree k).2

lemma eisenF_eq_pow_add_two_mul (k : ℕ) (hk : 1 ≤ k) :
    ∃ g : ℤ[X], eisenF k = X ^ (2 ^ k) + C 2 * g := by
  induction k with
  | zero => omega
  | succ k ih =>
      by_cases hk0 : k = 0
      · subst hk0
        refine ⟨-1, ?_⟩
        simp only [eisenF, mul_neg, mul_one]
        ring
      · obtain ⟨g, hg⟩ := ih (Nat.pos_of_ne_zero hk0)
        refine ⟨2 * g ^ 2 + 2 * X ^ (2 ^ k) * g - 1, ?_⟩
        rw [eisenF, hg]
        conv_rhs => rw [pow_succ, pow_mul]
        simp only [map_ofNat]
        ring

lemma eisenF_coeff_even (k : ℕ) (hk : 1 ≤ k) :
    ∀ j < 2 ^ k, (2 : ℤ) ∣ (eisenF k).coeff j := by
  intro j hj
  obtain ⟨g, hg⟩ := eisenF_eq_pow_add_two_mul k hk
  rw [hg, coeff_add, coeff_X_pow, if_neg hj.ne, zero_add, coeff_C_mul]
  exact dvd_mul_right 2 _

lemma eisenF_coeff_zero (k : ℕ) (hk : 1 ≤ k) :
    (eisenF k).coeff 0 = -2 ∨ (eisenF k).coeff 0 = 2 := by
  induction k with
  | zero => omega
  | succ k ih =>
      by_cases hk0 : k = 0
      · subst hk0
        left
        simp [eisenF]
      · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
        right
        rw [eisenF, coeff_sub, coeff_zero_eq_eval_zero, eval_pow, ← coeff_zero_eq_eval_zero,
          coeff_C_zero]
        rcases ih hk1 with h | h <;> rw [h] <;> norm_num

lemma eisenF_irreducible (k : ℕ) (hk : 1 ≤ k) : Irreducible (eisenF k) := by
  let P : Ideal ℤ := Ideal.span {(2 : ℤ)}
  have hP_prime : P.IsPrime :=
    (Ideal.span_singleton_prime (by norm_num : (2 : ℤ) ≠ 0)).mpr
      (Int.prime_iff_natAbs_prime.mpr (by decide))
  refine irreducible_of_eisenstein_criterion hP_prime ?_ ?_ ?_ ?_ (eisenF_monic k).isPrimitive
  · rw [(eisenF_monic k).leadingCoeff, Ideal.mem_span_singleton]
    norm_num
  · intro j hj
    have hdeg : (eisenF k).degree = ((2 ^ k : ℕ) : WithBot ℕ) := by
      rw [degree_eq_natDegree (eisenF_monic k).ne_zero, eisenF_natDegree k]
    rw [hdeg, Nat.cast_lt] at hj
    exact Ideal.mem_span_singleton.mpr (eisenF_coeff_even k hk j hj)
  · rw [degree_eq_natDegree (eisenF_monic k).ne_zero, eisenF_natDegree k]
    exact_mod_cast Nat.pow_pos (by norm_num : 0 < 2)
  · have hP2 : P ^ 2 = Ideal.span {(4 : ℤ)} := by
      dsimp only [P]
      rw [Ideal.span_singleton_pow]
      norm_num
    rw [hP2, Ideal.mem_span_singleton]
    rcases eisenF_coeff_zero k hk with h | h <;> rw [h] <;> norm_num

end EisensteinIrred

section MobiusRelation

lemma eisenF_eval_two_cos (k : ℕ) (θ : ℝ) :
    ((eisenF k).map (Int.castRingHom ℝ)).eval (2 * Real.cos θ) =
      2 * Real.cos ((2 ^ k : ℕ) * θ) := by
  induction k with
  | zero => simp [eisenF]
  | succ k ih =>
      rw [eisenF, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_C,
        eval_sub, eval_pow, eval_C, ih]
      have hpow : ((2 ^ (k + 1) : ℕ) : ℝ) * θ = 2 * (((2 ^ k : ℕ) : ℝ) * θ) := by
        push_cast; ring
      rw [hpow, Real.cos_two_mul]
      simp only [eq_intCast, Int.cast_ofNat]
      ring

lemma mob_eval_two_cos_two_mul {k : ℕ} (hk : 1 ≤ k) (θ : ℝ) :
    ((mob (polyP (2 ^ k)) (2 ^ k)).map (algebraMap ℚ ℝ)).eval (2 * Real.cos (2 * θ)) =
      (2 : ℝ) ^ (2 * 2 ^ k - 1) * (2 * Real.cos ((2 ^ k : ℕ) * (2 * θ))) := by
  let M : ℕ := 2 ^ k
  have hM_ge2 : 2 ≤ M := by
    calc 2 = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  have h2p : 2 + 2 * Real.cos (2 * θ) = 4 * Real.cos θ ^ 2 := by
    rw [Real.cos_two_mul]; ring
  have h2m : 2 - 2 * Real.cos (2 * θ) = 4 * Real.sin θ ^ 2 := by
    rw [Real.cos_two_mul]
    linarith [Real.sin_sq_add_cos_sq θ]
  have hmob_lhs : ((mob (polyP M) M).map (algebraMap ℚ ℝ)).eval (2 * Real.cos (2 * θ)) =
      (4 : ℝ) ^ M * ∑ m ∈ Finset.range (M + 1),
        (-1 : ℝ) ^ m * ((2 * M).choose (2 * m) : ℝ) *
          Real.cos θ ^ (2 * m) * Real.sin θ ^ (2 * M - 2 * m) := by
    simp only [mob, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_add, Polynomial.map_sub, Polynomial.map_C, Polynomial.map_X,
      eval_finsetSum, eval_mul, eval_pow, eval_add, eval_sub, eval_C, eval_X,
      eq_ratCast, Rat.cast_ofNat]
    rw [h2p, h2m, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm_le : m ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    rw [polyP_coeff, if_pos hm_le]
    push_cast
    rw [mul_pow, mul_pow, ← pow_mul (Real.cos θ) 2 m, ← pow_mul (Real.sin θ) 2 (M - m)]
    have h4 : (4 : ℝ) ^ M = (4 : ℝ) ^ m * (4 : ℝ) ^ (M - m) := by
      rw [← pow_add, Nat.add_sub_of_le hm_le]
    have hexp : 2 * (M - m) = 2 * M - 2 * m := by omega
    rw [hexp, h4]
    ring
  let w : ℂ := (Real.sin θ : ℂ) + (Real.cos θ : ℂ) * Complex.I
  have hw_eq : w = Complex.I * Complex.exp (-(θ : ℂ) * Complex.I) := by
    rw [← Complex.ofReal_neg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_neg, Real.sin_neg]
    dsimp only [w]
    push_cast
    ring_nf
    rw [Complex.I_sq]
    ring
  have h4div : 4 ∣ 2 * M := by
    have hk1 : 1 ≤ k := hk
    have hpow : 2 ^ k = 2 * 2 ^ (k - 1) := by
      conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
    dsimp only [M]
    rw [hpow]
    exact ⟨2 ^ (k - 1), by ring⟩
  have hI_pow : (Complex.I : ℂ) ^ (2 * M) = 1 := by
    rcases h4div with ⟨q, hq⟩
    rw [hq, pow_mul]
    have hI4 : (Complex.I : ℂ) ^ 4 = 1 := by
      calc (Complex.I : ℂ) ^ 4 = (Complex.I ^ 2) ^ 2 := by ring
        _ = (-1 : ℂ) ^ 2 := by rw [Complex.I_sq]
        _ = 1 := by norm_num
    rw [hI4, one_pow]
  have hw_re1 : (w ^ (2 * M)).re = Real.cos ((M : ℕ) * (2 * θ)) := by
    rw [hw_eq, mul_pow, hI_pow, one_mul, ← Complex.exp_nat_mul]
    have hmul : ((2 * M : ℕ) : ℂ) * (-(θ : ℂ) * Complex.I) =
        ((-(((M : ℕ) : ℝ) * (2 * θ)) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [hmul, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    have hre : ((Real.cos (-(((M : ℕ) : ℝ) * (2 * θ))) : ℂ) +
        (Real.sin (-(((M : ℕ) : ℝ) * (2 * θ))) : ℂ) * Complex.I).re =
        Real.cos (-(((M : ℕ) : ℝ) * (2 * θ))) := by
      rw [Complex.add_re, Complex.ofReal_re, real_mul_I_re, add_zero]
    rw [hre, Real.cos_neg]
  have hw_bin : w ^ (2 * M) =
      ∑ j ∈ Finset.range (2 * M + 1),
        ((2 * M).choose j : ℂ) * ((Real.cos θ : ℂ) * Complex.I) ^ j * (Real.sin θ : ℂ) ^ (2 * M - j) := by
    dsimp only [w]
    rw [add_comm, add_pow]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have hw_re2 : (w ^ (2 * M)).re =
      ∑ m ∈ Finset.range (M + 1),
        (-1 : ℝ) ^ m * ((2 * M).choose (2 * m) : ℝ) *
          Real.cos θ ^ (2 * m) * Real.sin θ ^ (2 * M - 2 * m) := by
    rw [hw_bin, Complex.re_sum, sum_range_even_add_odd M]
    have hodd : (∑ m ∈ Finset.range M,
        (((2 * M).choose (2 * m + 1) : ℂ) * ((Real.cos θ : ℂ) * Complex.I) ^ (2 * m + 1) *
          (Real.sin θ : ℂ) ^ (2 * M - (2 * m + 1))).re) = 0 := by
      refine Finset.sum_eq_zero fun m _ => ?_
      rw [mul_pow, pow_succ (Complex.I) (2 * m), pow_mul (Complex.I) 2 m, Complex.I_sq]
      have hreal : ((2 * M).choose (2 * m + 1) : ℂ) *
          ((Real.cos θ : ℂ) ^ (2 * m + 1) * (-1 : ℂ) ^ m) *
          (Real.sin θ : ℂ) ^ (2 * M - (2 * m + 1)) =
          ((((2 * M).choose (2 * m + 1) : ℝ) *
            (Real.cos θ ^ (2 * m + 1) * (-1 : ℝ) ^ m) *
            Real.sin θ ^ (2 * M - (2 * m + 1)) : ℝ) : ℂ) := by
        push_cast; rfl
      calc (((2 * M).choose (2 * m + 1) : ℂ) *
              ((Real.cos θ : ℂ) ^ (2 * m + 1) * ((-1 : ℂ) ^ m * Complex.I)) *
              (Real.sin θ : ℂ) ^ (2 * M - (2 * m + 1))).re
          = (((((2 * M).choose (2 * m + 1) : ℂ) *
              ((Real.cos θ : ℂ) ^ (2 * m + 1) * (-1 : ℂ) ^ m) *
              (Real.sin θ : ℂ) ^ (2 * M - (2 * m + 1))) * Complex.I)).re := by
                congr 1; ring
        _ = 0 := by rw [hreal]; exact real_mul_I_re _
    rw [hodd, add_zero]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [mul_pow, pow_mul (Complex.I) 2 m, Complex.I_sq]
    have hreal : ((2 * M).choose (2 * m) : ℂ) * ((Real.cos θ : ℂ) ^ (2 * m) * (-1 : ℂ) ^ m) *
        (Real.sin θ : ℂ) ^ (2 * M - 2 * m) =
        ((-1 : ℝ) ^ m * ((2 * M).choose (2 * m) : ℝ) *
          Real.cos θ ^ (2 * m) * Real.sin θ ^ (2 * M - 2 * m) : ℝ) := by
      push_cast; ring
    rw [hreal, Complex.ofReal_re]
  rw [hmob_lhs, ← hw_re2, hw_re1]
  have hpow4 : (4 : ℝ) ^ M = (2 : ℝ) ^ (2 * M - 1) * 2 := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ 2 * M), pow_mul]
    norm_num
  rw [hpow4]
  ring

lemma mob_polyP_eq {k : ℕ} (hk : 1 ≤ k) :
    mob (polyP (2 ^ k)) (2 ^ k) =
      C ((2 : ℚ) ^ (2 * 2 ^ k - 1)) * (eisenF k).map (Int.castRingHom ℚ) := by
  have hreal : (mob (polyP (2 ^ k)) (2 ^ k)).map (algebraMap ℚ ℝ) =
      (C ((2 : ℚ) ^ (2 * 2 ^ k - 1)) * (eisenF k).map (Int.castRingHom ℚ)).map (algebraMap ℚ ℝ) := by
    refine eq_of_infinite_eval_eq _ _ ((Set.Ioo_infinite (by norm_num : (-2 : ℝ) < 2)).mono ?_)
    intro y hy
    have hy1 : -1 ≤ y / 2 := by linarith [hy.1]
    have hy2 : y / 2 ≤ 1 := by linarith [hy.2]
    let θ : ℝ := Real.arccos (y / 2) / 2
    have hcos : 2 * Real.cos (2 * θ) = y := by
      dsimp only [θ]
      rw [show 2 * (Real.arccos (y / 2) / 2) = Real.arccos (y / 2) by ring,
        Real.cos_arccos hy1 hy2]
      ring
    change ((mob (polyP (2 ^ k)) (2 ^ k)).map (algebraMap ℚ ℝ)).eval y =
      ((C ((2 : ℚ) ^ (2 * 2 ^ k - 1)) * (eisenF k).map (Int.castRingHom ℚ)).map
        (algebraMap ℚ ℝ)).eval y
    rw [← hcos, mob_eval_two_cos_two_mul hk θ]
    rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_map,
      show (algebraMap ℚ ℝ).comp (Int.castRingHom ℚ) = Int.castRingHom ℝ by
        ext x; simp,
      eval_mul, eval_C, eisenF_eval_two_cos k (2 * θ)]
    simp [eq_ratCast]
  exact Polynomial.map_injective _ (algebraMap ℚ ℝ).injective hreal

lemma mob_eval_div (R : ℚ[X]) {m : ℕ} (hm : R.natDegree ≤ m) {y : ℚ} (hy : y ≠ 2) :
    (mob R m).eval y = (2 - y) ^ m * R.eval ((2 + y) / (2 - y)) := by
  have hsub : 2 - y ≠ 0 := sub_ne_zero.mpr hy.symm
  have hR : R = ∑ j ∈ Finset.range (m + 1), C (R.coeff j) * X ^ j := by
    conv_lhs => rw [as_sum_range' R (m + 1) (Nat.lt_succ_of_le hm)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [C_mul_X_pow_eq_monomial]
  conv_rhs => rw [hR]
  simp only [mob, eval_finsetSum, eval_mul, eval_pow, eval_add, eval_sub, eval_C, eval_X]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj_le : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hexp : m = j + (m - j) := (Nat.add_sub_of_le hj_le).symm
  calc R.coeff j * (2 + y) ^ j * (2 - y) ^ (m - j)
      = (2 - y) ^ m * (R.coeff j * ((2 + y) / (2 - y)) ^ j) := by
          rw [div_pow]
          conv_rhs => rw [hexp, pow_add]
          field_simp

lemma mob_mul (A B : ℚ[X]) {m1 m2 : ℕ} (h1 : A.natDegree ≤ m1) (h2 : B.natDegree ≤ m2) :
    mob (A * B) (m1 + m2) = mob A m1 * mob B m2 := by
  refine eq_of_infinite_eval_eq _ _ ((Set.Ioo_infinite (by norm_num : (0 : ℚ) < 1)).mono ?_)
  intro y hy
  have hy2 : y ≠ 2 := by linarith [hy.2]
  have hAB : (A * B).natDegree ≤ m1 + m2 := le_trans natDegree_mul_le (Nat.add_le_add h1 h2)
  change (mob (A * B) (m1 + m2)).eval y = (mob A m1 * mob B m2).eval y
  rw [eval_mul, mob_eval_div (A * B) hAB hy2, mob_eval_div A h1 hy2, mob_eval_div B h2 hy2,
    eval_mul, pow_add]
  ring

lemma isUnit_of_dvd_polyP_of_isUnit_mob {M : ℕ} (R : ℚ[X]) (hR0 : R ≠ 0) (hdvd : R ∣ polyP M)
    (hunit : IsUnit (mob R R.natDegree)) : IsUnit R := by
  obtain ⟨c, _, hc⟩ := isUnit_iff.mp hunit
  have hc_eval : mob R R.natDegree = C c := hc.symm
  have hpow : C ((4 : ℚ) ^ R.natDegree) * R = C c * (X + 1) ^ R.natDegree := by
    refine eq_of_infinite_eval_eq _ _ ((Set.Ioi_infinite (0 : ℚ)).mono ?_)
    intro t ht
    have ht1 : t + 1 ≠ 0 := by linarith [Set.mem_Ioi.mp ht]
    let y : ℚ := (2 * t - 2) / (t + 1)
    have hy2 : y ≠ 2 := by
      intro hy
      dsimp only [y] at hy
      have : 2 * t - 2 = 2 * (t + 1) := (div_eq_iff ht1).mp hy
      linarith
    have h2py : (2 + y) / (2 - y) = t := by
      dsimp only [y]
      field_simp
      ring
    have h2my : 2 - y = 4 / (t + 1) := by
      dsimp only [y]
      field_simp
      ring
    have heval := mob_eval_div R le_rfl hy2
    rw [hc_eval, eval_C, h2py, h2my, div_pow] at heval
    simp only [Set.mem_ofPred_eq, eval_mul, eval_C, eval_pow, eval_add, eval_X, eval_one]
    have hpow_ne : (t + 1) ^ R.natDegree ≠ 0 := pow_ne_zero _ ht1
    calc (4 : ℚ) ^ R.natDegree * R.eval t
        = ((4 : ℚ) ^ R.natDegree / (t + 1) ^ R.natDegree * R.eval t) * (t + 1) ^ R.natDegree := by
            field_simp
      _ = c * (t + 1) ^ R.natDegree := by rw [← heval]
  by_cases hdeg : R.natDegree = 0
  · obtain ⟨r, hr⟩ := natDegree_eq_zero.mp hdeg
    rw [← hr] at hR0 ⊢
    exact isUnit_C.mpr (Ne.isUnit (fun hr0 => hR0 (by simp [hr0])))
  · exfalso
    have hev := congrArg (fun p : ℚ[X] => p.eval (-1)) hpow
    simp only [eval_mul, eval_C, eval_pow, eval_add, eval_X, eval_one] at hev
    rw [show (-1 : ℚ) + 1 = 0 by norm_num, zero_pow hdeg, mul_zero] at hev
    have h4 : (4 : ℚ) ^ R.natDegree ≠ 0 := pow_ne_zero _ (by norm_num)
    have hRneg1 : R.eval (-1) = 0 := (mul_eq_zero.mp hev).resolve_left h4
    rcases hdvd with ⟨S, hS⟩
    have hPneg1 : (polyP M).eval (-1) = 0 := by
      rw [hS, eval_mul, hRneg1, zero_mul]
    exact polyP_eval_neg_one M hPneg1

lemma polyP_irreducible {k : ℕ} (hk : 1 ≤ k) : Irreducible (polyP (2 ^ k)) := by
  let M : ℕ := 2 ^ k
  have hM_even : Even M := even_two.pow_of_ne_zero (by omega)
  have hM_pos : 0 < M := Nat.pow_pos (by norm_num)
  have hP_monic : (polyP M).Monic := polyP_monic M hM_even
  have hP_deg : (polyP M).natDegree = M := polyP_natDegree M hM_even
  have hQ_eq := mob_polyP_eq hk
  have hf_irred : Irreducible ((eisenF k).map (Int.castRingHom ℚ)) :=
    (IsPrimitive.Int.irreducible_iff_irreducible_map_cast (eisenF_monic k).isPrimitive).mp
      (eisenF_irreducible k hk)
  have hQ_irred : Irreducible (mob (polyP M) M) := by
    rw [hQ_eq]
    have hu : IsUnit (C ((2 : ℚ) ^ (2 * M - 1))) :=
      isUnit_C.mpr (Ne.isUnit (pow_ne_zero _ (by norm_num)))
    have hassoc : Associated ((eisenF k).map (Int.castRingHom ℚ))
        (C ((2 : ℚ) ^ (2 * M - 1)) * (eisenF k).map (Int.castRingHom ℚ)) :=
      ⟨hu.unit, by rw [hu.unit_spec, mul_comm]⟩
    exact (Associated.irreducible_iff hassoc).mp hf_irred
  refine ⟨?_, ?_⟩
  · intro hunit
    have hdeg0 := natDegree_eq_zero_of_isUnit hunit
    rw [hP_deg] at hdeg0
    omega
  · intro A B hAB
    have hA0 : A ≠ 0 := fun h => hP_monic.ne_zero (by rw [hAB, h, zero_mul])
    have hB0 : B ≠ 0 := fun h => hP_monic.ne_zero (by rw [hAB, h, mul_zero])
    have hdeg_sum : A.natDegree + B.natDegree = M := by
      rw [← natDegree_mul hA0 hB0, ← hAB, hP_deg]
    have hmob_mul : mob (polyP M) M = mob A A.natDegree * mob B B.natDegree := by
      conv_lhs => rw [hAB, ← hdeg_sum]
      exact mob_mul A B le_rfl le_rfl
    rcases hQ_irred.isUnit_or_isUnit hmob_mul with hA_mob | hB_mob
    · exact Or.inl (isUnit_of_dvd_polyP_of_isUnit_mob A hA0 ⟨B, hAB⟩ hA_mob)
    · exact Or.inr (isUnit_of_dvd_polyP_of_isUnit_mob B hB0 ⟨A, by rw [hAB, mul_comm]⟩ hB_mob)

end MobiusRelation

end OEISA230073Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a230073.main := by
  intro k hk
  open OEISA230073Proof in
  open OMA.S_oeis_a230073 in
  have hM_even : Even (2 ^ k) := even_two.pow_of_ne_zero (by omega)
  exact (minpoly.eq_of_irreducible_of_monic (polyP_irreducible hk)
    (polyP_aeval_sqLhat hk) (polyP_monic (2 ^ k) hM_even)).symm
