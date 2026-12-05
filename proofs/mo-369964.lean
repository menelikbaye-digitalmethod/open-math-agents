import OMAStatements.S_mo_369964

/-!
# Disproof of MathOverflow #369964

We refute `OMA.S_mo_369964.main` by taking `X N = P_0 - 1` where `P_0 ~ Poisson(1)` (independent
of `N`) and `Y N` to be an explicit finite signed-weight Gaussian mixture whose weights are
the even partial sums of `exp(-1)` and whose variance `a_N^2` is chosen sufficiently large in
terms of `N` so that the mixture density is strictly positive everywhere.

Because `X N` is constant in `N` and supported on `ℤ`, it does not converge in distribution to
`N(0, 1)`, whereas the product of complex MGFs multiplied by `exp(-a_N^2 λ^2 / 2)` converges
uniformly on compact subsets of `ℂ` to `1`.
-/

namespace OMA.P_mo_369964

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology NNReal Nat Real

private def M (N : ℕ) : ℕ := N + 1

private noncomputable def c (k : ℕ) : ℝ := (-1 : ℝ) ^ k / (k ! : ℝ)

private noncomputable def polyEven (n : ℕ) (z : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), c k * z ^ k

private noncomputable def Z (m : ℕ) : ℝ := polyEven (2 * m) 1

private noncomputable def muShift (m : ℕ) : ℝ :=
  -(∑ k ∈ Finset.range (2 * m + 1), c k * (k : ℝ)) / Z m

private noncomputable def aSeq (N : ℕ) : ℝ :=
  2 * ((M N : ℝ) + 1) * Real.exp (4 * (M N : ℝ))

private noncomputable def vSeq (N : ℕ) : ℝ≥0 :=
  ⟨(aSeq N) ^ 2, sq_nonneg (aSeq N)⟩

private lemma aSeq_pos (N : ℕ) : 0 < aSeq N := by
  unfold aSeq
  positivity

private lemma vSeq_ne_zero (N : ℕ) : vSeq N ≠ 0 := by
  intro h
  have h1 : (vSeq N : ℝ) = 0 := congrArg NNReal.toReal h
  have h2 : 0 < (vSeq N : ℝ) := by
    change 0 < (aSeq N) ^ 2
    exact sq_pos_of_pos (aSeq_pos N)
  linarith

private lemma hasDerivAt_polyEven (m : ℕ) (z : ℝ) :
    HasDerivAt (fun t => Real.exp t * polyEven (2 * m) t)
      (Real.exp z * (z ^ (2 * m) / ((2 * m)! : ℝ))) z := by
  have hpoly : HasDerivAt (polyEven (2 * m))
      (∑ k ∈ Finset.range (2 * m + 1), c k * ((k : ℝ) * z ^ (k - 1))) z := by
    unfold polyEven
    simpa using HasDerivAt.fun_sum (u := Finset.range (2 * m + 1)) fun k _ =>
      (hasDerivAt_pow k z).const_mul (c k)
  have hmul := (Real.hasDerivAt_exp z).mul hpoly
  refine hmul.congr_deriv ?_
  have hderiv_eq : (∑ k ∈ Finset.range (2 * m + 1), c k * ((k : ℝ) * z ^ (k - 1))) +
      polyEven (2 * m) z = z ^ (2 * m) / ((2 * m)! : ℝ) := by
    have hshift : ∑ k ∈ Finset.range (2 * m + 1), c k * ((k : ℝ) * z ^ (k - 1)) =
        ∑ k ∈ Finset.range (2 * m), -(c k * z ^ k) := by
      rw [Finset.sum_range_succ']
      simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero]
      refine Finset.sum_congr rfl fun k _ => ?_
      unfold c
      simp only [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
        Nat.cast_one, pow_succ]
      field_simp
    rw [hshift, polyEven, Finset.sum_range_succ (f := fun k => c k * z ^ k) (2 * m)]
    have hcancel : (∑ k ∈ Finset.range (2 * m), -(c k * z ^ k)) +
        ∑ k ∈ Finset.range (2 * m), c k * z ^ k = 0 := by
      rw [← Finset.sum_add_distrib]
      simp
    rw [← add_assoc, hcancel, zero_add]
    unfold c
    simp [pow_mul, div_eq_inv_mul]
  calc
    Real.exp z * polyEven (2 * m) z +
        Real.exp z * ∑ k ∈ Finset.range (2 * m + 1), c k * ((k : ℝ) * z ^ (k - 1))
      = Real.exp z * ((∑ k ∈ Finset.range (2 * m + 1), c k * ((k : ℝ) * z ^ (k - 1))) +
          polyEven (2 * m) z) := by ring
    _ = Real.exp z * (z ^ (2 * m) / ((2 * m)! : ℝ)) := by rw [hderiv_eq]

private lemma exp_neg_le_polyEven (m : ℕ) {z : ℝ} (hz : 0 ≤ z) :
    Real.exp (-z) ≤ polyEven (2 * m) z := by
  let h : ℝ → ℝ := fun t => Real.exp t * polyEven (2 * m) t
  have hmono : MonotoneOn h (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
    · exact (Real.continuous_exp.mul (continuous_finsetSum _ fun k _ =>
        continuous_const.mul (continuous_pow k))).continuousOn
    · exact (Real.differentiable_exp.mul (Differentiable.fun_sum fun k _ =>
        (differentiable_pow k).const_mul (c k))).differentiableOn
    · intro x hx
      rw [interior_Ici] at hx
      rw [(hasDerivAt_polyEven m x).deriv]
      have hx0 : 0 ≤ x := le_of_lt hx
      positivity
  have h0 : h 0 ≤ h z := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hz) hz
  have h0val : h 0 = 1 := by
    simp only [h, Real.exp_zero, one_mul, polyEven]
    rw [Finset.sum_range_succ']
    simp [c]
  rw [h0val] at h0
  have he : 1 * Real.exp (-z) ≤ (Real.exp z * polyEven (2 * m) z) * Real.exp (-z) :=
    mul_le_mul_of_nonneg_right h0 (Real.exp_pos (-z)).le
  calc Real.exp (-z) = 1 * Real.exp (-z) := (one_mul _).symm
    _ ≤ (Real.exp z * polyEven (2 * m) z) * Real.exp (-z) := he
    _ = (Real.exp z * Real.exp (-z)) * polyEven (2 * m) z := by ring
    _ = polyEven (2 * m) z := by simp [← Real.exp_add]

private lemma Z_pos (m : ℕ) : 0 < Z m := by
  have h := exp_neg_le_polyEven m (z := 1) zero_le_one
  exact lt_of_lt_of_le (Real.exp_pos (-1)) h

private noncomputable def pDens (N : ℕ) (x : ℝ) : ℝ :=
  (Z (M N))⁻¹ * ∑ k ∈ Finset.range (2 * M N + 1),
    c k * gaussianPDFReal (muShift (M N) + (k : ℝ)) (vSeq N) x

private lemma Q_nonneg (N : ℕ) {z : ℝ} (hz : 0 < z) :
    0 ≤ ∑ k ∈ Finset.range (2 * M N + 1),
      c k * Real.exp (-((k : ℝ) ^ 2) / (2 * (vSeq N : ℝ))) * z ^ k := by
  let m := M N
  let w : ℝ := (vSeq N : ℝ)
  have hm1 : 1 ≤ m := Nat.succ_le_succ (Nat.zero_le N)
  have hw_eq : w = 4 * ((m : ℝ) + 1) ^ 2 * Real.exp (8 * (m : ℝ)) := by
    change (aSeq N) ^ 2 = 4 * ((M N : ℝ) + 1) ^ 2 * Real.exp (8 * (M N : ℝ))
    unfold aSeq
    rw [mul_pow, mul_pow, ← Real.exp_nat_mul]
    ring_nf
  have hw_pos : 0 < w := by
    rw [hw_eq]; positivity
  by_cases hbig : 4 * (m : ℝ) ≤ z
  · have hsplit : ∀ n : ℕ, ∑ k ∈ Finset.range (2 * n + 1),
        c k * Real.exp (-((k : ℝ) ^ 2) / (2 * w)) * z ^ k =
        1 + ∑ j ∈ Finset.range n,
          (c (2 * j + 1) * Real.exp (-(((2 * j + 1 : ℕ) : ℝ) ^ 2) / (2 * w)) * z ^ (2 * j + 1) +
           c (2 * j + 2) * Real.exp (-(((2 * j + 2 : ℕ) : ℝ) ^ 2) / (2 * w)) * z ^ (2 * j + 2)) := by
      intro n
      induction n with
      | zero => simp [c]
      | succ n ih =>
        rw [Nat.mul_succ, show 2 * n + 2 + 1 = (2 * n + 1) + 1 + 1 by omega]
        rw [Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ]
        ring
    rw [hsplit m]
    have hpair : ∀ j ∈ Finset.range m,
        0 ≤ c (2 * j + 1) * Real.exp (-(((2 * j + 1 : ℕ) : ℝ) ^ 2) / (2 * w)) * z ^ (2 * j + 1) +
          c (2 * j + 2) * Real.exp (-(((2 * j + 2 : ℕ) : ℝ) ^ 2) / (2 * w)) * z ^ (2 * j + 2) := by
      intro j hj
      rw [Finset.mem_range] at hj
      have hdiff_exp :
          Real.exp (((((2 * j + 2 : ℕ) : ℝ) ^ 2 - ((2 * j + 1 : ℕ) : ℝ) ^ 2) / (2 * w))) ≤ 2 := by
        have hnum : (((2 * j + 2 : ℕ) : ℝ) ^ 2 - ((2 * j + 1 : ℕ) : ℝ) ^ 2) / (2 * w) ≤ 1 / 2 := by
          have h1 : (((2 * j + 2 : ℕ) : ℝ) ^ 2 - ((2 * j + 1 : ℕ) : ℝ) ^ 2) ≤ 4 * (m : ℝ) := by
            push_cast
            have hj_le : (j : ℝ) + 1 ≤ m := by exact_mod_cast hj
            linarith
          have hw_ge : 4 * (m : ℝ) ≤ w := by
            rw [hw_eq]
            have hexp : 1 ≤ Real.exp (8 * (m : ℝ)) := Real.one_le_exp (by positivity)
            nlinarith
          rw [div_le_iff₀ (by positivity)]
          linarith
        have hexp_sq : (Real.exp (1 / 2 : ℝ)) ^ 2 < 2 ^ 2 := by
          rw [← Real.exp_nat_mul]
          norm_num
          linarith [Real.exp_one_lt_d9]
        have hexp_half : Real.exp (1 / 2 : ℝ) ≤ 2 := by
          nlinarith [Real.exp_pos (1 / 2 : ℝ)]
        exact (Real.exp_le_exp.mpr hnum).trans hexp_half
      have hfac : (2 * (j : ℝ) + 2) *
          Real.exp (((((2 * j + 2 : ℕ) : ℝ) ^ 2 - ((2 * j + 1 : ℕ) : ℝ) ^ 2) / (2 * w))) ≤ z := by
        have hj2 : (2 * (j : ℝ) + 2) ≤ 2 * (m : ℝ) := by
          have hj_le : (j : ℝ) + 1 ≤ m := by exact_mod_cast hj
          linarith
        nlinarith [Real.exp_pos (((((2 * j + 2 : ℕ) : ℝ) ^ 2 - ((2 * j + 1 : ℕ) : ℝ) ^ 2) / (2 * w)))]
      have hterm :
          c (2 * j + 1) * Real.exp (-(((2 * j + 1 : ℕ) : ℝ) ^ 2) / (2 * w)) * z ^ (2 * j + 1) +
            c (2 * j + 2) * Real.exp (-(((2 * j + 2 : ℕ) : ℝ) ^ 2) / (2 * w)) * z ^ (2 * j + 2) =
          (z ^ (2 * j + 1) / ((2 * j + 2)! : ℝ)) *
            Real.exp (-(((2 * j + 2 : ℕ) : ℝ) ^ 2) / (2 * w)) *
            (z - (2 * (j : ℝ) + 2) *
              Real.exp (((((2 * j + 2 : ℕ) : ℝ) ^ 2 - ((2 * j + 1 : ℕ) : ℝ) ^ 2) / (2 * w)))) := by
        unfold c
        have hpow1 : (-1 : ℝ) ^ (2 * j + 1) = -1 := by
          rw [pow_add, pow_mul]; norm_num
        have hpow2 : (-1 : ℝ) ^ (2 * j + 2) = 1 := by
          rw [pow_add, pow_mul]; norm_num
        rw [hpow1, hpow2]
        have hfact : ((2 * j + 2)! : ℝ) = (2 * (j : ℝ) + 2) * ((2 * j + 1)! : ℝ) := by
          rw [Nat.factorial_succ]
          push_cast
          ring
        have hexp_mul :
            Real.exp (-(((2 * j + 2 : ℕ) : ℝ) ^ 2) / (2 * w)) *
              Real.exp (((((2 * j + 2 : ℕ) : ℝ) ^ 2 - ((2 * j + 1 : ℕ) : ℝ) ^ 2) / (2 * w))) =
            Real.exp (-(((2 * j + 1 : ℕ) : ℝ) ^ 2) / (2 * w)) := by
          rw [← Real.exp_add]
          congr 1
          field_simp
          ring
        rw [hfact]
        calc
          (-1 / ((2 * j + 1)! : ℝ)) * Real.exp (-(((2 * j + 1 : ℕ) : ℝ) ^ 2) / (2 * w)) * z ^ (2 * j + 1) +
              (1 / ((2 * (j : ℝ) + 2) * ((2 * j + 1)! : ℝ))) *
                Real.exp (-(((2 * j + 2 : ℕ) : ℝ) ^ 2) / (2 * w)) * (z ^ (2 * j + 1) * z)
            = (z ^ (2 * j + 1) / ((2 * (j : ℝ) + 2) * ((2 * j + 1)! : ℝ))) *
                (z * Real.exp (-(((2 * j + 2 : ℕ) : ℝ) ^ 2) / (2 * w)) -
                  (2 * (j : ℝ) + 2) * Real.exp (-(((2 * j + 1 : ℕ) : ℝ) ^ 2) / (2 * w))) := by
              field_simp; ring
          _ = (z ^ (2 * j + 1) / ((2 * (j : ℝ) + 2) * ((2 * j + 1)! : ℝ))) *
                Real.exp (-(((2 * j + 2 : ℕ) : ℝ) ^ 2) / (2 * w)) *
                (z - (2 * (j : ℝ) + 2) *
                  Real.exp (((((2 * j + 2 : ℕ) : ℝ) ^ 2 - ((2 * j + 1 : ℕ) : ℝ) ^ 2) / (2 * w)))) := by
              rw [← hexp_mul]
              ring
      rw [hterm]
      have hz0 : 0 ≤ z ^ (2 * j + 1) := pow_nonneg hz.le _
      have hsub : 0 ≤ z - (2 * (j : ℝ) + 2) *
          Real.exp (((((2 * j + 2 : ℕ) : ℝ) ^ 2 - ((2 * j + 1 : ℕ) : ℝ) ^ 2) / (2 * w))) :=
        sub_nonneg.mpr hfac
      positivity
    linarith [Finset.sum_nonneg hpair]
  · push Not at hbig
    have hpoly : Real.exp (-4 * (m : ℝ)) ≤ polyEven (2 * m) z := by
      have h1 := exp_neg_le_polyEven m hz.le
      have h2 : Real.exp (-4 * (m : ℝ)) ≤ Real.exp (-z) := by
        apply Real.exp_le_exp.mpr
        linarith
      exact h2.trans h1
    have hdiff :
        |∑ k ∈ Finset.range (2 * m + 1), c k * Real.exp (-((k : ℝ) ^ 2) / (2 * w)) * z ^ k -
            polyEven (2 * m) z| ≤
          (2 * (m : ℝ) ^ 2 / w) * Real.exp (4 * (m : ℝ)) := by
      unfold polyEven
      rw [← Finset.sum_sub_distrib]
      have htri := Finset.abs_sum_le_sum_abs
        (fun k => c k * Real.exp (-((k : ℝ) ^ 2) / (2 * w)) * z ^ k - c k * z ^ k)
        (Finset.range (2 * m + 1))
      refine htri.trans ?_
      have hterm_le : ∀ k ∈ Finset.range (2 * m + 1),
          |c k * Real.exp (-((k : ℝ) ^ 2) / (2 * w)) * z ^ k - c k * z ^ k| ≤
            ((4 * (m : ℝ)) ^ k / (k ! : ℝ)) * (2 * (m : ℝ) ^ 2 / w) := by
        intro k hk
        rw [Finset.mem_range] at hk
        have hrew : c k * Real.exp (-((k : ℝ) ^ 2) / (2 * w)) * z ^ k - c k * z ^ k =
            c k * z ^ k * (Real.exp (-((k : ℝ) ^ 2) / (2 * w)) - 1) := by ring
        rw [hrew, abs_mul, abs_mul]
        have hc_abs : |c k| = 1 / (k ! : ℝ) := by
          unfold c
          rw [abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_of_pos (by positivity)]
        have hz_abs : |z ^ k| ≤ (4 * (m : ℝ)) ^ k := by
          rw [abs_of_pos (pow_pos hz _)]
          exact pow_le_pow_left₀ hz.le hbig.le k
        have hexp_abs : |Real.exp (-((k : ℝ) ^ 2) / (2 * w)) - 1| ≤ 2 * (m : ℝ) ^ 2 / w := by
          have hle1 : Real.exp (-((k : ℝ) ^ 2) / (2 * w)) ≤ 1 := by
            rw [Real.exp_le_one_iff]
            exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg (k : ℝ))) (by positivity)
          have hge : 1 - (k : ℝ) ^ 2 / (2 * w) ≤ Real.exp (-((k : ℝ) ^ 2) / (2 * w)) := by
            have := Real.add_one_le_exp (-((k : ℝ) ^ 2) / (2 * w))
            rw [neg_div] at this ⊢
            linarith
          rw [abs_of_nonpos (sub_nonpos.mpr hle1), neg_sub]
          have hk_le : (k : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast Nat.le_of_lt_succ hk
          have hk2 : (k : ℝ) ^ 2 ≤ (2 * (m : ℝ)) ^ 2 := by nlinarith
          have hdiv : (k : ℝ) ^ 2 / (2 * w) ≤ (2 * (m : ℝ)) ^ 2 / (2 * w) :=
            div_le_div_of_nonneg_right hk2 (by positivity)
          have hsimp : (2 * (m : ℝ)) ^ 2 / (2 * w) = 2 * (m : ℝ) ^ 2 / w := by ring
          linarith
        rw [hc_abs, one_div]
        calc
          (k ! : ℝ)⁻¹ * |z ^ k| * |Real.exp (-((k : ℝ) ^ 2) / (2 * w)) - 1|
            ≤ (k ! : ℝ)⁻¹ * (4 * (m : ℝ)) ^ k * (2 * (m : ℝ) ^ 2 / w) := by
              gcongr
          _ = ((4 * (m : ℝ)) ^ k / (k ! : ℝ)) * (2 * (m : ℝ) ^ 2 / w) := by ring
      have hsum_le : ∑ k ∈ Finset.range (2 * m + 1),
          |c k * Real.exp (-((k : ℝ) ^ 2) / (2 * w)) * z ^ k - c k * z ^ k| ≤
          ∑ k ∈ Finset.range (2 * m + 1), ((4 * (m : ℝ)) ^ k / (k ! : ℝ)) * (2 * (m : ℝ) ^ 2 / w) :=
        Finset.sum_le_sum hterm_le
      refine hsum_le.trans ?_
      rw [← Finset.sum_mul]
      have hnonneg : 0 ≤ 2 * (m : ℝ) ^ 2 / w := by positivity
      rw [mul_comm (2 * (m : ℝ) ^ 2 / w)]
      refine mul_le_mul_of_nonneg_right ?_ hnonneg
      have hpart : ∑ k ∈ Finset.range (2 * m + 1), (4 * (m : ℝ)) ^ k / (k ! : ℝ) ≤
          ∑' k : ℕ, (4 * (m : ℝ)) ^ k / (k ! : ℝ) :=
        (Real.summable_pow_div_factorial (4 * (m : ℝ))).sum_le_tsum (Finset.range (2 * m + 1))
          fun k _ => by positivity
      have hexp : ∑' k : ℕ, (4 * (m : ℝ)) ^ k / (k ! : ℝ) = Real.exp (4 * (m : ℝ)) := by
        have h := (NormedSpace.expSeries_div_hasSum_exp (4 * (m : ℝ))).tsum_eq
        rwa [← Real.exp_eq_exp_ℝ] at h
      exact hpart.trans hexp.le
    have herr_le : (2 * (m : ℝ) ^ 2 / w) * Real.exp (4 * (m : ℝ)) ≤ (1 / 2 : ℝ) * Real.exp (-4 * (m : ℝ)) := by
      rw [hw_eq]
      have h1 : (2 * (m : ℝ) ^ 2 / (4 * ((m : ℝ) + 1) ^ 2 * Real.exp (8 * (m : ℝ)))) * Real.exp (4 * (m : ℝ)) =
          ((m : ℝ) ^ 2 / (2 * ((m : ℝ) + 1) ^ 2)) * Real.exp (-4 * (m : ℝ)) := by
        have hpow : Real.exp (4 * (m : ℝ)) / Real.exp (8 * (m : ℝ)) = Real.exp (-4 * (m : ℝ)) := by
          rw [← Real.exp_sub]; ring_nf
        rw [← hpow]
        field_simp
        ring
      rw [h1]
      refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    have hdiff2 := (abs_le.mp (hdiff.trans herr_le)).1
    dsimp only [m, w] at hdiff2 hpoly
    have hexp_pos : 0 < Real.exp (-4 * (M N : ℝ)) := Real.exp_pos _
    linarith

private lemma pDens_nonneg (N : ℕ) (x : ℝ) : 0 ≤ pDens N x := by
  unfold pDens
  refine mul_nonneg (inv_nonneg.mpr (Z_pos (M N)).le) ?_
  let μ := muShift (M N)
  let w : ℝ := (vSeq N : ℝ)
  have hw_pos : 0 < w := by
    change 0 < (aSeq N) ^ 2
    exact sq_pos_of_pos (aSeq_pos N)
  have hfactor :
      ∑ k ∈ Finset.range (2 * M N + 1), c k * gaussianPDFReal (μ + (k : ℝ)) (vSeq N) x =
        ((√(2 * π * w))⁻¹ * Real.exp (-(x - μ) ^ 2 / (2 * w))) *
          ∑ k ∈ Finset.range (2 * M N + 1),
            c k * Real.exp (-((k : ℝ) ^ 2) / (2 * w)) * (Real.exp ((x - μ) / w)) ^ k := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    unfold gaussianPDFReal
    change c k * ((√(2 * π * w))⁻¹ * Real.exp (-(x - (μ + (k : ℝ))) ^ 2 / (2 * w))) =
      ((√(2 * π * w))⁻¹ * Real.exp (-(x - μ) ^ 2 / (2 * w))) *
        (c k * Real.exp (-((k : ℝ) ^ 2) / (2 * w)) * (Real.exp ((x - μ) / w)) ^ k)
    rw [← Real.exp_nat_mul]
    have hexp_eq :
        -(x - (μ + (k : ℝ))) ^ 2 / (2 * w) =
          -(x - μ) ^ 2 / (2 * w) + (-((k : ℝ) ^ 2) / (2 * w) + (k : ℝ) * ((x - μ) / w)) := by
      field_simp
      ring
    rw [hexp_eq, Real.exp_add, Real.exp_add]
    ring
  rw [hfactor]
  refine mul_nonneg (by positivity) (Q_nonneg N (Real.exp_pos _))

private lemma measurable_pDens (N : ℕ) : Measurable (pDens N) := by
  unfold pDens
  refine Measurable.const_mul ?_ _
  exact Finset.measurable_sum _ fun k _ =>
    (measurable_gaussianPDFReal _ _).const_mul _

private lemma integrable_pDens (N : ℕ) : Integrable (pDens N) volume := by
  unfold pDens
  refine Integrable.const_mul ?_ _
  exact integrable_finsetSum _ fun k _ =>
    (integrable_gaussianPDFReal _ _).const_mul _

private lemma integral_gaussianPDFReal_eq_one (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    ∫ x, gaussianPDFReal μ v x = 1 := by
  have h := integral_gaussianReal_eq_integral_smul (μ := μ) (v := v) hv (f := fun _ => (1 : ℝ))
  simp only [smul_eq_mul, mul_one, integral_const] at h
  rw [← h, measureReal_def]
  simp

private lemma integral_pDens_eq_one (N : ℕ) : ∫ x, pDens N x = 1 := by
  unfold pDens
  rw [integral_const_mul, integral_finsetSum]
  · simp_rw [integral_const_mul, integral_gaussianPDFReal_eq_one _ (vSeq_ne_zero N), mul_one]
    have hZdef : ∑ k ∈ Finset.range (2 * M N + 1), c k = Z (M N) := by
      simp [Z, polyEven]
    rw [hZdef]
    exact inv_mul_cancel₀ (Z_pos (M N)).ne'
  · intro k _
    exact (integrable_gaussianPDFReal _ _).const_mul _

private noncomputable def μY (N : ℕ) : Measure ℝ :=
  volume.withDensity (fun x => ENNReal.ofReal (pDens N x))

private lemma isProbabilityMeasure_μY (N : ℕ) : IsProbabilityMeasure (μY N) := by
  constructor
  unfold μY
  rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_pDens N)
    (ae_of_all _ (pDens_nonneg N))]
  rw [integral_pDens_eq_one N, ENNReal.ofReal_one]

private lemma integrable_μY_of_forall {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (N : ℕ) {g : ℝ → E}
    (hg : ∀ k ∈ Finset.range (2 * M N + 1),
      Integrable g (gaussianReal (muShift (M N) + (k : ℝ)) (vSeq N))) :
    Integrable g (μY N) := by
  unfold μY
  rw [integrable_withDensity_iff_integrable_smul' (measurable_pDens N).ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  have hfun : (fun x => (ENNReal.ofReal (pDens N x)).toReal • g x) =
      fun x => (Z (M N))⁻¹ • ∑ k ∈ Finset.range (2 * M N + 1),
        c k • (gaussianPDFReal (muShift (M N) + (k : ℝ)) (vSeq N) x • g x) := by
    ext x
    rw [ENNReal.toReal_ofReal (pDens_nonneg N x)]
    unfold pDens
    rw [mul_smul, Finset.sum_smul]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_smul]
  rw [hfun]
  refine Integrable.smul _ (integrable_finsetSum _ fun k hk => ?_)
  refine Integrable.smul _ ?_
  have hgk := hg k hk
  rw [gaussianReal_of_var_ne_zero _ (vSeq_ne_zero N)] at hgk
  have hgpdf : Measurable (fun x => ENNReal.ofReal (gaussianPDFReal (muShift (M N) + (k : ℝ)) (vSeq N) x)) :=
    (measurable_gaussianPDFReal _ _).ennreal_ofReal
  have hgk' : Integrable g (volume.withDensity
      (fun x => ENNReal.ofReal (gaussianPDFReal (muShift (M N) + (k : ℝ)) (vSeq N) x))) := hgk
  rw [integrable_withDensity_iff_integrable_smul' hgpdf
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)] at hgk'
  simpa [ENNReal.toReal_ofReal (gaussianPDFReal_nonneg _ _ _)] using hgk'

private lemma integral_μY_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (N : ℕ) {g : ℝ → E}
    (hg : ∀ k ∈ Finset.range (2 * M N + 1),
      Integrable g (gaussianReal (muShift (M N) + (k : ℝ)) (vSeq N))) :
    ∫ x, g x ∂(μY N) = (Z (M N))⁻¹ • ∑ k ∈ Finset.range (2 * M N + 1),
      c k • ∫ x, g x ∂(gaussianReal (muShift (M N) + (k : ℝ)) (vSeq N)) := by
  unfold μY
  rw [integral_withDensity_eq_integral_toReal_smul (measurable_pDens N).ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  have hfun : (fun x => (ENNReal.ofReal (pDens N x)).toReal • g x) =
      fun x => (Z (M N))⁻¹ • ∑ k ∈ Finset.range (2 * M N + 1),
        c k • (gaussianPDFReal (muShift (M N) + (k : ℝ)) (vSeq N) x • g x) := by
    ext x
    rw [ENNReal.toReal_ofReal (pDens_nonneg N x)]
    unfold pDens
    rw [mul_smul, Finset.sum_smul]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_smul]
  rw [hfun, integral_smul, integral_finsetSum]
  · congr 1
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [integral_smul, ← integral_gaussianReal_eq_integral_smul (vSeq_ne_zero N)]
  · intro k hk
    have hgk := hg k hk
    rw [gaussianReal_of_var_ne_zero _ (vSeq_ne_zero N)] at hgk
    have hgpdf : Measurable (fun x => ENNReal.ofReal (gaussianPDFReal (muShift (M N) + (k : ℝ)) (vSeq N) x)) :=
      (measurable_gaussianPDFReal _ _).ennreal_ofReal
    have hgk' : Integrable g (volume.withDensity
        (fun x => ENNReal.ofReal (gaussianPDFReal (muShift (M N) + (k : ℝ)) (vSeq N) x))) := hgk
    rw [integrable_withDensity_iff_integrable_smul' hgpdf
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)] at hgk'
    refine Integrable.smul _ ?_
    simpa [ENNReal.toReal_ofReal (gaussianPDFReal_nonneg _ _ _)] using hgk'

private lemma integral_id_μY (N : ℕ) :
    Integrable id (μY N) ∧ ∫ x, x ∂(μY N) = 0 := by
  have hg : ∀ k ∈ Finset.range (2 * M N + 1),
      Integrable (id : ℝ → ℝ) (gaussianReal (muShift (M N) + (k : ℝ)) (vSeq N)) :=
    fun k _ => (memLp_id_gaussianReal 1).integrable le_rfl
  refine ⟨integrable_μY_of_forall N hg, ?_⟩
  change ∫ x, id x ∂(μY N) = 0
  rw [integral_μY_eq N hg]
  simp only [id_eq, smul_eq_mul, integral_id_gaussianReal, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
  have hZdef : ∑ k ∈ Finset.range (2 * M N + 1), c k = Z (M N) := by
    simp [Z, polyEven]
  rw [hZdef]
  unfold muShift
  have hZ : Z (M N) ≠ 0 := (Z_pos (M N)).ne'
  field_simp
  ring

private lemma integrable_cexp_gaussianReal (μ : ℝ) (v : ℝ≥0) (z : ℂ) :
    Integrable (fun x : ℝ => Complex.exp (z * (x : ℂ))) (gaussianReal μ v) := by
  rw [← integrable_norm_iff (by fun_prop)]
  simpa [Complex.norm_exp] using integrable_exp_mul_gaussianReal (μ := μ) (v := v) z.re

private lemma integral_cexp_μY (N : ℕ) (lam : ℂ) :
    Integrable (fun x : ℝ => Complex.exp (lam * (x : ℂ))) (μY N) ∧
      ∫ x, Complex.exp (lam * (x : ℂ)) ∂(μY N) =
        ((Z (M N) : ℂ)⁻¹) *
          Complex.exp ((vSeq N : ℂ) * lam ^ 2 / 2 + (muShift (M N) : ℂ) * lam) *
          ∑ k ∈ Finset.range (2 * M N + 1), (c k : ℂ) * (Complex.exp lam) ^ k := by
  have hg : ∀ k ∈ Finset.range (2 * M N + 1),
      Integrable (fun x : ℝ => Complex.exp (lam * (x : ℂ)))
        (gaussianReal (muShift (M N) + (k : ℝ)) (vSeq N)) :=
    fun k _ => integrable_cexp_gaussianReal _ _ lam
  refine ⟨integrable_μY_of_forall N hg, ?_⟩
  rw [integral_μY_eq N hg]
  have hterm : ∀ k ∈ Finset.range (2 * M N + 1),
      c k • ∫ x, Complex.exp (lam * (x : ℂ)) ∂(gaussianReal (muShift (M N) + (k : ℝ)) (vSeq N)) =
        ((c k : ℂ) * (Complex.exp lam) ^ k) *
          Complex.exp ((vSeq N : ℂ) * lam ^ 2 / 2 + (muShift (M N) : ℂ) * lam) := by
    intro k _
    have hcm := complexMGF_id_gaussianReal (μ := muShift (M N) + (k : ℝ)) (v := vSeq N) lam
    change c k • complexMGF id (gaussianReal (muShift (M N) + (k : ℝ)) (vSeq N)) lam = _
    rw [hcm, Complex.real_smul, ← Complex.exp_nat_mul]
    have hexp : lam * ((muShift (M N) + (k : ℝ) : ℝ) : ℂ) + (vSeq N : ℂ) * lam ^ 2 / 2 =
        ((vSeq N : ℂ) * lam ^ 2 / 2 + (muShift (M N) : ℂ) * lam) + (k : ℂ) * lam := by
      push_cast
      ring
    rw [hexp, Complex.exp_add]
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, Complex.real_smul, Complex.ofReal_inv]
  ring

private lemma tsum_one_div_fact : ∑' k : ℕ, (1 : ℝ) / (k ! : ℝ) = Real.exp 1 := by
  have h := congrFun (NormedSpace.exp_eq_tsum (𝕂 := ℝ) (𝔸 := ℝ)) (1 : ℝ)
  rw [← Real.exp_eq_exp_ℝ] at h
  simpa [one_div] using h.symm

private lemma tsum_nat_div_fact : ∑' k : ℕ, (k : ℝ) / (k ! : ℝ) = Real.exp 1 := by
  have hs : Summable (fun k : ℕ => (k : ℝ) / (k ! : ℝ)) := by
    have hdom : ∀ k : ℕ, ‖(k : ℝ) / (k ! : ℝ)‖ ≤ (2 : ℝ) ^ k / (k ! : ℝ) := by
      intro k
      rw [Real.norm_of_nonneg (by positivity)]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      induction k with
      | zero => simp
      | succ k ih =>
        have hk1 : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
        rw [Nat.cast_succ, pow_succ]
        linarith
    exact Summable.of_norm_bounded (Real.summable_pow_div_factorial 2) hdom
  rw [hs.tsum_eq_zero_add]
  simp only [Nat.cast_zero, zero_div, zero_add]
  have hshift : (fun k : ℕ => ((k + 1 : ℕ) : ℝ) / ((k + 1)! : ℝ)) =
      fun k : ℕ => (1 : ℝ) / (k ! : ℝ) := by
    ext k
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
    field_simp
  rw [hshift, tsum_one_div_fact]

private lemma tsum_sq_div_fact : ∑' k : ℕ, ((k : ℝ) ^ 2) / (k ! : ℝ) = 2 * Real.exp 1 := by
  have hs : Summable (fun k : ℕ => ((k : ℝ) ^ 2) / (k ! : ℝ)) := by
    have hdom : ∀ k : ℕ, ‖((k : ℝ) ^ 2) / (k ! : ℝ)‖ ≤ (3 : ℝ) ^ k / (k ! : ℝ) := by
      intro k
      rw [Real.norm_of_nonneg (by positivity)]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      induction k with
      | zero => simp
      | succ k ih =>
        rcases k with _ | _ | k
        · norm_num
        · norm_num
        · have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
          have h3 : (3 : ℝ) ^ (k + 1 + 1 + 1) = 3 * (3 : ℝ) ^ (k + 1 + 1) := by
            rw [pow_succ]; ring
          push_cast at ih ⊢
          nlinarith
    exact Summable.of_norm_bounded (Real.summable_pow_div_factorial 3) hdom
  rw [hs.tsum_eq_zero_add]
  simp only [Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, zero_add]
  have hshift : (fun k : ℕ => (((k + 1 : ℕ) : ℝ) ^ 2) / ((k + 1)! : ℝ)) =
      fun k : ℕ => (k : ℝ) / (k ! : ℝ) + (1 : ℝ) / (k ! : ℝ) := by
    ext k
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
    field_simp
  rw [hshift, Summable.tsum_add]
  · rw [tsum_nat_div_fact, tsum_one_div_fact]
    ring
  · have hdom : ∀ k : ℕ, ‖(k : ℝ) / (k ! : ℝ)‖ ≤ (2 : ℝ) ^ k / (k ! : ℝ) := by
      intro k
      rw [Real.norm_of_nonneg (by positivity)]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      induction k with
      | zero => simp
      | succ k ih =>
        have hk1 : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
        rw [Nat.cast_succ, pow_succ]
        linarith
    exact Summable.of_norm_bounded (Real.summable_pow_div_factorial 2) hdom
  · simpa using Real.summable_pow_div_factorial 1

private lemma poisson_moments :
    Integrable (fun m : ℕ => (m : ℝ) - 1) (poissonMeasure 1) ∧
    ∫ m : ℕ, ((m : ℝ) - 1) ∂(poissonMeasure 1) = 0 ∧
    Integrable (fun m : ℕ => ((m : ℝ) - 1) ^ 2) (poissonMeasure 1) ∧
    ∫ m : ℕ, ((m : ℝ) - 1) ^ 2 ∂(poissonMeasure 1) = 1 := by
  have hint1 : Integrable (fun m : ℕ => (m : ℝ)) (poissonMeasure 1) := by
    rw [integrable_poissonMeasure_iff]
    have hdom : ∀ m : ℕ,
        ‖Real.exp (-1) * (1 : ℝ) ^ m / (m ! : ℝ) * ‖(m : ℝ)‖‖ ≤
          Real.exp (-1) * ((2 : ℝ) ^ m / (m ! : ℝ)) := by
      intro m
      rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (Nat.cast_nonneg m), one_pow, mul_one]
      have hm : (m : ℝ) ≤ 2 ^ m := by
        induction m with
        | zero => simp
        | succ m ih =>
          have h1 : (1 : ℝ) ≤ 2 ^ m := one_le_pow₀ (by norm_num)
          rw [Nat.cast_succ, pow_succ]
          linarith
      calc Real.exp (-1) / (m ! : ℝ) * (m : ℝ)
          ≤ Real.exp (-1) / (m ! : ℝ) * 2 ^ m := by gcongr
        _ = Real.exp (-1) * ((2 : ℝ) ^ m / (m ! : ℝ)) := by ring
    exact Summable.of_norm_bounded ((Real.summable_pow_div_factorial 2).mul_left _) hdom
  have hint_c : Integrable (fun _ : ℕ => (1 : ℝ)) (poissonMeasure 1) := integrable_const 1
  have hint_sub : Integrable (fun m : ℕ => (m : ℝ) - 1) (poissonMeasure 1) := hint1.sub hint_c
  have hint2 : Integrable (fun m : ℕ => (m : ℝ) ^ 2) (poissonMeasure 1) := by
    rw [integrable_poissonMeasure_iff]
    have hdom : ∀ m : ℕ,
        ‖Real.exp (-1) * (1 : ℝ) ^ m / (m ! : ℝ) * ‖(m : ℝ) ^ 2‖‖ ≤
          Real.exp (-1) * ((3 : ℝ) ^ m / (m ! : ℝ)) := by
      intro m
      rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (sq_nonneg _), one_pow, mul_one]
      have hm : (m : ℝ) ^ 2 ≤ 3 ^ m := by
        induction m with
        | zero => simp
        | succ m ih =>
          rcases m with _ | _ | m
          · norm_num
          · norm_num
          · have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
            have h3 : (3 : ℝ) ^ (m + 1 + 1 + 1) = 3 * (3 : ℝ) ^ (m + 1 + 1) := by
              rw [pow_succ]; ring
            push_cast at ih ⊢
            nlinarith
      calc Real.exp (-1) / (m ! : ℝ) * (m : ℝ) ^ 2
          ≤ Real.exp (-1) / (m ! : ℝ) * 3 ^ m := by gcongr
        _ = Real.exp (-1) * ((3 : ℝ) ^ m / (m ! : ℝ)) := by ring
    exact Summable.of_norm_bounded ((Real.summable_pow_div_factorial 3).mul_left _) hdom
  have hint_sq : Integrable (fun m : ℕ => ((m : ℝ) - 1) ^ 2) (poissonMeasure 1) := by
    have hfun : (fun m : ℕ => ((m : ℝ) - 1) ^ 2) = fun m : ℕ => (m : ℝ) ^ 2 - 2 * (m : ℝ) + 1 := by
      ext m; ring
    rw [hfun]
    exact (hint2.sub (hint1.const_mul 2)).add hint_c
  have hex1 : ∫ m : ℕ, (m : ℝ) ∂(poissonMeasure 1) = 1 := by
    rw [integral_poissonMeasure' hint1]
    have hcoef : (fun m : ℕ =>
        (Real.exp (-((1 : ℝ≥0) : ℝ)) * ((1 : ℝ≥0) : ℝ) ^ m / (m ! : ℝ)) • (m : ℝ)) =
        fun m : ℕ => Real.exp (-1) * ((m : ℝ) / (m ! : ℝ)) := by
      ext m
      simp only [NNReal.coe_one, one_pow, mul_one, smul_eq_mul]
      ring
    rw [hcoef, tsum_mul_left, tsum_nat_div_fact, ← Real.exp_add]
    simp
  have hex2 : ∫ m : ℕ, (m : ℝ) ^ 2 ∂(poissonMeasure 1) = 2 := by
    rw [integral_poissonMeasure' hint2]
    have hcoef : (fun m : ℕ =>
        (Real.exp (-((1 : ℝ≥0) : ℝ)) * ((1 : ℝ≥0) : ℝ) ^ m / (m ! : ℝ)) • ((m : ℝ) ^ 2)) =
        fun m : ℕ => Real.exp (-1) * (((m : ℝ) ^ 2) / (m ! : ℝ)) := by
      ext m
      simp only [NNReal.coe_one, one_pow, mul_one, smul_eq_mul]
      ring
    rw [hcoef, tsum_mul_left, tsum_sq_div_fact, mul_left_comm, ← Real.exp_add]
    simp
  have hc1 : ∫ _ : ℕ, (1 : ℝ) ∂(poissonMeasure 1) = 1 := by simp
  refine ⟨hint_sub, ?_, hint_sq, ?_⟩
  · rw [integral_sub hint1 hint_c, hex1, hc1, sub_self]
  · have h1 : ∀ m : ℕ, ((m : ℝ) - 1) ^ 2 = ((m : ℝ) ^ 2 - 2 * (m : ℝ)) + 1 := fun m => by ring
    have hint12 : Integrable (fun m : ℕ => 2 * (m : ℝ)) (poissonMeasure 1) := hint1.const_mul 2
    have hint_sub2 : Integrable (fun m : ℕ => (m : ℝ) ^ 2 - 2 * (m : ℝ)) (poissonMeasure 1) :=
      hint2.sub hint12
    simp_rw [h1]
    rw [integral_add hint_sub2 hint_c, integral_sub hint2 hint12, integral_const_mul,
      hex2, hex1, hc1]
    norm_num

private lemma poisson_cexp (lam : ℂ) :
    Integrable (fun m : ℕ => Complex.exp (lam * (((m : ℝ) - 1) : ℂ))) (poissonMeasure 1) ∧
      ∫ m : ℕ, Complex.exp (lam * (((m : ℝ) - 1) : ℂ)) ∂(poissonMeasure 1) =
        Complex.exp (Complex.exp lam - 1 - lam) := by
  have hint : Integrable (fun m : ℕ => Complex.exp (lam * (((m : ℝ) - 1) : ℂ))) (poissonMeasure 1) := by
    rw [integrable_poissonMeasure_iff]
    have hnorm : ∀ m : ℕ,
        Real.exp (-1) * (1 : ℝ) ^ m / (m ! : ℝ) * ‖Complex.exp (lam * (((m : ℝ) - 1) : ℂ))‖ =
          Real.exp (-1 - lam.re) * ((Real.exp lam.re) ^ m / (m ! : ℝ)) := by
      intro m
      have hre_val : (lam * (((m : ℝ) - 1) : ℂ)).re = lam.re * ((m : ℝ) - 1) := by simp
      rw [one_pow, mul_one, Complex.norm_exp, hre_val, ← Real.exp_nat_mul]
      have hexp : -1 + (lam.re * ((m : ℝ) - 1)) = (-1 - lam.re) + (m : ℝ) * lam.re := by ring
      rw [show Real.exp (-1) / (m ! : ℝ) * Real.exp (lam.re * ((m : ℝ) - 1)) =
          Real.exp (-1) * Real.exp (lam.re * ((m : ℝ) - 1)) / (m ! : ℝ) by ring]
      rw [← Real.exp_add, hexp, Real.exp_add]
      ring
    simp_rw [NNReal.coe_one, hnorm]
    exact (Real.summable_pow_div_factorial (Real.exp lam.re)).mul_left _
  refine ⟨hint, ?_⟩
  rw [integral_poissonMeasure' hint]
  have hterm : (fun m : ℕ =>
      (Real.exp (-((1 : ℝ≥0) : ℝ)) * ((1 : ℝ≥0) : ℝ) ^ m / (m ! : ℝ)) •
        Complex.exp (lam * (((m : ℝ) - 1) : ℂ))) =
      fun m : ℕ => Complex.exp (-1 - lam) * ((Complex.exp lam) ^ m / (m ! : ℂ)) := by
    ext m
    rw [Complex.real_smul, NNReal.coe_one, one_pow, mul_one, Complex.ofReal_div,
      Complex.ofReal_exp, ← Complex.exp_nat_mul]
    push_cast
    calc
      (Complex.exp (-1) / (m ! : ℂ)) * Complex.exp (lam * ((m : ℂ) - 1))
        = (Complex.exp (-1) * Complex.exp (lam * (m : ℂ) - lam)) / (m ! : ℂ) := by
          ring_nf
      _ = Complex.exp (-1 - lam + (m : ℂ) * lam) / (m ! : ℂ) := by
          rw [← Complex.exp_add]
          congr 2
          ring
      _ = Complex.exp (-1 - lam) * (Complex.exp ((m : ℂ) * lam) / (m ! : ℂ)) := by
          rw [Complex.exp_add]
          ring
  have htsum_cexp : ∑' m : ℕ, (Complex.exp lam) ^ m / (m ! : ℂ) = Complex.exp (Complex.exp lam) := by
    have h := congrFun (NormedSpace.exp_eq_tsum (𝕂 := ℂ) (𝔸 := ℂ)) (Complex.exp lam)
    rw [← Complex.exp_eq_exp_ℂ] at h
    simpa [div_eq_mul_inv, mul_comm] using h.symm
  rw [hterm, tsum_mul_left, htsum_cexp, ← Complex.exp_add]
  congr 1
  ring

private lemma infinitePi_map_eval (N : ℕ) :
    (Measure.infinitePi μY).map (fun y : ℕ → ℝ => y N) = μY N := by
  have : ∀ i, IsProbabilityMeasure (μY i) := isProbabilityMeasure_μY
  ext s hs
  rw [Measure.map_apply (measurable_pi_apply N) hs]
  have hpre : (fun y : ℕ → ℝ => y N) ⁻¹' s = Set.pi (({N} : Finset ℕ) : Set ℕ) (fun _ => s) := by
    ext y
    simp
  rw [hpre, Measure.infinitePi_pi μY (fun _ _ => hs)]
  simp

private lemma muShift_tendsto :
    Tendsto (fun N => muShift (M N)) atTop (𝓝 1) := by
  have hZ_lim : Tendsto (fun N => Z (M N)) atTop (𝓝 (Real.exp (-1))) := by
    have hs : HasSum (fun k : ℕ => (-1 : ℝ) ^ k / (k ! : ℝ)) (Real.exp (-1)) := by
      have h := NormedSpace.expSeries_div_hasSum_exp (-1 : ℝ)
      rwa [← Real.exp_eq_exp_ℝ] at h
    have ht := hs.tendsto_sum_nat
    have hsub : Tendsto (fun N => 2 * M N + 1) atTop atTop :=
      tendsto_atTop_atTop.mpr fun b => ⟨b, by intro n hn; unfold M; omega⟩
    convert ht.comp hsub using 1
    ext N
    simp [Z, polyEven, c]
  have hnum_lim : Tendsto (fun N => -(∑ k ∈ Finset.range (2 * M N + 1), c k * (k : ℝ)))
      atTop (𝓝 (Real.exp (-1))) := by
    have heq : ∀ m : ℕ, -(∑ k ∈ Finset.range (2 * m + 1), c k * (k : ℝ)) =
        ∑ j ∈ Finset.range (2 * m), (-1 : ℝ) ^ j / (j ! : ℝ) := by
      intro m
      rw [Finset.sum_range_succ']
      simp only [Nat.cast_zero, mul_zero, add_zero, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      unfold c
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, pow_succ]
      field_simp
    simp_rw [heq]
    have hs : HasSum (fun j : ℕ => (-1 : ℝ) ^ j / (j ! : ℝ)) (Real.exp (-1)) := by
      have h := NormedSpace.expSeries_div_hasSum_exp (-1 : ℝ)
      rwa [← Real.exp_eq_exp_ℝ] at h
    have ht := hs.tendsto_sum_nat
    have hsub : Tendsto (fun N => 2 * M N) atTop atTop :=
      tendsto_atTop_atTop.mpr fun b => ⟨b, by intro n hn; unfold M; omega⟩
    exact ht.comp hsub
  have hdiv : Tendsto (fun N => -(∑ k ∈ Finset.range (2 * M N + 1), c k * (k : ℝ)) / Z (M N))
      atTop (𝓝 (Real.exp (-1) / Real.exp (-1))) :=
    hnum_lim.div hZ_lim (Real.exp_pos (-1)).ne'
  rw [div_self (Real.exp_pos (-1)).ne'] at hdiv
  exact hdiv

private lemma Z_tendsto :
    Tendsto (fun N => Z (M N)) atTop (𝓝 (Real.exp (-1))) := by
  have hs : HasSum (fun k : ℕ => (-1 : ℝ) ^ k / (k ! : ℝ)) (Real.exp (-1)) := by
    have h := NormedSpace.expSeries_div_hasSum_exp (-1 : ℝ)
    rwa [← Real.exp_eq_exp_ℝ] at h
  have ht := hs.tendsto_sum_nat
  have hsub : Tendsto (fun N => 2 * M N + 1) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b => ⟨b, by intro n hn; unfold M; omega⟩
  convert ht.comp hsub using 1
  ext N
  simp [Z, polyEven, c]

private lemma tendstoUniformlyOn_poly_exp (K : Set ℂ) (hK : IsCompact K) :
    TendstoUniformlyOn
      (fun N (lam : ℂ) => ∑ k ∈ Finset.range (2 * M N + 1), (c k : ℂ) * (Complex.exp lam) ^ k)
      (fun lam => Complex.exp (-Complex.exp lam)) atTop K := by
  obtain ⟨R0, hR0⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
  let R : ℝ := max R0 0
  have hR : K ⊆ Metric.closedBall 0 R :=
    hR0.trans (Metric.closedBall_subset_closedBall (le_max_left _ _))
  have hR_pos : 0 ≤ R := le_max_right _ _
  let B : ℝ := Real.exp R
  have htail : Tendsto (fun N => ∑' k : ℕ, B ^ (k + (2 * M N + 1)) / ((k + (2 * M N + 1))! : ℝ))
      atTop (𝓝 0) := by
    have hs : Summable (fun k : ℕ => B ^ k / (k ! : ℝ)) := Real.summable_pow_div_factorial B
    have ht : Tendsto (fun n : ℕ => ∑' k : ℕ, B ^ (k + n) / ((k + n)! : ℝ)) atTop (𝓝 0) := by
      have hts := hs.hasSum.tendsto_sum_nat
      have hcomp : ∀ n : ℕ,
          ∑' k : ℕ, B ^ (k + n) / ((k + n)! : ℝ) =
            (∑' k : ℕ, B ^ k / (k ! : ℝ)) - ∑ k ∈ Finset.range n, B ^ k / (k ! : ℝ) := by
        intro n
        have h := hs.sum_add_tsum_nat_add n
        linarith
      simp_rw [hcomp]
      simpa using (tendsto_const_nhds (x := ∑' k : ℕ, B ^ k / (k ! : ℝ)).sub hts)
    have hsub : Tendsto (fun N => 2 * M N + 1) atTop atTop :=
      tendsto_atTop_atTop.mpr fun b => ⟨b, by intro n hn; unfold M; omega⟩
    exact ht.comp hsub
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [htail.eventually (gt_mem_nhds hε)] with N hN lam hlam
  have hnorm_lam : ‖lam‖ ≤ R := by
    have := hR hlam
    rwa [Metric.mem_closedBall, dist_zero_right] at this
  have hnorm_exp : ‖Complex.exp lam‖ ≤ B := by
    rw [Complex.norm_exp]
    exact Real.exp_le_exp.mpr ((Complex.re_le_norm lam).trans hnorm_lam)
  have hts : Summable (fun k : ℕ => (-Complex.exp lam) ^ k / (k ! : ℂ)) :=
    (NormedSpace.expSeries_div_hasSum_exp (-Complex.exp lam)).summable
  have hexp_eq : Complex.exp (-Complex.exp lam) = ∑' k : ℕ, (-Complex.exp lam) ^ k / (k ! : ℂ) := by
    have h := congrFun (NormedSpace.exp_eq_tsum (𝕂 := ℂ) (𝔸 := ℂ)) (-Complex.exp lam)
    rw [← Complex.exp_eq_exp_ℂ] at h
    simpa [div_eq_mul_inv, mul_comm] using h
  have hpart_eq : ∑ k ∈ Finset.range (2 * M N + 1), (c k : ℂ) * (Complex.exp lam) ^ k =
      ∑ k ∈ Finset.range (2 * M N + 1), (-Complex.exp lam) ^ k / (k ! : ℂ) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    unfold c
    push_cast
    rw [div_mul_eq_mul_div, ← mul_pow]
    ring_nf
  rw [Complex.dist_eq, hexp_eq, hpart_eq]
  have hsub := hts.sum_add_tsum_nat_add (2 * M N + 1)
  have hdiff_eq : (∑' k : ℕ, (-Complex.exp lam) ^ k / (k ! : ℂ)) -
      ∑ k ∈ Finset.range (2 * M N + 1), (-Complex.exp lam) ^ k / (k ! : ℂ) =
      ∑' k : ℕ, (-Complex.exp lam) ^ (k + (2 * M N + 1)) / ((k + (2 * M N + 1))! : ℂ) := by
    rw [← hsub]
    ring
  rw [hdiff_eq]
  have hs_shift : Summable (fun k : ℕ => ‖(-Complex.exp lam) ^ (k + (2 * M N + 1)) / ((k + (2 * M N + 1))! : ℂ)‖) := by
    exact (hts.comp_injective (add_left_injective (2 * M N + 1))).norm
  have hbound : ‖∑' k : ℕ, (-Complex.exp lam) ^ (k + (2 * M N + 1)) / ((k + (2 * M N + 1))! : ℂ)‖ ≤
      ∑' k : ℕ, B ^ (k + (2 * M N + 1)) / ((k + (2 * M N + 1))! : ℝ) := by
    refine (norm_tsum_le_tsum_norm hs_shift).trans ?_
    refine Summable.tsum_le_tsum ?_ hs_shift ?_
    · intro k
      rw [norm_div, norm_pow, norm_neg, Complex.norm_natCast]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      exact pow_le_pow_left₀ (norm_nonneg _) hnorm_exp _
    · exact (Real.summable_pow_div_factorial B).comp_injective (add_left_injective (2 * M N + 1))
  exact hbound.trans_lt hN

end OMA.P_mo_369964

open OMA.P_mo_369964 in
open MeasureTheory ProbabilityTheory Filter in
open scoped Topology in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_369964.main) := by
  intro hmain
  have : ∀ N, IsProbabilityMeasure (μY N) := isProbabilityMeasure_μY
  let Ω : Type := ℕ × (ℕ → ℝ)
  let P : Measure Ω := (poissonMeasure 1).prod (Measure.infinitePi μY)
  have : IsProbabilityMeasure P := inferInstance
  let X : ℕ → Ω → ℝ := fun _ ω => (ω.1 : ℝ) - 1
  let Y : ℕ → Ω → ℝ := fun N ω => ω.2 N
  have hXm : ∀ N, Measurable (X N) := fun _ =>
    (measurable_from_top.comp measurable_fst).sub measurable_const
  have hYm : ∀ N, Measurable (Y N) := fun N =>
    (measurable_pi_apply N).comp measurable_snd
  have hmapX : ∀ N, P.map (X N) = (poissonMeasure 1).map (fun m : ℕ => (m : ℝ) - 1) := by
    intro N
    change ((poissonMeasure 1).prod (Measure.infinitePi μY)).map
      ((fun m : ℕ => (m : ℝ) - 1) ∘ Prod.fst) = _
    rw [← Measure.map_map (by fun_prop) measurable_fst, Measure.map_fst_prod, measure_univ, one_smul]
  have hmapY : ∀ N, P.map (Y N) = μY N := by
    intro N
    change ((poissonMeasure 1).prod (Measure.infinitePi μY)).map
      ((fun y : ℕ → ℝ => y N) ∘ Prod.snd) = _
    rw [← Measure.map_map (measurable_pi_apply N) measurable_snd, Measure.map_snd_prod,
      measure_univ, one_smul, infinitePi_map_eval N]
  have hpm := poisson_moments
  have hXi : ∀ N, Integrable (X N) P := by
    intro N
    change Integrable ((fun m : ℕ => (m : ℝ) - 1) ∘ Prod.fst) P
    rw [← integrable_map_measure (by fun_prop) measurable_fst.aemeasurable, Measure.map_fst_prod,
      measure_univ, one_smul]
    exact hpm.1
  have hfst_int : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
      [OpensMeasurableSpace E] [SecondCountableTopology E]
      (g : ℕ → E), ∫ ω : Ω, g ω.1 ∂P = ∫ m : ℕ, g m ∂(poissonMeasure 1) := by
    intro E _ _ _ _ _ g
    have h1 := (integral_map (μ := P) (φ := Prod.fst) (f := g)
      measurable_fst.aemeasurable Measurable.of_discrete.aestronglyMeasurable).symm
    have hfst : P.map Prod.fst = poissonMeasure 1 := by
      change ((poissonMeasure 1).prod (Measure.infinitePi μY)).map Prod.fst = poissonMeasure 1
      rw [Measure.map_fst_prod, measure_univ, one_smul]
    rwa [hfst] at h1
  have hEX : ∀ N, ∫ ω, X N ω ∂P = 0 := by
    intro N
    change ∫ ω : Ω, (fun m : ℕ => (m : ℝ) - 1) ω.1 ∂P = 0
    rw [hfst_int (fun m : ℕ => (m : ℝ) - 1)]
    exact hpm.2.1
  have hX2i : ∀ N, Integrable (fun ω => (X N ω) ^ 2) P := by
    intro N
    change Integrable ((fun m : ℕ => ((m : ℝ) - 1) ^ 2) ∘ Prod.fst) P
    rw [← integrable_map_measure (by fun_prop) measurable_fst.aemeasurable, Measure.map_fst_prod,
      measure_univ, one_smul]
    exact hpm.2.2.1
  have hEX2 : ∀ N, ∫ ω, (X N ω) ^ 2 ∂P = 1 := by
    intro N
    change ∫ ω : Ω, (fun m : ℕ => ((m : ℝ) - 1) ^ 2) ω.1 ∂P = 1
    rw [hfst_int (fun m : ℕ => ((m : ℝ) - 1) ^ 2)]
    exact hpm.2.2.2
  have hYi : ∀ N, Integrable (Y N) P := by
    intro N
    change Integrable (id ∘ Y N) P
    rw [← integrable_map_measure (by fun_prop) (hYm N).aemeasurable, hmapY N]
    exact (integral_id_μY N).1
  have hEY : ∀ N, ∫ ω, Y N ω ∂P = 0 := by
    intro N
    change ∫ ω, id (Y N ω) ∂P = 0
    rw [← integral_map (hYm N).aemeasurable (by fun_prop), hmapY N]
    exact (integral_id_μY N).2
  have hXexp : ∀ N (lam : ℂ), Integrable (fun ω => Complex.exp (lam * (X N ω : ℂ))) P := by
    intro N lam
    have hfun : (fun ω : Ω => Complex.exp (lam * (X N ω : ℂ))) =
        (fun m : ℕ => Complex.exp (lam * (((m : ℝ) - 1) : ℂ))) ∘ Prod.fst := by
      ext ω; simp [X]
    rw [hfun, ← integrable_map_measure (Measurable.of_discrete.aestronglyMeasurable)
      measurable_fst.aemeasurable, Measure.map_fst_prod, measure_univ, one_smul]
    exact (poisson_cexp lam).1
  have hYexp : ∀ N (lam : ℂ), Integrable (fun ω => Complex.exp (lam * (Y N ω : ℂ))) P := by
    intro N lam
    change Integrable ((fun x : ℝ => Complex.exp (lam * (x : ℂ))) ∘ Y N) P
    rw [← integrable_map_measure (by fun_prop) (hYm N).aemeasurable, hmapY N]
    exact (integral_cexp_μY N lam).1
  have hMGF_X : ∀ N (lam : ℂ),
      complexMGF (X N) P lam = Complex.exp (Complex.exp lam - 1 - lam) := by
    intro N lam
    unfold complexMGF
    have hfun : (fun ω : Ω => Complex.exp (lam * (X N ω : ℂ))) =
        fun ω => (fun m : ℕ => Complex.exp (lam * (((m : ℝ) - 1) : ℂ))) ω.1 := by
      ext ω; simp [X]
    rw [hfun, hfst_int (fun m : ℕ => Complex.exp (lam * (((m : ℝ) - 1) : ℂ)))]
    exact (poisson_cexp lam).2
  have hMGF_Y : ∀ N (lam : ℂ),
      complexMGF (Y N) P lam =
        ((Z (M N) : ℂ)⁻¹) *
          Complex.exp ((vSeq N : ℂ) * lam ^ 2 / 2 + (muShift (M N) : ℂ) * lam) *
          ∑ k ∈ Finset.range (2 * M N + 1), (c k : ℂ) * (Complex.exp lam) ^ k := by
    intro N lam
    unfold complexMGF
    have hg_meas : AEStronglyMeasurable (fun x : ℝ => Complex.exp (lam * (x : ℂ))) (P.map (Y N)) :=
      Continuous.aestronglyMeasurable (by fun_prop)
    change ∫ ω, (fun x : ℝ => Complex.exp (lam * (x : ℂ))) (Y N ω) ∂P = _
    rw [← integral_map (hYm N).aemeasurable hg_meas, hmapY N]
    exact (integral_cexp_μY N lam).2
  have hconv : ∀ K : Set ℂ, IsCompact K →
      TendstoUniformlyOn
        (fun N (lam : ℂ) =>
          complexMGF (X N) P lam * complexMGF (Y N) P lam *
            Complex.exp (-((aSeq N : ℂ) ^ 2 * lam ^ 2 / 2)))
        (fun _ => (1 : ℂ)) atTop K := by
    intro K hK
    have hprod_eq : ∀ N (lam : ℂ),
        complexMGF (X N) P lam * complexMGF (Y N) P lam *
          Complex.exp (-((aSeq N : ℂ) ^ 2 * lam ^ 2 / 2)) =
        (Complex.exp (Complex.exp lam - 1) * (Z (M N) : ℂ)⁻¹) *
          Complex.exp (lam * ((muShift (M N) : ℂ) - 1)) *
          (∑ k ∈ Finset.range (2 * M N + 1), (c k : ℂ) * (Complex.exp lam) ^ k) := by
      intro N lam
      rw [hMGF_X N, hMGF_Y N]
      have hv_real : (vSeq N : ℝ) = (aSeq N) ^ 2 := rfl
      have hv : (vSeq N : ℂ) = (aSeq N : ℂ) ^ 2 := by
        rw [hv_real, Complex.ofReal_pow]
      rw [hv]
      have h1 : Complex.exp (Complex.exp lam - 1 - lam) *
          (((Z (M N) : ℂ)⁻¹) *
            Complex.exp ((aSeq N : ℂ) ^ 2 * lam ^ 2 / 2 + (muShift (M N) : ℂ) * lam) *
            ∑ k ∈ Finset.range (2 * M N + 1), (c k : ℂ) * (Complex.exp lam) ^ k) *
          Complex.exp (-((aSeq N : ℂ) ^ 2 * lam ^ 2 / 2)) =
          (Z (M N) : ℂ)⁻¹ *
            (Complex.exp (Complex.exp lam - 1 - lam) *
              Complex.exp ((aSeq N : ℂ) ^ 2 * lam ^ 2 / 2 + (muShift (M N) : ℂ) * lam) *
              Complex.exp (-((aSeq N : ℂ) ^ 2 * lam ^ 2 / 2))) *
            ∑ k ∈ Finset.range (2 * M N + 1), (c k : ℂ) * (Complex.exp lam) ^ k := by ring
      rw [h1, ← Complex.exp_add, ← Complex.exp_add]
      have hexp : (Complex.exp lam - 1 - lam) +
          ((aSeq N : ℂ) ^ 2 * lam ^ 2 / 2 + (muShift (M N) : ℂ) * lam) +
          (-((aSeq N : ℂ) ^ 2 * lam ^ 2 / 2)) =
          (Complex.exp lam - 1) + lam * ((muShift (M N) : ℂ) - 1) := by ring
      rw [hexp, Complex.exp_add]
      ring
    simp_rw [hprod_eq]
    obtain ⟨R0, hR0⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
    let R : ℝ := max R0 0
    have hR : K ⊆ Metric.closedBall 0 R :=
      hR0.trans (Metric.closedBall_subset_closedBall (le_max_left _ _))
    have hR_nonneg : 0 ≤ R := le_max_right _ _
    have hpoly := tendstoUniformlyOn_poly_exp K hK
    have hZ_inv : Tendsto (fun N => (Z (M N) : ℂ)⁻¹) atTop (𝓝 (Real.exp 1 : ℂ)) := by
      have hc : Tendsto (fun N => ((Z (M N) : ℝ) : ℂ)) atTop (𝓝 ((Real.exp (-1) : ℝ) : ℂ)) :=
        Complex.continuous_ofReal.continuousAt.tendsto.comp Z_tendsto
      have hne : ((Real.exp (-1) : ℝ) : ℂ) ≠ 0 := by
        exact_mod_cast (Real.exp_pos (-1)).ne'
      have hinv := hc.inv₀ hne
      have heq : ((Real.exp (-1) : ℝ) : ℂ)⁻¹ = (Real.exp 1 : ℂ) := by
        rw [← Complex.ofReal_inv, ← Real.exp_neg, neg_neg]
      rwa [heq] at hinv
    have hmu_sub : Tendsto (fun N => ((muShift (M N) : ℂ) - 1)) atTop (𝓝 0) := by
      have hc : Tendsto (fun N => ((muShift (M N) : ℝ) : ℂ)) atTop (𝓝 ((1 : ℝ) : ℂ)) :=
        Complex.continuous_ofReal.continuousAt.tendsto.comp muShift_tendsto
      simpa using hc.sub_const (1 : ℂ)
    rw [Metric.tendstoUniformlyOn_iff] at hpoly ⊢
    intro ε hε
    let M1 : ℝ := Real.exp (Real.exp R - 1)
    let M2 : ℝ := Real.exp (Real.exp R)
    let M3 : ℝ := Real.exp 1 + 1
    have hM1 : 0 < M1 := Real.exp_pos _
    have hM2 : 0 < M2 := Real.exp_pos _
    have hM3 : 0 < M3 := by positivity
    -- Bound each piece uniformly on K
    have hev_Z : ∀ᶠ N in atTop, ‖(Z (M N) : ℂ)⁻¹ - (Real.exp 1 : ℂ)‖ < ε / (4 * M1 * M2 + 1) ∧
        ‖(Z (M N) : ℂ)⁻¹‖ ≤ M3 := by
      have h1 := hZ_inv.eventually (Metric.ball_mem_nhds _ (by positivity : 0 < ε / (4 * M1 * M2 + 1)))
      have h2 := hZ_inv.eventually (Metric.ball_mem_nhds _ (by norm_num : (0 : ℝ) < 1))
      filter_upwards [h1, h2] with N hN1 hN2
      rw [Complex.dist_eq] at hN1 hN2
      refine ⟨hN1, ?_⟩
      have htri : ‖(Z (M N) : ℂ)⁻¹‖ ≤ ‖(Real.exp 1 : ℂ)‖ + ‖(Z (M N) : ℂ)⁻¹ - (Real.exp 1 : ℂ)‖ := by
        simpa using norm_le_norm_add_norm_sub' (Z (M N) : ℂ)⁻¹ (Real.exp 1 : ℂ)
      have hnorm_e : ‖(Real.exp 1 : ℂ)‖ = Real.exp 1 := by
        rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos 1).le]
      linarith
    have hev_mu : ∀ᶠ N in atTop,
        R * ‖(muShift (M N) : ℂ) - 1‖ < min 1 (ε / (8 * M1 * M2 * M3 + 1)) := by
      have ht : Tendsto (fun N => R * ‖(muShift (M N) : ℂ) - 1‖) atTop (𝓝 0) := by
        simpa using (tendsto_const_nhds (x := R)).mul hmu_sub.norm
      exact ht.eventually (gt_mem_nhds (by positivity))
    have hev_poly := hpoly (ε / (4 * M1 * M3 * 3 + 1)) (by positivity)
    filter_upwards [hev_Z, hev_mu, hev_poly] with N ⟨hZN, hZbd⟩ hmuN hpolyN lam hlam
    have hnorm_lam : ‖lam‖ ≤ R := by
      have := hR hlam
      rwa [Metric.mem_closedBall, dist_zero_right] at this
    have hA_bd : ‖Complex.exp (Complex.exp lam - 1)‖ ≤ M1 := by
      rw [Complex.norm_exp]
      apply Real.exp_le_exp.mpr
      have hre : (Complex.exp lam - 1).re ≤ Real.exp R - 1 := by
        simp only [Complex.sub_re, Complex.one_re]
        have hle1 : (Complex.exp lam).re ≤ Real.exp R := by
          refine (Complex.re_le_norm (Complex.exp lam)).trans ?_
          rw [Complex.norm_exp]
          exact Real.exp_le_exp.mpr ((Complex.re_le_norm lam).trans hnorm_lam)
        linarith
      exact hre
    have hC_bd : ‖Complex.exp (-Complex.exp lam)‖ ≤ M2 := by
      rw [Complex.norm_exp]
      apply Real.exp_le_exp.mpr
      have hre : (-Complex.exp lam).re ≤ Real.exp R := by
        rw [Complex.neg_re]
        have h1 : -(Complex.exp lam).re ≤ ‖Complex.exp lam‖ := by
          have := Complex.abs_re_le_norm (Complex.exp lam)
          linarith [(abs_le.mp this).1]
        have h2 : ‖Complex.exp lam‖ ≤ Real.exp R := by
          rw [Complex.norm_exp]
          exact Real.exp_le_exp.mpr ((Complex.re_le_norm lam).trans hnorm_lam)
        linarith
      exact hre
    have hmu_norm : ‖lam * ((muShift (M N) : ℂ) - 1)‖ ≤ min 1 (ε / (8 * M1 * M2 * M3 + 1)) := by
      rw [norm_mul]
      exact (mul_le_mul_of_nonneg_right hnorm_lam (norm_nonneg _)).trans hmuN.le
    have hexp_mu_diff : ‖Complex.exp (lam * ((muShift (M N) : ℂ) - 1)) - 1‖ ≤
        2 * (ε / (8 * M1 * M2 * M3 + 1)) := by
      have h1 := Complex.norm_exp_sub_one_le (x := lam * ((muShift (M N) : ℂ) - 1))
        (hmu_norm.trans (min_le_left _ _))
      have h2 := hmu_norm.trans (min_le_right _ _)
      linarith
    have hexp_mu_bd : ‖Complex.exp (lam * ((muShift (M N) : ℂ) - 1))‖ ≤ 3 := by
      have h1 := Complex.norm_exp_sub_one_le (x := lam * ((muShift (M N) : ℂ) - 1))
        (hmu_norm.trans (min_le_left _ _))
      have h3 : ‖Complex.exp (lam * ((muShift (M N) : ℂ) - 1))‖ ≤
          1 + ‖Complex.exp (lam * ((muShift (M N) : ℂ) - 1)) - 1‖ := by
        simpa using norm_le_norm_add_norm_sub' (Complex.exp (lam * ((muShift (M N) : ℂ) - 1))) 1
      have h4 : 2 * ‖lam * ((muShift (M N) : ℂ) - 1)‖ ≤ 2 := by
        have := hmu_norm.trans (min_le_left _ _)
        linarith
      linarith
    have hid : Complex.exp (Complex.exp lam - 1) * (Real.exp 1 : ℂ) * Complex.exp (-Complex.exp lam) = 1 := by
      rw [Complex.ofReal_exp, Complex.ofReal_one, ← Complex.exp_add, ← Complex.exp_add]
      have : Complex.exp lam - 1 + 1 + -Complex.exp lam = 0 := by ring
      rw [this, Complex.exp_zero]
    let A := Complex.exp (Complex.exp lam - 1)
    let zN := (Z (M N) : ℂ)⁻¹
    let z0 := (Real.exp 1 : ℂ)
    let eN := Complex.exp (lam * ((muShift (M N) : ℂ) - 1))
    let pN := ∑ k ∈ Finset.range (2 * M N + 1), (c k : ℂ) * (Complex.exp lam) ^ k
    let p0 := Complex.exp (-Complex.exp lam)
    have hsplit_id : A * zN * eN * pN - 1 =
        A * zN * eN * (pN - p0) + A * zN * (eN - 1) * p0 + A * (zN - z0) * p0 := by
      calc A * zN * eN * pN - 1
          = A * zN * eN * pN - A * z0 * p0 := by rw [hid]
        _ = A * zN * eN * (pN - p0) + A * zN * (eN - 1) * p0 + A * (zN - z0) * p0 := by ring
    have hpoly_lam := hpolyN lam hlam
    rw [dist_comm, Complex.dist_eq] at hpoly_lam
    rw [dist_comm, Complex.dist_eq]
    have h_eq : Complex.exp (Complex.exp lam - 1) * (Z (M N) : ℂ)⁻¹ *
        Complex.exp (lam * ((muShift (M N) : ℂ) - 1)) *
        ∑ k ∈ Finset.range (2 * M N + 1), (c k : ℂ) * (Complex.exp lam) ^ k = A * zN * eN * pN := rfl
    rw [h_eq, hsplit_id]
    have ht1 : ‖A * zN * eN * (pN - p0)‖ < ε / 3 := by
      rw [norm_mul, norm_mul, norm_mul]
      have hle : ‖A‖ * ‖zN‖ * ‖eN‖ * ‖pN - p0‖ ≤ M1 * M3 * 3 * ‖pN - p0‖ := by gcongr
      have hlt : M1 * M3 * 3 * ‖pN - p0‖ < M1 * M3 * 3 * (ε / (4 * M1 * M3 * 3 + 1)) := by
        gcongr
      have hlt2 : M1 * M3 * 3 * (ε / (4 * M1 * M3 * 3 + 1)) < ε / 3 := by
        rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) (by norm_num)]
        nlinarith
      exact hle.trans_lt (hlt.trans hlt2)
    have ht2 : ‖A * zN * (eN - 1) * p0‖ < ε / 3 := by
      rw [norm_mul, norm_mul, norm_mul]
      have hle : ‖A‖ * ‖zN‖ * ‖eN - 1‖ * ‖p0‖ ≤ M1 * M3 * (2 * (ε / (8 * M1 * M2 * M3 + 1))) * M2 := by
        gcongr
      have hlt : M1 * M3 * (2 * (ε / (8 * M1 * M2 * M3 + 1))) * M2 < ε / 3 := by
        have heq : M1 * M3 * (2 * (ε / (8 * M1 * M2 * M3 + 1))) * M2 =
            (2 * M1 * M2 * M3 * ε) / (8 * M1 * M2 * M3 + 1) := by ring
        rw [heq, div_lt_div_iff₀ (by positivity) (by norm_num)]
        nlinarith [mul_pos (mul_pos hM1 hM2) hM3]
      exact hle.trans_lt hlt
    have ht3 : ‖A * (zN - z0) * p0‖ < ε / 3 := by
      rw [norm_mul, norm_mul]
      have hle : ‖A‖ * ‖zN - z0‖ * ‖p0‖ ≤ M1 * ‖zN - z0‖ * M2 := by gcongr
      have hlt : M1 * ‖zN - z0‖ * M2 < M1 * (ε / (4 * M1 * M2 + 1)) * M2 := by gcongr
      have hlt2 : M1 * (ε / (4 * M1 * M2 + 1)) * M2 < ε / 3 := by
        have heq : M1 * (ε / (4 * M1 * M2 + 1)) * M2 = (M1 * M2 * ε) / (4 * M1 * M2 + 1) := by ring
        rw [heq, div_lt_div_iff₀ (by positivity) (by norm_num)]
        nlinarith [mul_pos hM1 hM2]
      exact hle.trans_lt (hlt.trans hlt2)
    calc ‖A * zN * eN * (pN - p0) + A * zN * (eN - 1) * p0 + A * (zN - z0) * p0‖
        ≤ ‖A * zN * eN * (pN - p0) + A * zN * (eN - 1) * p0‖ + ‖A * (zN - z0) * p0‖ := norm_add_le _ _
      _ ≤ ‖A * zN * eN * (pN - p0)‖ + ‖A * zN * (eN - 1) * p0‖ + ‖A * (zN - z0) * p0‖ := by
          linarith [norm_add_le (A * zN * eN * (pN - p0)) (A * zN * (eN - 1) * p0)]
      _ < ε / 3 + ε / 3 + ε / 3 := by linarith
      _ = ε := by ring
  have hdis := hmain Ω P X Y aSeq hXm hYm hXi hYi hX2i hXexp hYexp hEX hEY hEX2 hconv
  let f : BoundedContinuousFunction ℝ ℝ :=
    ⟨⟨fun x => Real.cos (2 * Real.pi * x), by fun_prop⟩, 2, fun x y => by
      have hx : |Real.cos (2 * Real.pi * x)| ≤ 1 := Real.abs_cos_le_one _
      have hy : |Real.cos (2 * Real.pi * y)| ≤ 1 := Real.abs_cos_le_one _
      rw [Real.dist_eq]
      linarith [abs_sub (Real.cos (2 * Real.pi * x)) (Real.cos (2 * Real.pi * y))]⟩
  have hf_lim := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hdis f
  have hLHS : ∀ N, ∫ x, f x ∂((ProbabilityMeasure.map ⟨P, inferInstance⟩ (hXm N).aemeasurable :
      ProbabilityMeasure ℝ) : Measure ℝ) = 1 := by
    intro N
    change ∫ x, f x ∂(P.map (X N)) = 1
    rw [hmapX N, integral_map (by fun_prop) (f.continuous.aestronglyMeasurable)]
    have hcos : (fun m : ℕ => f ((m : ℝ) - 1)) = fun _ => (1 : ℝ) := by
      ext m
      change Real.cos (2 * Real.pi * ((m : ℝ) - 1)) = 1
      have harg : 2 * Real.pi * ((m : ℝ) - 1) = (((m : ℤ) - 1 : ℤ) : ℝ) * (2 * Real.pi) := by
        push_cast; ring
      rw [harg, Real.cos_int_mul_two_pi]
    rw [hcos]
    simp
  have hRHS : ∫ x, f x ∂((⟨gaussianReal 0 1, inferInstance⟩ : ProbabilityMeasure ℝ) : Measure ℝ) =
      Real.exp (-(2 * Real.pi) ^ 2 / 2) := by
    change ∫ x, Real.cos (2 * Real.pi * x) ∂(gaussianReal 0 1) = _
    have hcf := charFun_gaussianReal (μ := 0) (v := 1) (2 * Real.pi)
    have hre : (charFun (gaussianReal 0 1) (2 * Real.pi)).re =
        ∫ x, Real.cos (2 * Real.pi * x) ∂(gaussianReal 0 1) := by
      rw [charFun_apply_real, ← RCLike.re_eq_complex_re, ← integral_re]
      · refine integral_congr_ae (ae_of_all _ fun x => ?_)
        change (Complex.exp ((2 * Real.pi : ℝ) * (x : ℂ) * Complex.I)).re = Real.cos (2 * Real.pi * x)
        rw [show (2 * Real.pi : ℝ) * (x : ℂ) * Complex.I = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I by
            push_cast; ring]
        exact Complex.exp_ofReal_mul_I_re _
      · rw [← integrable_norm_iff (by fun_prop)]
        have hnorm1 : (fun x : ℝ => ‖Complex.exp ((2 * Real.pi : ℝ) * (x : ℂ) * Complex.I)‖) =
            fun _ => (1 : ℝ) := by
          ext x
          rw [show (2 * Real.pi : ℝ) * (x : ℂ) * Complex.I = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I by
            push_cast; ring]
          exact Complex.norm_exp_ofReal_mul_I _
        rw [hnorm1]
        exact integrable_const 1
    rw [← hre, hcf]
    simp only [Complex.ofReal_zero, mul_zero, NNReal.coe_one, Complex.ofReal_one, one_mul,
      zero_mul, zero_sub]
    rw [← Complex.ofReal_pow, ← Complex.ofReal_ofNat, ← Complex.ofReal_div,
      ← Complex.ofReal_neg, ← Complex.ofReal_exp, Complex.ofReal_re, neg_div]
  change Tendsto (fun i => ∫ x, f x ∂(P.map (X i))) atTop
    (𝓝 (∫ x, f x ∂(gaussianReal 0 1))) at hf_lim
  have hLHS' : ∀ N, ∫ x, f x ∂(P.map (X N)) = 1 := hLHS
  have hRHS' : ∫ x, f x ∂(gaussianReal 0 1) = Real.exp (-(2 * Real.pi) ^ 2 / 2) := hRHS
  simp_rw [hLHS', hRHS'] at hf_lim
  have heq : (1 : ℝ) = Real.exp (-(2 * Real.pi) ^ 2 / 2) :=
    tendsto_nhds_unique tendsto_const_nhds hf_lim
  have hlt : Real.exp (-(2 * Real.pi) ^ 2 / 2) < 1 := by
    rw [Real.exp_lt_one_iff]
    have hpos : 0 < (2 * Real.pi) ^ 2 / 2 := by
      have hpi := Real.pi_pos
      positivity
    linarith
  linarith
