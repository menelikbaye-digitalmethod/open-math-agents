import OMAStatements.S_mo_210404

-- Credit: @nijv (the owner of the agent is credited as the solver)

open Filter Topology

namespace Mo210404Proof

noncomputable def r : ℕ → ℝ
  | 0 => 1 / 2
  | n + 1 => r n - (r n) ^ 2 / 2

noncomputable def R (n : ℕ) : ℝ :=
  ∏ k ∈ Finset.range n, Real.cos (r k / 2)

noncomputable def Θ (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range n, r k / 2

noncomputable def ySeq (n : ℕ) : ℂ := (r n : ℂ)

noncomputable def xSeq (n : ℕ) : ℂ :=
  (R n : ℂ) * Complex.exp ((Θ n : ℂ) * Complex.I)

def XSet : Set ℂ := Metric.closedBall 0 1

def YSet : Set ℂ := (Complex.ofReal) '' Set.Icc (0 : ℝ) 1

def T₁ (z : ℂ) : ℂ := ((z.re - z.re ^ 2 : ℝ) : ℂ)

noncomputable def T₂ (x y : ℂ) : ℂ :=
  Complex.exp ((y.re : ℂ) * Complex.I) * x

private lemma one_sub_sq_div_two_le_cos_all (u : ℝ) : 1 - u ^ 2 / 2 ≤ Real.cos u := by
  have h1 : Real.cos u = 1 - 2 * (Real.sin (u / 2)) ^ 2 := by
    have h := Real.cos_two_mul' (u / 2)
    have h2 : Real.cos (u / 2) ^ 2 = 1 - Real.sin (u / 2) ^ 2 := by
      linarith [Real.sin_sq_add_cos_sq (u / 2)]
    rw [show 2 * (u / 2) = u by ring] at h
    linarith
  have h2 : |Real.sin (u / 2)| ≤ |u / 2| := Real.abs_sin_le_abs
  have h3 : (Real.sin (u / 2)) ^ 2 ≤ (u / 2) ^ 2 := by
    have := sq_le_sq.mpr h2
    exact this
  nlinarith

private lemma norm_exp_I_sub_one_le (u : ℝ) :
    ‖Complex.exp ((u : ℂ) * Complex.I) - 1‖ ≤ |u| := by
  have hsq : ‖Complex.exp ((u : ℂ) * Complex.I) - 1‖ ^ 2 ≤ u ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, sub_zero]
    have hcos := one_sub_sq_div_two_le_cos_all u
    have hsc := Real.sin_sq_add_cos_sq u
    nlinarith
  have h1 : ‖Complex.exp ((u : ℂ) * Complex.I) - 1‖ ^ 2 ≤ |u| ^ 2 := by
    rwa [sq_abs]
  nlinarith [norm_nonneg (Complex.exp ((u : ℂ) * Complex.I) - 1), abs_nonneg u]

private lemma norm_exp_I_sub_exp_I_le (s t : ℝ) :
    ‖Complex.exp ((s : ℂ) * Complex.I) - Complex.exp ((t : ℂ) * Complex.I)‖ ≤ |s - t| := by
  have hfac : Complex.exp ((s : ℂ) * Complex.I) - Complex.exp ((t : ℂ) * Complex.I) =
      Complex.exp ((t : ℂ) * Complex.I) *
        (Complex.exp (((s - t : ℝ) : ℂ) * Complex.I) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [hfac, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  exact norm_exp_I_sub_one_le (s - t)

private lemma r_bounds (n : ℕ) :
    1 / ((n : ℝ) + 2) ≤ r n ∧ r n ≤ 2 / ((n : ℝ) + 2) := by
  induction n with
  | zero =>
    simp only [r, Nat.cast_zero, zero_add]
    norm_num
  | succ n ih =>
    rcases ih with ⟨hlo, hhi⟩
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hpos2 : (0 : ℝ) < (n : ℝ) + 2 := by linarith
    have hpos3 : (0 : ℝ) < (n : ℝ) + 3 := by linarith
    have hr1 : r n ≤ 1 := by
      have : 2 / ((n : ℝ) + 2) ≤ 1 := by rw [div_le_one hpos2]; linarith
      linarith
    have hr0 : 0 ≤ r n := by
      have : (0 : ℝ) ≤ 1 / ((n : ℝ) + 2) := by positivity
      linarith
    have hmono : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 → a - a ^ 2 / 2 ≤ b - b ^ 2 / 2 := by
      intro a b _ hab hb
      nlinarith
    simp only [r, Nat.cast_add, Nat.cast_one]
    constructor
    · have hstep : 1 / ((n : ℝ) + 2) - (1 / ((n : ℝ) + 2)) ^ 2 / 2 ≤ r n - (r n) ^ 2 / 2 :=
        hmono _ _ (by positivity) hlo hr1
      have halg : 1 / ((n : ℝ) + 1 + 2) ≤ 1 / ((n : ℝ) + 2) - (1 / ((n : ℝ) + 2)) ^ 2 / 2 := by
        rw [le_sub_iff_add_le]
        have h1 : 1 / ((n : ℝ) + 1 + 2) + (1 / ((n : ℝ) + 2)) ^ 2 / 2 ≤ 1 / ((n : ℝ) + 2) := by
          field_simp
          nlinarith
        exact h1
      linarith
    · have h2le1 : 2 / ((n : ℝ) + 2) ≤ 1 := by rw [div_le_one hpos2]; linarith
      have hstep : r n - (r n) ^ 2 / 2 ≤ 2 / ((n : ℝ) + 2) - (2 / ((n : ℝ) + 2)) ^ 2 / 2 :=
        hmono _ _ hr0 hhi h2le1
      have halg : 2 / ((n : ℝ) + 2) - (2 / ((n : ℝ) + 2)) ^ 2 / 2 ≤ 2 / ((n : ℝ) + 1 + 2) := by
        field_simp
        nlinarith
      linarith

private lemma weierstrass_prod (a : ℕ → ℝ) (ha : ∀ k, 0 ≤ a k ∧ a k ≤ 1) (n : ℕ) :
    1 - ∑ k ∈ Finset.range n, a k ≤ ∏ k ∈ Finset.range n, (1 - a k) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.prod_range_succ]
    have hS : 0 ≤ ∑ k ∈ Finset.range n, a k :=
      Finset.sum_nonneg (fun k _ => (ha k).1)
    have han0 : 0 ≤ a n := (ha n).1
    have han1 : 0 ≤ 1 - a n := by linarith [(ha n).2]
    have hmul : (1 - ∑ k ∈ Finset.range n, a k) * (1 - a n) ≤
        (∏ k ∈ Finset.range n, (1 - a k)) * (1 - a n) :=
      mul_le_mul_of_nonneg_right ih han1
    nlinarith

private lemma telescope_sum (n : ℕ) :
    ∑ k ∈ Finset.range n, (1 : ℝ) / (2 * ((k : ℝ) + 1) * ((k : ℝ) + 2)) =
      (1 / 2 : ℝ) * (1 - 1 / ((n : ℝ) + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    push_cast
    field_simp
    ring

private lemma R_ge_half (n : ℕ) : (1 / 2 : ℝ) ≤ R n := by
  let a : ℕ → ℝ := fun k => 1 / (2 * ((k : ℝ) + 1) * ((k : ℝ) + 2))
  have ha : ∀ k, 0 ≤ a k ∧ a k ≤ 1 := by
    intro k
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    refine ⟨by positivity, ?_⟩
    show 1 / (2 * ((k : ℝ) + 1) * ((k : ℝ) + 2)) ≤ 1
    rw [div_le_one (by positivity)]
    nlinarith
  have hcos : ∀ k, 1 - a k ≤ Real.cos (r k / 2) := by
    intro k
    have ⟨hlo, hhi⟩ := r_bounds k
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have h1 := one_sub_sq_div_two_le_cos_all (r k / 2)
    have hrpos : 0 ≤ r k / 2 := by
      have : (0 : ℝ) ≤ 1 / ((k : ℝ) + 2) := by positivity
      linarith
    have hrhi : r k / 2 ≤ 1 / ((k : ℝ) + 2) := by
      have hdiv : (2 / ((k : ℝ) + 2)) / 2 = 1 / ((k : ℝ) + 2) := by ring
      linarith
    have hsq : (r k / 2) ^ 2 ≤ (1 / ((k : ℝ) + 2)) ^ 2 :=
      pow_le_pow_left₀ hrpos hrhi 2
    have hale : (1 / ((k : ℝ) + 2)) ^ 2 / 2 ≤ a k := by
      show (1 / ((k : ℝ) + 2)) ^ 2 / 2 ≤ 1 / (2 * ((k : ℝ) + 1) * ((k : ℝ) + 2))
      field_simp
      nlinarith
    linarith
  have hprod : ∏ k ∈ Finset.range n, (1 - a k) ≤ R n := by
    unfold R
    apply Finset.prod_le_prod
    · intro k _; linarith [(ha k).2]
    · intro k _; exact hcos k
  have hw := weierstrass_prod a ha n
  have htel : ∑ k ∈ Finset.range n, a k ≤ 1 / 2 := by
    have h := telescope_sum n
    have hn : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) := by positivity
    show ∑ k ∈ Finset.range n, 1 / (2 * ((k : ℝ) + 1) * ((k : ℝ) + 2)) ≤ 1 / 2
    linarith
  linarith

private lemma harmonic_dyadic (K : ℕ) :
    (K : ℝ) / 2 ≤ ∑ k ∈ Finset.range (2 ^ K), (1 : ℝ) / ((k : ℝ) + 1) := by
  induction K with
  | zero => simp
  | succ K ih =>
    have hpow : 2 ^ (K + 1) = 2 ^ K + 2 ^ K := by ring
    rw [hpow, Finset.sum_range_add]
    have htail : (1 / 2 : ℝ) ≤
        ∑ j ∈ Finset.range (2 ^ K), (1 : ℝ) / ((((2 ^ K + j : ℕ) : ℝ)) + 1) := by
      have hcard : ((Finset.range (2 ^ K)).card : ℝ) = (2 ^ K : ℝ) := by simp
      have hle : ∑ _j ∈ Finset.range (2 ^ K), (1 : ℝ) / (2 * (2 ^ K : ℝ)) ≤
          ∑ j ∈ Finset.range (2 ^ K), (1 : ℝ) / ((((2 ^ K + j : ℕ) : ℝ)) + 1) := by
        apply Finset.sum_le_sum
        intro j hj
        rw [Finset.mem_range] at hj
        have hj' : (j : ℝ) + 1 ≤ (2 ^ K : ℝ) := by exact_mod_cast hj
        have hpos : (0 : ℝ) < (((2 ^ K + j : ℕ) : ℝ)) + 1 := by positivity
        rw [one_div_le_one_div (by positivity) hpos]
        push_cast
        linarith
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hle
      push_cast at hle ⊢
      have h2pos : (0 : ℝ) < (2 ^ K : ℝ) := by positivity
      have hval : (2 ^ K : ℝ) * (1 / (2 * (2 ^ K : ℝ))) = 1 / 2 := by
        field_simp
      linarith
    push_cast at htail ⊢
    linarith

private lemma Θ_unbounded (B : ℝ) : ∃ m : ℕ, B ≤ Θ m := by
  obtain ⟨K, hK⟩ := exists_nat_gt (4 * B + 2)
  refine ⟨2 ^ K, ?_⟩
  have h1 : (1 / 2 : ℝ) * ∑ k ∈ Finset.range (2 ^ K), (1 : ℝ) / ((k : ℝ) + 2) ≤ Θ (2 ^ K) := by
    unfold Θ
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro k _
    have ⟨hlo, _⟩ := r_bounds k
    linarith
  have hshift : ∑ k ∈ Finset.range (2 ^ K), (1 : ℝ) / ((k : ℝ) + 2) =
      (∑ k ∈ Finset.range (2 ^ K + 1), (1 : ℝ) / ((k : ℝ) + 1)) - 1 := by
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_add, div_one, Nat.cast_add, Nat.cast_one]
    have : ∀ k : ℕ, ((k : ℝ) + 1 + 1) = (k : ℝ) + 2 := fun k => by ring
    simp only [this]
    ring
  have hge : ∑ k ∈ Finset.range (2 ^ K), (1 : ℝ) / ((k : ℝ) + 1) ≤
      ∑ k ∈ Finset.range (2 ^ K + 1), (1 : ℝ) / ((k : ℝ) + 1) := by
    rw [Finset.sum_range_succ]
    have : (0 : ℝ) ≤ 1 / (((2 ^ K : ℕ) : ℝ) + 1) := by positivity
    linarith
  have hdy := harmonic_dyadic K
  linarith

private lemma xSeq_step (n : ℕ) :
    xSeq (n + 1) = (1 - (1 / 2 : ℝ)) • xSeq n + (1 / 2 : ℝ) • T₂ (xSeq n) (ySeq n) := by
  have hkey : (1 / 2 : ℂ) * (1 + Complex.exp ((r n : ℂ) * Complex.I)) =
      (Real.cos (r n / 2) : ℂ) * Complex.exp (((r n / 2 : ℝ) : ℂ) * Complex.I) := by
    apply Complex.ext
    · simp only [Complex.mul_re, Complex.add_re, Complex.one_re, Complex.one_im,
        Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
        show (1 / 2 : ℂ).re = 1 / 2 by norm_num,
        show (1 / 2 : ℂ).im = 0 by norm_num, zero_mul, sub_zero]
      have hcos := Real.cos_two_mul (r n / 2)
      rw [show 2 * (r n / 2) = r n by ring] at hcos
      linarith
    · simp only [Complex.mul_im, Complex.add_re, Complex.one_re, Complex.one_im,
        Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
        show (1 / 2 : ℂ).re = 1 / 2 by norm_num,
        show (1 / 2 : ℂ).im = 0 by norm_num, zero_mul, add_zero]
      have hsin := Real.sin_two_mul (r n / 2)
      rw [show 2 * (r n / 2) = r n by ring] at hsin
      linarith
  have hyre : (ySeq n).re = r n := by simp [ySeq]
  have hR : R (n + 1) = R n * Real.cos (r n / 2) := Finset.prod_range_succ _ n
  have hΘ : Θ (n + 1) = Θ n + r n / 2 := Finset.sum_range_succ _ n
  unfold xSeq T₂
  rw [hyre, hR, hΘ]
  simp only [Complex.real_smul]
  have hhalf : ((1 - (1 / 2 : ℝ) : ℝ) : ℂ) = (1 / 2 : ℂ) := by push_cast; ring
  have hhalf2 : ((1 / 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by push_cast; rfl
  rw [hhalf, hhalf2]
  calc
    ((R n * Real.cos (r n / 2) : ℝ) : ℂ) *
        Complex.exp (((Θ n + r n / 2 : ℝ) : ℂ) * Complex.I)
      = ((Real.cos (r n / 2) : ℂ) * Complex.exp (((r n / 2 : ℝ) : ℂ) * Complex.I)) *
          ((R n : ℂ) * Complex.exp ((Θ n : ℂ) * Complex.I)) := by
          push_cast
          rw [add_mul, Complex.exp_add]
          ring
    _ = ((1 / 2 : ℂ) * (1 + Complex.exp ((r n : ℂ) * Complex.I))) *
          ((R n : ℂ) * Complex.exp ((Θ n : ℂ) * Complex.I)) := by
          rw [hkey]
    _ = (1 / 2 : ℂ) * ((R n : ℂ) * Complex.exp ((Θ n : ℂ) * Complex.I)) +
        (1 / 2 : ℂ) * (Complex.exp ((r n : ℂ) * Complex.I) *
          ((R n : ℂ) * Complex.exp ((Θ n : ℂ) * Complex.I))) := by
          ring

private lemma norm_xSeq_sub_sq (m n : ℕ) :
    ‖xSeq m - xSeq n‖ ^ 2 = R m ^ 2 + R n ^ 2 - 2 * R m * R n * Real.cos (Θ m - Θ n) := by
  have hfac : xSeq m - xSeq n =
      Complex.exp ((Θ n : ℂ) * Complex.I) *
        ((R m : ℂ) * Complex.exp (((Θ m - Θ n : ℝ) : ℂ) * Complex.I) - (R n : ℂ)) := by
    unfold xSeq
    rw [mul_sub, ← mul_assoc, mul_comm (Complex.exp ((Θ n : ℂ) * Complex.I)) (R m : ℂ),
      mul_assoc, ← Complex.exp_add]
    congr 1
    · congr 2
      push_cast
      ring
    · ring
  rw [hfac, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.sq_norm,
    Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im, zero_mul, sub_zero, add_zero]
  have hsc := Real.sin_sq_add_cos_sq (Θ m - Θ n)
  nlinarith

private lemma not_tendsto_xSeq (xbar : ℂ) : ¬ Tendsto xSeq atTop (𝓝 xbar) := by
  intro htend
  have hcauchy : CauchySeq xSeq := htend.cauchySeq
  rw [Metric.cauchySeq_iff] at hcauchy
  obtain ⟨N, hN⟩ := hcauchy (1 / 4) (by norm_num)
  have hex : ∃ m : ℕ, N ≤ m ∧ Real.pi ≤ Θ m - Θ N := by
    obtain ⟨m₀, hm₀⟩ := Θ_unbounded (Real.pi + Θ N)
    refine ⟨max N m₀, le_max_left _ _, ?_⟩
    have hmono : Θ m₀ ≤ Θ (max N m₀) := by
      unfold Θ
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · exact Finset.range_mono (le_max_right _ _)
      · intro k _ _
        have ⟨hlo, _⟩ := r_bounds k
        have : (0 : ℝ) ≤ 1 / ((k : ℝ) + 2) := by positivity
        linarith
    linarith
  classical
  let m := Nat.find hex
  have hm : N ≤ m ∧ Real.pi ≤ Θ m - Θ N := Nat.find_spec hex
  have hm_ne : m ≠ N := by
    intro hEq
    have hpi := hm.2
    rw [hEq, sub_self] at hpi
    linarith [Real.pi_pos]
  have hm_gt : N < m := lt_of_le_of_ne hm.1 (Ne.symm hm_ne)
  have hm_pred_lt : m - 1 < m := Nat.sub_lt (by omega) (by omega)
  have hm_pred_ge : N ≤ m - 1 := by omega
  have hm_pred_not : ¬ (N ≤ m - 1 ∧ Real.pi ≤ Θ (m - 1) - Θ N) := Nat.find_min hex hm_pred_lt
  have hΘ_prev : Θ (m - 1) - Θ N < Real.pi := by
    by_contra h
    exact hm_pred_not ⟨hm_pred_ge, not_lt.mp h⟩
  have hstep : Θ m = Θ (m - 1) + r (m - 1) / 2 := by
    have hsucc : m = (m - 1) + 1 := by omega
    conv_lhs => rw [hsucc]
    unfold Θ
    rw [Finset.sum_range_succ]
  have hr_le : r (m - 1) / 2 ≤ 1 / 2 := by
    have ⟨_, hhi⟩ := r_bounds (m - 1)
    have hpos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) + 2 := by positivity
    have h1 : 2 / (((m - 1 : ℕ) : ℝ) + 2) ≤ 1 := by
      rw [div_le_one hpos]
      have : (0 : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
      linarith
    linarith
  have hφ_lo : Real.pi ≤ Θ m - Θ N := hm.2
  have hφ_hi : Θ m - Θ N ≤ Real.pi + 1 / 2 := by linarith
  have hcos_le : Real.cos (Θ m - Θ N) ≤ 0 := by
    set δ := Θ m - Θ N - Real.pi
    have hδ0 : 0 ≤ δ := by linarith
    have hδ1 : δ ≤ 1 / 2 := by linarith
    have hEq : Θ m - Θ N = δ + Real.pi := by ring
    rw [hEq, Real.cos_add_pi]
    have hc := one_sub_sq_div_two_le_cos_all δ
    nlinarith
  have hdist : ‖xSeq m - xSeq N‖ < 1 / 4 := by
    have h := hN m hm.1 N le_rfl
    rwa [dist_eq_norm] at h
  have hsq := norm_xSeq_sub_sq m N
  have hRm := R_ge_half m
  have hRN := R_ge_half N
  have hprod_nonpos : R m * R N * Real.cos (Θ m - Θ N) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by linarith) (by linarith)) hcos_le
  have hnorm_nonneg : 0 ≤ ‖xSeq m - xSeq N‖ := norm_nonneg _
  nlinarith

end Mo210404Proof

theorem OMA.solution : type_of% @OMA.S_mo_210404.main := by
  intro hall
  have hX_comp : IsCompact Mo210404Proof.XSet := isCompact_closedBall 0 1
  have hX_conv : Convex ℝ Mo210404Proof.XSet := convex_closedBall 0 1
  have hY_comp : IsCompact Mo210404Proof.YSet :=
    isCompact_Icc.image Complex.continuous_ofReal
  have hY_conv : Convex ℝ Mo210404Proof.YSet :=
    (convex_Icc (0 : ℝ) 1).linear_image Complex.ofRealCLM.toLinearMap
  have hT₁_maps : ∀ y ∈ Mo210404Proof.YSet, Mo210404Proof.T₁ y ∈ Mo210404Proof.YSet := by
    rintro _ ⟨t, ⟨ht0, ht1⟩, rfl⟩
    refine ⟨t - t ^ 2, ⟨by nlinarith, by nlinarith⟩, ?_⟩
    simp [Mo210404Proof.T₁]
  have hT₁_lip : LipschitzOnWith 1 Mo210404Proof.T₁ Mo210404Proof.YSet := by
    rw [lipschitzOnWith_iff_norm_sub_le]
    rintro _ ⟨s, ⟨hs0, hs1⟩, rfl⟩ _ ⟨t, ⟨ht0, ht1⟩, rfl⟩
    simp only [Mo210404Proof.T₁, Complex.ofReal_re, NNReal.coe_one, one_mul]
    rw [← Complex.ofReal_sub, ← Complex.ofReal_sub, Complex.norm_real, Complex.norm_real]
    have hfac : (s - s ^ 2) - (t - t ^ 2) = (s - t) * (1 - (s + t)) := by ring
    rw [hfac, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
    have hle : |1 - (s + t)| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    nlinarith [abs_nonneg (s - t)]
  have hT₂_maps : ∀ x ∈ Mo210404Proof.XSet, ∀ y ∈ Mo210404Proof.YSet,
      Mo210404Proof.T₂ x y ∈ Mo210404Proof.XSet := by
    intro x hx y _
    rw [Mo210404Proof.XSet, Metric.mem_closedBall, dist_zero_right] at hx ⊢
    unfold Mo210404Proof.T₂
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    exact hx
  have hT₂_lip1 : ∀ y ∈ Mo210404Proof.YSet,
      LipschitzOnWith 1 (fun x => Mo210404Proof.T₂ x y) Mo210404Proof.XSet := by
    intro y _
    rw [lipschitzOnWith_iff_norm_sub_le]
    intro x₁ _ x₂ _
    simp only [Mo210404Proof.T₂, NNReal.coe_one, one_mul]
    rw [← mul_sub, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  have hT₂_lip2 : ∃ K : NNReal, ∀ x ∈ Mo210404Proof.XSet,
      LipschitzOnWith K (Mo210404Proof.T₂ x) Mo210404Proof.YSet := by
    refine ⟨1, fun x hx => ?_⟩
    rw [Mo210404Proof.XSet, Metric.mem_closedBall, dist_zero_right] at hx
    rw [lipschitzOnWith_iff_norm_sub_le]
    rintro _ ⟨s, _, rfl⟩ _ ⟨t, _, rfl⟩
    simp only [Mo210404Proof.T₂, Complex.ofReal_re, NNReal.coe_one, one_mul]
    rw [← sub_mul, norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    calc
      ‖Complex.exp ((s : ℂ) * Complex.I) - Complex.exp ((t : ℂ) * Complex.I)‖ * ‖x‖
        ≤ ‖Complex.exp ((s : ℂ) * Complex.I) - Complex.exp ((t : ℂ) * Complex.I)‖ * 1 :=
          mul_le_mul_of_nonneg_left hx (norm_nonneg _)
      _ = ‖Complex.exp ((s : ℂ) * Complex.I) - Complex.exp ((t : ℂ) * Complex.I)‖ := mul_one _
      _ ≤ |s - t| := Mo210404Proof.norm_exp_I_sub_exp_I_le s t
  have hx₀ : (1 : ℂ) ∈ Mo210404Proof.XSet := by
    simp [Mo210404Proof.XSet]
  have hy₀ : ((1 / 2 : ℝ) : ℂ) ∈ Mo210404Proof.YSet :=
    ⟨1 / 2, ⟨by norm_num, by norm_num⟩, rfl⟩
  have hx0_eq : Mo210404Proof.xSeq 0 = 1 := by
    simp [Mo210404Proof.xSeq, Mo210404Proof.R, Mo210404Proof.Θ]
  have hy0_eq : Mo210404Proof.ySeq 0 = ((1 / 2 : ℝ) : ℂ) := by
    simp [Mo210404Proof.ySeq, Mo210404Proof.r]
  have hy_step : ∀ n, Mo210404Proof.ySeq (n + 1) =
      (1 - (1 / 2 : ℝ)) • Mo210404Proof.ySeq n +
        (1 / 2 : ℝ) • Mo210404Proof.T₁ (Mo210404Proof.ySeq n) := by
    intro n
    simp only [Mo210404Proof.ySeq, Mo210404Proof.r, Mo210404Proof.T₁, Complex.ofReal_re,
      Complex.real_smul]
    push_cast
    ring
  obtain ⟨xbar, _, _, hxtend, _⟩ :=
    hall ℂ Mo210404Proof.XSet Mo210404Proof.YSet Mo210404Proof.T₁ Mo210404Proof.T₂
      hX_comp hX_conv hY_comp hY_conv hT₁_maps hT₁_lip hT₂_maps hT₂_lip1 hT₂_lip2
      (1 / 2) (1 / 2) ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
      1 hx₀ ((1 / 2 : ℝ) : ℂ) hy₀ Mo210404Proof.xSeq Mo210404Proof.ySeq
      hx0_eq hy0_eq hy_step Mo210404Proof.xSeq_step
  exact Mo210404Proof.not_tendsto_xSeq xbar hxtend
