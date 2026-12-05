import OMAStatements.S_mo_176134
import Mathlib

open OMA.S_mo_176134 in
theorem key_ineq (x : ℝ) : 1 + Real.cos (Real.pi * x) ≤ 5 * |x ^ 2 - 1| := by
  have hpi : Real.pi ^ 2 ≤ 10 := by nlinarith [Real.pi_lt_d2, Real.pi_pos]
  wlog hx : 0 ≤ x generalizing x
  · have := this (-x) (by linarith)
    simpa [Real.cos_neg] using this
  by_cases h2 : x ≤ 2
  · have h1 : Real.cos (Real.pi * x) = - Real.cos (Real.pi * (x - 1)) := by
      rw [show Real.pi * (x - 1) = Real.pi * x - Real.pi by ring, Real.cos_sub_pi]; ring
    have h3 := Real.one_sub_sq_div_two_le_cos (x := Real.pi * (x - 1))
    have h4 : |x - 1| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    have h5 : |x ^ 2 - 1| = |x - 1| * |x + 1| := by
      rw [← abs_mul]; congr 1; ring
    have h6 : |x + 1| = x + 1 := abs_of_nonneg (by linarith)
    have h7 : (x - 1) ^ 2 = |x - 1| ^ 2 := (sq_abs _).symm
    have h8 : 0 ≤ |x - 1| := abs_nonneg _
    rw [h1, h5, h6]
    have h9 : (x - 1) ^ 2 ≤ |x - 1| * (x + 1) := by
      rw [h7]; nlinarith
    nlinarith [sq_nonneg (x - 1)]
  · rw [not_le] at h2
    have h3 : |x ^ 2 - 1| = x ^ 2 - 1 := abs_of_nonneg (by nlinarith)
    rw [h3]
    nlinarith [Real.cos_le_one (Real.pi * x)]

open OMA.S_mo_176134 in
theorem sum_cos (N : ℕ) (t : ℝ) :
    ∑ ω : Fin N → Bool, Real.cos (t * ∑ i, X (ω i)) = (2 * Real.cos t) ^ N := by
  have h1 : ∀ ω : Fin N → Bool, Real.cos (t * ∑ i, X (ω i))
      = (∏ i, Complex.exp (((t * X (ω i) : ℝ) : ℂ) * Complex.I)).re := by
    intro ω
    rw [← Complex.exp_sum, ← Finset.sum_mul, ← Complex.ofReal_sum, ← Finset.mul_sum,
      Complex.exp_ofReal_mul_I_re]
  have h2 : ∑ b : Bool, Complex.exp (((t * X b : ℝ) : ℂ) * Complex.I)
      = ((2 * Real.cos t : ℝ) : ℂ) := by
    rw [Fintype.sum_bool]
    simp only [X, if_true, Bool.false_eq_true, if_false, mul_one, mul_neg, Complex.ofReal_neg,
      neg_mul]
    rw [Complex.exp_neg, ← Complex.exp_neg, Complex.exp_mul_I]
    rw [show -(↑t * Complex.I) = ((-t : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_mul_I]
    push_cast
    simp [Complex.cos_neg, Complex.sin_neg]
    ring
  simp_rw [h1]
  rw [← Complex.re_sum]
  have h3 := Finset.prod_univ_sum (fun _ : Fin N => (Finset.univ : Finset Bool))
    (fun (_ : Fin N) (b : Bool) => Complex.exp (((t * X b : ℝ) : ℂ) * Complex.I))
  rw [Fintype.piFinset_univ] at h3
  rw [← h3]
  simp only [h2, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [← Complex.ofReal_pow, Complex.ofReal_re]

open OMA.S_mo_176134 in
theorem sum_cross (N : ℕ) (i j : Fin N) (h : i ≠ j) :
    ∑ ω : Fin N → Bool, X (ω i) * X (ω j) = 0 := by
  have hinv : Function.Involutive (fun ω : Fin N → Bool => Function.update ω i (!ω i)) := by
    intro ω
    ext k
    by_cases hk : k = i <;> simp [hk, Function.update]
  have := Fintype.sum_equiv hinv.toPerm (fun ω : Fin N → Bool => X (ω i) * X (ω j))
    (fun ω => -(X (ω i) * X (ω j))) (by
      intro ω
      have hj : j ≠ i := h.symm
      simp only [Function.Involutive.coe_toPerm, Function.update_self,
        Function.update_of_ne hj]
      cases ω i <;> cases ω j <;> simp [X])
  rw [Finset.sum_neg_distrib] at this
  linarith

open OMA.S_mo_176134 in
theorem sum_sq (N : ℕ) : ∑ ω : Fin N → Bool, (∑ i, X (ω i)) ^ 2 = N * 2 ^ N := by
  have h1 : ∀ ω : Fin N → Bool, (∑ i, X (ω i)) ^ 2 = ∑ i, ∑ j, X (ω i) * X (ω j) := by
    intro ω; rw [sq, Finset.sum_mul_sum]
  simp_rw [h1]
  rw [Finset.sum_comm]
  have h2 : ∀ i : Fin N, ∑ ω : Fin N → Bool, ∑ j, X (ω i) * X (ω j) = 2 ^ N := by
    intro i
    rw [Finset.sum_comm, Finset.sum_eq_single i]
    · have : ∀ ω : Fin N → Bool, X (ω i) * X (ω i) = 1 := by
        intro ω; cases ω i <;> simp [X]
      simp [this]
    · intro j _ hj
      exact sum_cross N i j (Ne.symm hj)
    · intro hi; exact absurd (Finset.mem_univ i) hi
  simp [h2]

open OMA.S_mo_176134 in
theorem lower (N : ℕ) (hN : 4 ≤ N) : (N : ℝ) / 5 ≤ M N := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hs : (0 : ℝ) < Real.sqrt N := Real.sqrt_pos.mpr hNpos
  have hsq : Real.sqrt N ^ 2 = N := Real.sq_sqrt hNpos.le
  have hs2 : (2 : ℝ) ≤ Real.sqrt N := by
    rw [show (2 : ℝ) = Real.sqrt 4 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by exact_mod_cast hN)
  have hSN : ∀ ω : Fin N → Bool, S N ω N = ∑ i, X (ω i) := by
    intro ω
    unfold S
    exact Finset.sum_congr rfl (fun i _ => by simp [i.isLt])
  have hc : E N (fun ω' => S N ω' N ^ 2) = N := by
    unfold E
    simp only [hSN]
    rw [sum_sq]
    field_simp
  -- pointwise bound
  have hpt : ∀ ω : Fin N → Bool,
      (N : ℝ) / 5 * (1 + Real.cos (Real.pi / Real.sqrt N * ∑ i, X (ω i)))
        ≤ (Finset.range (N + 1)).sup' Finset.nonempty_range_add_one
          (fun n => |S N ω n ^ 2 - E N (fun ω' => S N ω' n ^ 2)|) := by
    intro ω
    have hle := Finset.le_sup' (fun n => |S N ω n ^ 2 - E N (fun ω' => S N ω' n ^ 2)|)
      (Finset.self_mem_range_succ N)
    refine le_trans ?_ hle
    rw [hc, hSN]
    set s : ℝ := ∑ i, X (ω i) with hsdef
    have hk := key_ineq (s / Real.sqrt N)
    have e1 : Real.pi * (s / Real.sqrt N) = Real.pi / Real.sqrt N * s := by ring
    have e2 : (s / Real.sqrt N) ^ 2 - 1 = (s ^ 2 - N) / N := by
      rw [div_pow, hsq]; field_simp
    rw [e1, e2, abs_div, abs_of_pos hNpos] at hk
    have : (N : ℝ) / 5 * (5 * (|s ^ 2 - N| / N)) = |s ^ 2 - N| := by field_simp
    calc (N : ℝ) / 5 * (1 + Real.cos (Real.pi / Real.sqrt N * s))
        ≤ (N : ℝ) / 5 * (5 * (|s ^ 2 - N| / N)) :=
          mul_le_mul_of_nonneg_left hk (by positivity)
      _ = |s ^ 2 - N| := this
  have hsum := Finset.sum_le_sum (fun ω (_ : ω ∈ (Finset.univ : Finset (Fin N → Bool))) => hpt ω)
  rw [← Finset.mul_sum, Finset.sum_add_distrib, sum_cos] at hsum
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_bool,
    Finset.prod_const, Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat]
    at hsum
  have hcos : 0 ≤ Real.cos (Real.pi / Real.sqrt N) := by
    apply Real.cos_nonneg_of_neg_pi_div_two_le_of_le
    · have : 0 ≤ Real.pi / Real.sqrt N := by positivity
      linarith [Real.pi_pos]
    · rw [div_le_div_iff₀ hs (by norm_num)]
      nlinarith [Real.pi_pos]
  have hpow : 0 ≤ (2 * Real.cos (Real.pi / Real.sqrt N)) ^ N := by positivity
  unfold M
  rw [E, le_div_iff₀ (by positivity)]
  have h2 : (0 : ℝ) < 2 ^ N := by positivity
  nlinarith

open OMA.S_mo_176134 in
theorem OMA.solution : type_of% @OMA.S_mo_176134.main := by
  refine ⟨lower, ?_⟩
  rintro ⟨C, hC⟩
  -- pick N with sqrt N > 5 C
  obtain ⟨k, hk⟩ := exists_nat_gt (5 * |C| + 2)
  have hk0 : (0 : ℝ) ≤ k := by positivity
  have h4 : 4 ≤ k ^ 2 := by
    have : (2 : ℝ) < k := by linarith [abs_nonneg C]
    have : 2 < k := by exact_mod_cast this
    nlinarith
  have h1 := lower (k ^ 2) h4
  have h2 := hC (k ^ 2)
  rw [Nat.cast_pow, Real.sqrt_sq hk0] at h2
  rw [Nat.cast_pow] at h1
  have h3 : C ≤ |C| := le_abs_self C
  nlinarith [abs_nonneg C]
