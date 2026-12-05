import OMAStatements.S_oeis_a386656

/-!
# OEIS A386656: `a(n) mod 6` is `4, 3, 2, 1, 0, 1` repeating for `n ≥ 6`

`a(k) = k! [x^k] Sum_n (3^n x + W)^n / n!` with `W = LambertW(x)`.

1. Abel's binomial identity `Sum_l C(m,l) g(x,l) (y+l)^(m-l) = (x+y)^m`, where `g(x,0) = 1` and
   `g(x,l) = x (x-l)^(l-1)`, proved by differentiating in `y` and a finite-difference lemma.
2. `G c = Sum_m g(c,m) x^m/m!` satisfies `G' = (c W)' G`, `G(0) = 1`, hence agrees with the
   truncated exponential of `c W` in each degree (`trunc_exp_coeff`).
3. Expanding `(3^n x + W)^n` binomially and regrouping gives the closed form
   `a(k) = Sum_j C(k,j) 3^(j^2) g(3^j, k-j)`, an integer `z k`.
4. Modulo 3 only `j = 0` survives: `z(k+1) ≡ (-k)^k`. Modulo 2, `z(k+1) ≡ k+1` for `k ≥ 1`.
-/

namespace OMA.A386656Proof

open Finset

/-- `g x l = x (x - l)^(l-1)` for `l ≥ 1`, and `1` for `l = 0`. -/
def g (x : ℚ) : ℕ → ℚ
  | 0 => 1
  | l + 1 => x * (x - ((l : ℚ) + 1)) ^ l

/-- The `M`-th finite difference of a power of degree below `M` vanishes. -/
theorem fd (M : ℕ) : ∀ d : ℕ, d < M → ∀ x : ℚ,
    ∑ l ∈ range (M + 1), (-1 : ℚ) ^ l * (M.choose l : ℚ) * (x - (l : ℚ)) ^ d = 0 := by
  induction M with
  | zero => intro d hd; omega
  | succ M ih =>
    intro d hd x
    have key : ∑ l ∈ range (M + 1 + 1), (-1 : ℚ) ^ l * ((M + 1).choose l : ℚ) * (x - (l : ℚ)) ^ d
        = ∑ l ∈ range (M + 1), (-1 : ℚ) ^ l * (M.choose l : ℚ) *
            ((x - (l : ℚ)) ^ d - (x - 1 - (l : ℚ)) ^ d) := by
      rw [Finset.sum_range_succ']
      have h1 : ∀ l ∈ range (M + 1),
          (-1 : ℚ) ^ (l + 1) * ((M + 1).choose (l + 1) : ℚ) * (x - ((l + 1 : ℕ) : ℚ)) ^ d
          = (-1 : ℚ) ^ (l + 1) * (M.choose (l + 1) : ℚ) * (x - ((l + 1 : ℕ) : ℚ)) ^ d
            - (-1 : ℚ) ^ l * (M.choose l : ℚ) * (x - 1 - (l : ℚ)) ^ d := by
        intro l _
        rw [Nat.choose_succ_succ]
        push_cast
        ring
      rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib]
      have h2 : ∑ l ∈ range (M + 1), (-1 : ℚ) ^ (l + 1) * (M.choose (l + 1) : ℚ)
            * (x - ((l + 1 : ℕ) : ℚ)) ^ d
          + (-1 : ℚ) ^ 0 * ((M + 1).choose 0 : ℚ) * (x - ((0 : ℕ) : ℚ)) ^ d
          = ∑ l ∈ range (M + 1), (-1 : ℚ) ^ l * (M.choose l : ℚ) * (x - (l : ℚ)) ^ d := by
        have h3 := Finset.sum_range_succ'
          (fun l => (-1 : ℚ) ^ l * (M.choose l : ℚ) * (x - (l : ℚ)) ^ d) (M + 1)
        have h4 := Finset.sum_range_succ
          (fun l => (-1 : ℚ) ^ l * (M.choose l : ℚ) * (x - (l : ℚ)) ^ d) (M + 1)
        rw [h4] at h3
        simp only [Nat.choose_succ_self, Nat.cast_zero, mul_zero, zero_mul, add_zero] at h3
        rw [h3]
        simp
      have hr : ∑ l ∈ range (M + 1), (-1 : ℚ) ^ l * (M.choose l : ℚ) *
            ((x - (l : ℚ)) ^ d - (x - 1 - (l : ℚ)) ^ d)
          = ∑ l ∈ range (M + 1), (-1 : ℚ) ^ l * (M.choose l : ℚ) * (x - (l : ℚ)) ^ d
            - ∑ l ∈ range (M + 1), (-1 : ℚ) ^ l * (M.choose l : ℚ) * (x - 1 - (l : ℚ)) ^ d := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl ?_
        intro l _
        ring
      rw [hr]
      linarith
    rw [key]
    have h5 : ∀ l ∈ range (M + 1), (-1 : ℚ) ^ l * (M.choose l : ℚ) *
            ((x - (l : ℚ)) ^ d - (x - 1 - (l : ℚ)) ^ d)
        = ∑ e ∈ range d, (d.choose e : ℚ) *
            ((-1 : ℚ) ^ l * (M.choose l : ℚ) * (x - 1 - (l : ℚ)) ^ e) := by
      intro l _
      have h6 : (x - (l : ℚ)) ^ d = ((x - 1 - (l : ℚ)) + 1) ^ d := by ring
      rw [h6, add_pow, Finset.sum_range_succ]
      simp only [one_pow, mul_one, Nat.choose_self, Nat.cast_one, Nat.sub_self, pow_zero]
      rw [add_sub_cancel_right, Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro e _
      ring
    rw [Finset.sum_congr rfl h5, Finset.sum_comm]
    refine Finset.sum_eq_zero ?_
    intro e he
    rw [← Finset.mul_sum, ih e (by have := Finset.mem_range.mp he; omega) (x - 1), mul_zero]

theorem abel_at_neg (M : ℕ) (x : ℚ) :
    ∑ l ∈ range (M + 1 + 1), ((M + 1).choose l : ℚ) * g x l * (-x + (l : ℚ)) ^ (M + 1 - l) = 0 := by
  have h : ∀ l ∈ range (M + 1 + 1),
      ((M + 1).choose l : ℚ) * g x l * (-x + (l : ℚ)) ^ (M + 1 - l)
      = ((-1 : ℚ) ^ (M + 1) * x) *
        ((-1 : ℚ) ^ l * ((M + 1).choose l : ℚ) * (x - (l : ℚ)) ^ M) := by
    intro l hl
    have hl' : l ≤ M + 1 := by have := Finset.mem_range.mp hl; omega
    have hs : (-1 : ℚ) ^ (M + 1 - l) = (-1) ^ (M + 1) * (-1) ^ l := by
      have h1 : (-1 : ℚ) ^ (M + 1 - l) * (-1) ^ l = (-1) ^ (M + 1) := by
        rw [← pow_add, Nat.sub_add_cancel hl']
      have h2 : (-1 : ℚ) ^ l * (-1) ^ l = 1 := by
        rw [← mul_pow]; simp
      calc (-1 : ℚ) ^ (M + 1 - l) = (-1 : ℚ) ^ (M + 1 - l) * ((-1) ^ l * (-1) ^ l) := by
            rw [h2, mul_one]
        _ = (-1) ^ (M + 1) * (-1) ^ l := by rw [← mul_assoc, h1]
    have hneg : (-x + (l : ℚ)) ^ (M + 1 - l) = (-1 : ℚ) ^ (M + 1 - l) * (x - (l : ℚ)) ^ (M + 1 - l) := by
      rw [← mul_pow]; congr 1; ring
    rw [hneg, hs]
    cases l with
    | zero =>
      simp only [g, Nat.sub_zero, Nat.cast_zero, sub_zero]
      rw [pow_succ x M]
      ring
    | succ l' =>
      simp only [g]
      have he : M + 1 - (l' + 1) = M - l' := by omega
      have hM : M = l' + (M - l') := by omega
      rw [he]
      have hp : (x - ((l' + 1 : ℕ) : ℚ)) ^ M
          = (x - ((l' : ℚ) + 1)) ^ l' * (x - ((l' : ℚ) + 1)) ^ (M - l') := by
        rw [← pow_add, ← hM]; push_cast; ring_nf
      rw [hp]
      push_cast
      ring
  rw [Finset.sum_congr rfl h, ← Finset.mul_sum, fd (M + 1) M (by omega) x, mul_zero]

open Polynomial in
/-- Abel's binomial identity. -/
theorem abel (m : ℕ) : ∀ x y : ℚ,
    ∑ l ∈ range (m + 1), (m.choose l : ℚ) * g x l * (y + (l : ℚ)) ^ (m - l) = (x + y) ^ m := by
  have hp : ∀ m : ℕ, ∀ x : ℚ,
      (∑ l ∈ range (m + 1), C ((m.choose l : ℚ) * g x l) * (X + C (l : ℚ)) ^ (m - l)
        - (X + C x) ^ m : ℚ[X]) = 0 := by
    intro m
    induction m with
    | zero => intro x; simp [g]
    | succ m ih =>
      intro x
      set p : ℚ[X] := ∑ l ∈ range (m + 1 + 1),
          C (((m + 1).choose l : ℚ) * g x l) * (X + C (l : ℚ)) ^ (m + 1 - l)
        - (X + C x) ^ (m + 1) with hpdef
      have hd : derivative p = 0 := by
        have hq : derivative p = C ((m : ℚ) + 1) *
            (∑ l ∈ range (m + 1), C ((m.choose l : ℚ) * g x l) * (X + C (l : ℚ)) ^ (m - l)
              - (X + C x) ^ m) := by
          rw [hpdef, derivative_sub, derivative_sum, derivative_X_add_C_pow, Finset.sum_range_succ]
          have hlast : derivative (C (((m + 1).choose (m + 1) : ℚ) * g x (m + 1))
              * (X + C ((m + 1 : ℕ) : ℚ)) ^ (m + 1 - (m + 1))) = 0 := by
            simp
          rw [hlast, add_zero, mul_sub, Finset.mul_sum]
          congr 1
          · refine Finset.sum_congr rfl ?_
            intro l hl
            have hl' : l ≤ m := by have := Finset.mem_range.mp hl; omega
            rw [derivative_C_mul, derivative_X_add_C_pow]
            have h1 : m + 1 - l - 1 = m - l := by omega
            have h2 : ((m + 1).choose l : ℚ) * ((m + 1 - l : ℕ) : ℚ)
                = (m.choose l : ℚ) * ((m : ℚ) + 1) := by
              have := Nat.choose_mul_succ_eq m l
              have h3 : ((m.choose l * (m + 1) : ℕ) : ℚ)
                  = (((m + 1).choose l * (m + 1 - l) : ℕ) : ℚ) := by rw [this]
              push_cast at h3
              push_cast
              linarith
            rw [h1, ← mul_assoc, ← C_mul, ← mul_assoc, ← C_mul]
            congr 2
            linear_combination (g x l) * h2
          · push_cast
            simp
        rw [hq, ih x, mul_zero]
      have hc := eq_C_of_derivative_eq_zero hd
      have he : eval (-x) p = 0 := by
        rw [hpdef]
        simp only [eval_sub, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_add, eval_X]
        rw [abel_at_neg m x]
        simp
      rw [hc] at he
      simp only [eval_C] at he
      rw [hc, he, C_0]
  intro x y
  have h := congrArg (Polynomial.eval y) (hp m x)
  simp only [eval_sub, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_add, eval_X,
    eval_zero] at h
  have h' : ∑ l ∈ range (m + 1), (m.choose l : ℚ) * g x l * (y + (l : ℚ)) ^ (m - l)
      = (y + x) ^ m := by linarith
  rw [h', add_comm]

/-! ### Truncated exponential and uniqueness for `A' = F' A` -/

open PowerSeries OMA.S_oeis_a386656

/-- Truncated exponential of `F`. -/
noncomputable def T (F : PowerSeries ℚ) (N : ℕ) : PowerSeries ℚ :=
  ∑ k ∈ Finset.range (N + 1), ((k.factorial : ℚ)⁻¹) • F ^ k

theorem T_const (F : PowerSeries ℚ) (h0 : coeff 0 F = 0) (N : ℕ) : coeff 0 (T F N) = 1 := by
  have hc : constantCoeff F = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply]; exact h0
  unfold T
  rw [map_sum, Finset.sum_range_succ']
  have : ∀ k ∈ Finset.range N,
      coeff 0 (((k + 1).factorial : ℚ)⁻¹ • F ^ (k + 1)) = 0 := by
    intro k _
    rw [coeff_smul, coeff_zero_eq_constantCoeff_apply, map_pow, hc]
    simp
  rw [Finset.sum_eq_zero this]
  simp

theorem T_deriv (F : PowerSeries ℚ) (N : ℕ) :
    derivative ℚ (T F (N + 1)) = derivative ℚ F * T F N := by
  unfold T
  rw [map_sum, Finset.sum_range_succ', Finset.mul_sum]
  have h0 : derivative ℚ (((0 : ℕ).factorial : ℚ)⁻¹ • F ^ 0) = 0 := by
    simp
  rw [h0, add_zero]
  refine Finset.sum_congr rfl ?_
  intro k _
  rw [Derivation.map_smul, Derivation.leibniz_pow]
  have hk : ((k + 1).factorial : ℚ) = ((k : ℚ) + 1) * (k.factorial : ℚ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hk0 : (k.factorial : ℚ) ≠ 0 := by positivity
  have hk1 : ((k : ℚ) + 1) ≠ 0 := by positivity
  rw [hk]
  simp only [Nat.add_sub_cancel, smul_eq_mul]
  rw [nsmul_eq_mul]
  ext n
  simp only [coeff_smul, smul_eq_mul]
  rw [show ((k + 1 : ℕ) : PowerSeries ℚ) = C ((k : ℚ) + 1) by simp]
  rw [mul_comm (derivative ℚ F) (((k.factorial : ℚ)⁻¹) • F ^ k)]
  rw [coeff_C_mul, smul_mul_assoc, coeff_smul]
  simp only [smul_eq_mul]
  field_simp

theorem coeff_eq_T (F A : PowerSeries ℚ) (h0 : coeff 0 F = 0) (hA0 : coeff 0 A = 1)
    (hA : derivative ℚ A = derivative ℚ F * A) (N : ℕ) :
    ∀ n, n ≤ N → coeff n A = coeff n (T F N) := by
  induction N with
  | zero =>
    intro n hn
    have : n = 0 := by omega
    subst this
    rw [hA0, T_const F h0]
  | succ N ih =>
    intro n hn
    cases n with
    | zero => rw [hA0, T_const F h0]
    | succ m =>
      have h1 : coeff m (derivative ℚ A) = coeff m (derivative ℚ (T F (N + 1))) := by
        rw [hA, T_deriv, coeff_mul, coeff_mul]
        refine Finset.sum_congr rfl ?_
        rintro ⟨i, j⟩ hij
        have hn' : i + j = m := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
        simp only
        rw [ih j (by omega)]
      rw [coeff_derivative, coeff_derivative] at h1
      have hm : ((m : ℚ) + 1) ≠ 0 := by positivity
      exact mul_right_cancel₀ hm h1

/-! ### The series `exp(c W)` -/

/-- `G c = Sum_m g c m x^m / m!`, which will be `exp(c * LambertW(x))`. -/
noncomputable def G (c : ℚ) : PowerSeries ℚ :=
  PowerSeries.mk fun m => g c m / (m.factorial : ℚ)

theorem W_coeff_zero : coeff 0 W = 0 := by
  simp [W]

theorem W_coeff_succ (i : ℕ) :
    coeff (i + 1) W = (-1 : ℚ) ^ i * ((i : ℚ) + 1) ^ i / ((i + 1).factorial : ℚ) := by
  simp [W]

theorem G_deriv (c : ℚ) : derivative ℚ (G c) = derivative ℚ (C c * W) * G c := by
  ext m
  rw [mul_comm, coeff_mul, coeff_derivative,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun l i => coeff l (G c) * coeff i (derivative ℚ (C c * W)))]
  have habel := abel m c (-((m : ℚ) + 1))
  have hm0 : (m.factorial : ℚ) ≠ 0 := by positivity
  have hL : coeff (m + 1) (G c) * ((m : ℚ) + 1)
      = c / (m.factorial : ℚ) * (c + -((m : ℚ) + 1)) ^ m := by
    simp only [G, coeff_mk, g]
    have h1 : ((m + 1).factorial : ℚ) = ((m : ℚ) + 1) * (m.factorial : ℚ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have h2 : ((m : ℚ) + 1) ≠ 0 := by positivity
    rw [h1]
    field_simp
    ring
  rw [hL, ← habel, Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro l hl
  have hl' : l ≤ m := by have := Finset.mem_range.mp hl; omega
  obtain ⟨i, rfl⟩ : ∃ i, m = l + i := ⟨m - l, by omega⟩
  rw [Nat.add_sub_cancel_left, coeff_derivative, coeff_C_mul, W_coeff_succ]
  simp only [G, coeff_mk]
  have hch : (((l + i).choose l : ℕ) : ℚ) * (l.factorial : ℚ) * (i.factorial : ℚ)
      = ((l + i).factorial : ℚ) := by
    have h := Nat.add_choose_mul_factorial_mul_factorial l i
    have hs : (l + i).choose l = (l + i).choose i := Nat.choose_symm_add
    rw [← hs] at h
    exact_mod_cast h
  have hi1 : ((i + 1).factorial : ℚ) = ((i : ℚ) + 1) * (i.factorial : ℚ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hbase : (-(((l + i : ℕ) : ℚ) + 1) + (l : ℚ)) ^ i = (-1 : ℚ) ^ i * ((i : ℚ) + 1) ^ i := by
    rw [← mul_pow]; congr 1; push_cast; ring
  have hl0 : (l.factorial : ℚ) ≠ 0 := by positivity
  have hi0 : (i.factorial : ℚ) ≠ 0 := by positivity
  have hi2 : ((i : ℚ) + 1) ≠ 0 := by positivity
  have hc0 : (((l + i).choose l : ℕ) : ℚ) ≠ 0 := by
    have := Nat.choose_pos hl'
    positivity
  rw [hbase, hi1, ← hch]
  field_simp

theorem G_coeff_zero (c : ℚ) : coeff 0 (G c) = 1 := by
  simp [G, g]

/-- The coefficients of the truncated exponential of `c W`. -/
theorem trunc_exp_coeff (c : ℚ) (m : ℕ) :
    ∑ r ∈ Finset.range (m + 1), ((r.factorial : ℚ)⁻¹) * c ^ r * coeff m (W ^ r)
      = g c m / (m.factorial : ℚ) := by
  have h0 : coeff 0 (C c * W) = 0 := by
    rw [coeff_C_mul, W_coeff_zero, mul_zero]
  have h := coeff_eq_T (C c * W) (G c) h0 (G_coeff_zero c) (G_deriv c) m m le_rfl
  have hG : coeff m (G c) = g c m / (m.factorial : ℚ) := by simp [G]
  rw [← hG, h]
  unfold T
  rw [map_sum]
  refine Finset.sum_congr rfl ?_
  intro r _
  rw [coeff_smul, mul_pow, ← map_pow, coeff_C_mul, smul_eq_mul, mul_assoc]

/-! ### The closed form -/

theorem binom_coeff (b : ℚ) (n k : ℕ) :
    coeff k ((C b * X + W) ^ n)
      = ∑ j ∈ Finset.range (n + 1),
          (n.choose j : ℚ) * b ^ j * (if j ≤ k then coeff (k - j) (W ^ (n - j)) else 0) := by
  rw [add_pow, map_sum]
  refine Finset.sum_congr rfl ?_
  intro j _
  have h : (C b * X) ^ j * W ^ (n - j) * ((n.choose j : ℕ) : PowerSeries ℚ)
      = X ^ j * (C (b ^ j * (n.choose j : ℚ)) * W ^ (n - j)) := by
    rw [mul_pow, ← map_pow, map_mul, map_natCast]
    ring
  rw [h, coeff_X_pow_mul']
  split_ifs with hjk
  · rw [coeff_C_mul]; ring
  · ring

theorem a_closed (k : ℕ) :
    a k = ∑ j ∈ Finset.range (k + 1),
      (k.choose j : ℚ) * (3 : ℚ) ^ (j * j) * g ((3 : ℚ) ^ j) (k - j) := by
  unfold a term
  have h1 : ∀ n ∈ Finset.range (k + 1),
      coeff k (C ((n.factorial : ℚ)⁻¹) * (C ((3 : ℚ) ^ n) * X + W) ^ n)
      = ∑ j ∈ Finset.range (n + 1), ((n.factorial : ℚ)⁻¹) * (n.choose j : ℚ) * ((3 : ℚ) ^ n) ^ j
          * coeff (k - j) (W ^ (n - j)) := by
    intro n hn
    have hn' : n ≤ k := by have := Finset.mem_range.mp hn; omega
    rw [coeff_C_mul, binom_coeff, Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro j hj
    have hj' : j ≤ k := by have := Finset.mem_range.mp hj; omega
    rw [if_pos hj']
    ring
  rw [Finset.sum_congr rfl h1]
  rw [Finset.sum_comm' (s' := fun j => Finset.Ico j (k + 1)) (t' := Finset.range (k + 1))
    (by
      intro n j
      simp only [Finset.mem_range, Finset.mem_Ico]
      omega)]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro j hj
  have hj' : j ≤ k := by have := Finset.mem_range.mp hj; omega
  obtain ⟨m, rfl⟩ : ∃ m, k = j + m := ⟨k - j, by omega⟩
  rw [Finset.sum_Ico_eq_sum_range]
  have hrange : j + m + 1 - j = m + 1 := by omega
  rw [hrange, Nat.add_sub_cancel_left]
  have hterm : ∀ r ∈ Finset.range (m + 1),
      (((j + r).factorial : ℚ)⁻¹) * ((j + r).choose j : ℚ) * ((3 : ℚ) ^ (j + r)) ^ j
          * coeff m (W ^ (j + r - j))
      = ((j.factorial : ℚ)⁻¹ * (3 : ℚ) ^ (j * j))
          * (((r.factorial : ℚ)⁻¹) * ((3 : ℚ) ^ j) ^ r * coeff m (W ^ r)) := by
    intro r _
    rw [Nat.add_sub_cancel_left]
    have hc0 : (((j + r).choose j : ℕ) : ℚ) ≠ 0 := by
      have := Nat.choose_pos (Nat.le_add_right j r)
      positivity
    have hch : (((j + r).choose j : ℕ) : ℚ) * (j.factorial : ℚ) * (r.factorial : ℚ)
        = ((j + r).factorial : ℚ) := by
      have h := Nat.add_choose_mul_factorial_mul_factorial j r
      have hs : (j + r).choose j = (j + r).choose r := Nat.choose_symm_add
      rw [← hs] at h
      exact_mod_cast h
    have hj0 : (j.factorial : ℚ) ≠ 0 := by positivity
    have hr0 : (r.factorial : ℚ) ≠ 0 := by positivity
    have hjr0 : ((j + r).factorial : ℚ) ≠ 0 := by positivity
    have hpow : ((3 : ℚ) ^ (j + r)) ^ j = (3 : ℚ) ^ (j * j) * ((3 : ℚ) ^ j) ^ r := by
      rw [← pow_mul, ← pow_mul, ← pow_add]; congr 1; ring
    rw [hpow, ← hch]
    field_simp
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, trunc_exp_coeff]
  have hch : (((j + m).choose j : ℕ) : ℚ) * (j.factorial : ℚ) * (m.factorial : ℚ)
      = ((j + m).factorial : ℚ) := by
    have h := Nat.add_choose_mul_factorial_mul_factorial j m
    have hs : (j + m).choose j = (j + m).choose m := Nat.choose_symm_add
    rw [← hs] at h
    exact_mod_cast h
  have hj0 : (j.factorial : ℚ) ≠ 0 := by positivity
  have hm0 : (m.factorial : ℚ) ≠ 0 := by positivity
  have hc0 : (((j + m).choose j : ℕ) : ℚ) ≠ 0 := by
    have := Nat.choose_pos hj'
    positivity
  rw [← hch]
  field_simp

/-! ### Integrality and the residue modulo 6 -/

/-- Integer version of `g`. -/
def gI (c : ℤ) : ℕ → ℤ
  | 0 => 1
  | l + 1 => c * (c - ((l : ℤ) + 1)) ^ l

theorem gI_cast (c : ℤ) (l : ℕ) : ((gI c l : ℤ) : ℚ) = g (c : ℚ) l := by
  cases l <;> simp [gI, g]

/-- The integer value of `a k`. -/
def z (k : ℕ) : ℤ :=
  ∑ j ∈ Finset.range (k + 1), (k.choose j : ℤ) * (3 : ℤ) ^ (j * j) * gI ((3 : ℤ) ^ j) (k - j)

theorem a_eq_z (k : ℕ) : a k = ((z k : ℤ) : ℚ) := by
  rw [a_closed, z, Int.cast_sum]
  refine Finset.sum_congr rfl ?_
  intro j _
  rw [Int.cast_mul, Int.cast_mul, gI_cast]
  push_cast
  rfl

theorem z_mod3 (k : ℕ) : z (k + 1) ≡ (-(k : ℤ)) ^ k [ZMOD 3] := by
  unfold z
  rw [Finset.sum_range_succ']
  have h0 : ∑ j ∈ Finset.range (k + 1), ((k + 1).choose (j + 1) : ℤ) * (3 : ℤ) ^ ((j + 1) * (j + 1))
      * gI ((3 : ℤ) ^ (j + 1)) (k + 1 - (j + 1)) ≡ 0 [ZMOD 3] := by
    rw [Int.modEq_zero_iff_dvd]
    refine Finset.dvd_sum ?_
    intro j _
    have h3 : (3 : ℤ) ∣ (3 : ℤ) ^ ((j + 1) * (j + 1)) :=
      dvd_pow_self 3 (Nat.mul_ne_zero (Nat.succ_ne_zero j) (Nat.succ_ne_zero j))
    exact Dvd.dvd.mul_right (Dvd.dvd.mul_left h3 _) _
  have e : ((k + 1).choose 0 : ℤ) * (3 : ℤ) ^ (0 * 0) * gI ((3 : ℤ) ^ 0) (k + 1 - 0)
      = (-(k : ℤ)) ^ k := by
    simp only [Nat.choose_zero_right, Nat.cast_one, Nat.mul_zero, pow_zero, one_mul, Nat.sub_zero,
      gI]
    congr 1
    ring
  rw [e]
  have := Int.ModEq.add h0 (Int.ModEq.refl ((-(k : ℤ)) ^ k))
  simpa using this

/-- Parity pattern of `gI (3^j) m`. -/
def h (m : ℕ) : ℤ := (if m = 1 then 1 else 0) + (if m % 2 = 0 then 1 else 0)

theorem three_pow_mod2 (e : ℕ) : (3 : ℤ) ^ e ≡ 1 [ZMOD 2] := by
  have := Int.ModEq.pow e (show (3 : ℤ) ≡ 1 [ZMOD 2] by decide)
  simpa using this

theorem gI_mod2 (j m : ℕ) : gI ((3 : ℤ) ^ j) m ≡ h m [ZMOD 2] := by
  cases m with
  | zero => simp [gI, h]
  | succ l =>
    have hc := three_pow_mod2 j
    simp only [gI]
    rcases Nat.even_or_odd' l with ⟨t, ht | ht⟩
    · -- l = 2 t
      subst ht
      rcases Nat.eq_zero_or_pos t with h0 | hpos
      · subst h0
        simpa [h] using hc
      · have hb : (3 : ℤ) ^ j - (((2 * t : ℕ) : ℤ) + 1) ≡ 0 [ZMOD 2] := by
          have h1 : (3 : ℤ) ^ j - (((2 * t : ℕ) : ℤ) + 1) ≡ 1 - (((2 * t : ℕ) : ℤ) + 1) [ZMOD 2] :=
            Int.ModEq.sub hc (Int.ModEq.refl _)
          refine h1.trans ?_
          rw [Int.modEq_iff_dvd]
          exact ⟨t, by push_cast; ring⟩
        have hp := Int.ModEq.pow (2 * t) hb
        have hz : (0 : ℤ) ^ (2 * t) = 0 := zero_pow (by omega)
        rw [hz] at hp
        have hm := Int.ModEq.mul hc hp
        have hh : h (2 * t + 1) = 0 := by
          unfold h
          have h1 : ¬ (2 * t + 1 = 1) := by omega
          have h2 : ¬ ((2 * t + 1) % 2 = 0) := by omega
          rw [if_neg h1, if_neg h2]; rfl
        rw [hh]
        simpa using hm
    · -- l = 2 t + 1
      subst ht
      have hb : (3 : ℤ) ^ j - (((2 * t + 1 : ℕ) : ℤ) + 1) ≡ 1 [ZMOD 2] := by
        have h1 : (3 : ℤ) ^ j - (((2 * t + 1 : ℕ) : ℤ) + 1)
            ≡ 1 - (((2 * t + 1 : ℕ) : ℤ) + 1) [ZMOD 2] :=
          Int.ModEq.sub hc (Int.ModEq.refl _)
        refine h1.trans ?_
        rw [Int.modEq_iff_dvd]
        exact ⟨t + 1, by push_cast; ring⟩
      have hp := Int.ModEq.pow (2 * t + 1) hb
      rw [one_pow] at hp
      have hm := Int.ModEq.mul hc hp
      have hh : h (2 * t + 1 + 1) = 1 := by
        unfold h
        have h1 : ¬ (2 * t + 1 + 1 = 1) := by omega
        have h2 : (2 * t + 1 + 1) % 2 = 0 := by omega
        rw [if_neg h1, if_pos h2]; rfl
      rw [hh]
      simpa using hm

theorem z_mod2_sum (k : ℕ) :
    z k ≡ ∑ j ∈ Finset.range (k + 1), (k.choose j : ℤ) * h (k - j) [ZMOD 2] := by
  rw [Int.modEq_iff_dvd, z, ← Finset.sum_sub_distrib]
  refine Finset.dvd_sum ?_
  intro j _
  have h1 := three_pow_mod2 (j * j)
  have h2 := gI_mod2 j (k - j)
  have h3 : (k.choose j : ℤ) * (3 : ℤ) ^ (j * j) * gI ((3 : ℤ) ^ j) (k - j)
      ≡ (k.choose j : ℤ) * 1 * h (k - j) [ZMOD 2] :=
    Int.ModEq.mul (Int.ModEq.mul (Int.ModEq.refl _) h1) h2
  rw [mul_one] at h3
  exact (Int.modEq_iff_dvd.mp h3)

theorem h_sum (k : ℕ) :
    2 * ∑ j ∈ Finset.range (k + 1 + 1), ((k + 1).choose j : ℤ) * h (k + 1 - j)
      = 2 * ((k : ℤ) + 1) + 2 ^ (k + 1) := by
  have hsplit : ∀ j ∈ Finset.range (k + 1 + 1),
      2 * (((k + 1).choose j : ℤ) * h (k + 1 - j))
      = 2 * (if j = k then ((k : ℤ) + 1) else 0)
        + ((1 : ℤ) ^ j * (1 : ℤ) ^ (k + 1 - j) * ((k + 1).choose j : ℤ)
          + (1 : ℤ) ^ j * (-1 : ℤ) ^ (k + 1 - j) * ((k + 1).choose j : ℤ)) := by
    intro j hj
    have hj' : j ≤ k + 1 := by have := Finset.mem_range.mp hj; omega
    unfold h
    by_cases hjk : j = k
    · subst hjk
      have e1 : j + 1 - j = 1 := by omega
      rw [e1]
      simp
    · have e1 : ¬ (k + 1 - j = 1) := by omega
      rw [if_neg e1, if_neg hjk]
      rcases Nat.even_or_odd (k + 1 - j) with he | ho
      · have e2 : (k + 1 - j) % 2 = 0 := Nat.even_iff.mp he
        rw [if_pos e2, he.neg_one_pow]
        ring
      · have e2 : ¬ ((k + 1 - j) % 2 = 0) := by
          have := Nat.odd_iff.mp ho; omega
        rw [if_neg e2, ho.neg_one_pow]
        ring
  rw [Finset.mul_sum, Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← add_pow, ← add_pow, ← Finset.mul_sum, Finset.sum_ite_eq' ]
  have hk : k ∈ Finset.range (k + 1 + 1) := by simp
  rw [if_pos hk]
  norm_num

theorem z_mod2 (k : ℕ) (hk : 1 ≤ k) : z (k + 1) % 2 = ((k : ℤ) + 1) % 2 := by
  have h1 := z_mod2_sum (k + 1)
  have h2 := h_sum k
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  have h3 : (2 : ℤ) ^ (k' + 1 + 1) = 4 * 2 ^ k' := by ring
  rw [h3] at h2
  unfold Int.ModEq at h1
  omega

theorem residue (n : ℕ) (hn : 6 ≤ n) :
    z n % 6 =
        if n % 6 = 0 then 4
        else if n % 6 = 1 then 3
        else if n % 6 = 2 then 2
        else if n % 6 = 3 then 1
        else if n % 6 = 4 then 0
        else 1 := by
  obtain ⟨p, rfl⟩ : ∃ p, n = p + 1 := ⟨n - 1, by omega⟩
  have h2 := z_mod2 p (by omega)
  have h3 := z_mod3 p
  have hcases : (p + 1) % 6 = 0 ∨ (p + 1) % 6 = 1 ∨ (p + 1) % 6 = 2 ∨ (p + 1) % 6 = 3
      ∨ (p + 1) % 6 = 4 ∨ (p + 1) % 6 = 5 := by omega
  have key : ∀ b : ℤ, (-(p : ℤ)) ≡ b [ZMOD 3] → z (p + 1) ≡ b ^ p [ZMOD 3] :=
    fun b hb => h3.trans (Int.ModEq.pow p hb)
  rcases hcases with hm | hm | hm | hm | hm | hm
  · have hb : (-(p : ℤ)) ≡ 1 [ZMOD 3] := by unfold Int.ModEq; omega
    have := key 1 hb
    rw [one_pow] at this
    unfold Int.ModEq at this
    simp only [hm]
    norm_num
    omega
  · have hb : (-(p : ℤ)) ≡ 0 [ZMOD 3] := by unfold Int.ModEq; omega
    have := key 0 hb
    rw [zero_pow (by omega)] at this
    unfold Int.ModEq at this
    simp only [hm]
    norm_num
    omega
  · have hb : (-(p : ℤ)) ≡ -1 [ZMOD 3] := by unfold Int.ModEq; omega
    have := key (-1) hb
    have hodd : Odd p := by rw [Nat.odd_iff]; omega
    rw [hodd.neg_one_pow] at this
    unfold Int.ModEq at this
    simp only [hm]
    norm_num
    omega
  · have hb : (-(p : ℤ)) ≡ 1 [ZMOD 3] := by unfold Int.ModEq; omega
    have := key 1 hb
    rw [one_pow] at this
    unfold Int.ModEq at this
    simp only [hm]
    norm_num
    omega
  · have hb : (-(p : ℤ)) ≡ 0 [ZMOD 3] := by unfold Int.ModEq; omega
    have := key 0 hb
    rw [zero_pow (by omega)] at this
    unfold Int.ModEq at this
    simp only [hm]
    norm_num
    omega
  · have hb : (-(p : ℤ)) ≡ -1 [ZMOD 3] := by unfold Int.ModEq; omega
    have := key (-1) hb
    have heven : Even p := by rw [Nat.even_iff]; omega
    rw [heven.neg_one_pow] at this
    unfold Int.ModEq at this
    simp only [hm]
    norm_num
    omega

end OMA.A386656Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a386656.main := by
  intro n hn
  exact ⟨OMA.A386656Proof.z n, OMA.A386656Proof.a_eq_z n, OMA.A386656Proof.residue n hn⟩

-- Re-checked against the statement now on main (tools/check.sh: accepted).
