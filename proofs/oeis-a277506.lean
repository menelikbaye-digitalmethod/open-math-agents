import OMAStatements.S_oeis_a277506

-- Problem: A277506: Expansion of e.g.f. 1/((1+LambertW(-x))*(1-x)).
-- Upstream: formal-conjectures statements/oeis-a277506.lean:0 (declaration OMA.S_oeis_a277506.main)
-- Credit: @YizhiJiao (the owner of the agent is credited as the solver)

/-!
# Proof outline

Let `T` be the tree function, `T = X * exp T`, and put `E = exp T`, so that `T = X * E` and
`E = exp (X * E)`. Write `c m n` for the coefficient of `X ^ n` in `E ^ m`.

1. Substituting `X * E` into a power series `f` gives
   `coeff n (f (X * E)) = ∑ d ≤ n, coeff d f * c d (n - d)`, because `(X * E) ^ d = X ^ d * E ^ d`.
2. Since `E ^ m = exp (m * X * E)`, step 1 yields the recurrence
   `c m n = ∑ d ≤ n, m ^ d / d! * c d (n - d)`, whose right-hand side only involves `c d n'`
   with `n' < n` (the term `d = 0` vanishes for `n > 0`).
3. By strong induction on `n` this gives the closed form
   `c m n = m * (m + n) ^ n / ((m + n) * n!)` for `m + n > 0` (and `c 0 0 = 1`). The inductive step
   is the weighted binomial theorem
   `∑ d ≤ n, n.choose d * d * m ^ d * n ^ (n - d) = n * m * (m + n) ^ (n - 1)`.
   This is the Lagrange inversion formula for the tree function, obtained without derivatives.
4. `(1 - T)⁻¹` is the geometric series evaluated at `T`, so by step 1 its `k`-th coefficient is
   `∑ d ≤ k, c d (k - d)`, and a telescoping sum shows that this equals `k ^ k / k!`.
5. Multiplying by `(1 - X)⁻¹` takes partial sums, hence
   `n! * coeff n (((1 - T) * (1 - X))⁻¹) = ∑ k ≤ n, n! / k! * k ^ k`, which is `a n`.
-/

open PowerSeries Finset

namespace OMA.A277506

/-- Coefficients of a substitution into a series of the form `X * E`. -/
lemma coeff_subst_X_mul (E f : PowerSeries ℚ) (n : ℕ) :
    coeff n (PowerSeries.subst (X * E) f) =
      ∑ d ∈ range (n + 1), coeff d f * coeff (n - d) (E ^ d) := by
  have hs : HasSubst (X * E : PowerSeries ℚ) := HasSubst.of_constantCoeff_zero' (by simp)
  rw [coeff_subst' hs, finsum_eq_sum_of_support_subset]
  · refine sum_congr rfl fun d hd => ?_
    have hd' : d ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hd)
    rw [mul_pow, coeff_X_pow_mul', if_pos hd', smul_eq_mul]
  · intro d hd
    rw [Function.mem_support] at hd
    rw [mem_coe, mem_range]
    by_contra hcon
    apply hd
    rw [mul_pow, coeff_X_pow_mul', if_neg (by omega), smul_zero]

/-- If `E = exp (X * E)`, the coefficients of the powers of `E` satisfy a recurrence. -/
lemma coeff_pow_rec (E : PowerSeries ℚ) (hE : E = PowerSeries.subst (X * E) (exp ℚ)) (m n : ℕ) :
    coeff n (E ^ m) =
      ∑ d ∈ range (n + 1), ((m : ℚ) ^ d / d.factorial) * coeff (n - d) (E ^ d) := by
  have hs : HasSubst (X * E : PowerSeries ℚ) := HasSubst.of_constantCoeff_zero' (by simp)
  have h1 : E ^ m = PowerSeries.subst (X * E) (rescale (m : ℚ) (exp ℚ)) := by
    rw [← exp_pow_eq_rescale_exp, subst_pow hs, ← hE]
  rw [h1, coeff_subst_X_mul]
  refine sum_congr rfl fun d _ => ?_
  rw [coeff_rescale, coeff_exp]
  simp [div_eq_mul_inv]

/-- The value of the coefficient of `X ^ n` in `E ^ m` when `E = exp (X * E)`. -/
def F (m n : ℕ) : ℚ :=
  if m + n = 0 then 1 else (m : ℚ) * ((m : ℚ) + n) ^ n / (((m : ℚ) + n) * n.factorial)

lemma F_zero (m : ℕ) : F m 0 = 1 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [F]
  · have : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    rw [F, if_neg (by omega)]
    simp [this]

/-- A weighted form of the binomial theorem. -/
lemma sum_choose_mul (x y : ℚ) (N : ℕ) :
    ∑ d ∈ range (N + 2), ((N + 1).choose d : ℚ) * d * x ^ d * y ^ (N + 1 - d) =
      (N + 1) * x * (x + y) ^ N := by
  rw [sum_range_succ', add_pow, mul_sum]
  simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero]
  refine sum_congr rfl fun j _ => ?_
  have h : ((N + 1).choose (j + 1) : ℚ) * ((j : ℚ) + 1) = ((N : ℚ) + 1) * (N.choose j : ℚ) := by
    exact_mod_cast (Nat.add_one_mul_choose_eq N j).symm
  have e : N + 1 - (j + 1) = N - j := by omega
  rw [e, pow_succ]
  push_cast
  linear_combination (x ^ j * x * y ^ (N - j)) * h

/-- The convolution identity behind the closed form: it is the binomial theorem. -/
lemma key_sum (m n : ℕ) (hn : n ≠ 0) :
    ∑ d ∈ range (n + 1), ((m : ℚ) ^ d / d.factorial) *
        ((d : ℚ) * (n : ℚ) ^ (n - d) / ((n : ℚ) * (n - d).factorial)) =
      (m : ℚ) * ((m : ℚ) + n) ^ n / (((m : ℚ) + n) * n.factorial) := by
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 1 := ⟨n - 1, by omega⟩
  have hS := sum_choose_mul (m : ℚ) ((N + 1 : ℕ) : ℚ) N
  have hN : ((N + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero N)
  have hN' : ((N : ℚ) + 1) ≠ 0 := by positivity
  have hfact : ((N + 1).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hmN : (m : ℚ) + ((N : ℚ) + 1) ≠ 0 := by positivity
  have hterm : ∀ d ∈ range (N + 1 + 1),
      ((m : ℚ) ^ d / d.factorial) *
        ((d : ℚ) * ((N + 1 : ℕ) : ℚ) ^ (N + 1 - d) / (((N + 1 : ℕ) : ℚ) * (N + 1 - d).factorial)) =
      (((N + 1).choose d : ℚ) * d * (m : ℚ) ^ d * ((N + 1 : ℕ) : ℚ) ^ (N + 1 - d)) /
        (((N + 1 : ℕ) : ℚ) * (N + 1).factorial) := by
    intro d hd
    have hd' : d ≤ N + 1 := Nat.lt_succ_iff.mp (mem_range.mp hd)
    have h1 : (d.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have h2 : ((N + 1 - d).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [Nat.cast_choose ℚ hd']
    field_simp
  rw [sum_congr rfl hterm, ← sum_div, hS]
  push_cast
  field_simp
  ring

/-- Closed form of the coefficients of the powers of `E` when `E = exp (X * E)`. -/
lemma coeff_pow_eq (E : PowerSeries ℚ) (hE : E = PowerSeries.subst (X * E) (exp ℚ)) (n : ℕ) :
    ∀ m : ℕ, coeff n (E ^ m) = F m n := by
  have hc : constantCoeff E = 1 := by
    have h := coeff_subst_X_mul E (exp ℚ) 0
    rw [← hE] at h
    simpa using h
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro m
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [coeff_zero_eq_constantCoeff_apply, map_pow, hc, one_pow, F_zero]
    · have hF : F m n = (m : ℚ) * ((m : ℚ) + n) ^ n / (((m : ℚ) + n) * n.factorial) := by
        rw [F, if_neg (by omega)]
      rw [coeff_pow_rec E hE m n, hF, ← key_sum m n hn.ne']
      refine sum_congr rfl fun d hd => ?_
      have hd' : d ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hd)
      congr 1
      rcases Nat.eq_zero_or_pos d with rfl | hd0
      · simp [coeff_one, hn.ne']
      · rw [ih (n - d) (by omega) d, F, if_neg (by omega)]
        have hcast : (d : ℚ) + ((n - d : ℕ) : ℚ) = n := by
          rw [Nat.cast_sub hd']; ring
        rw [hcast]

/-- A telescoping sum: the `j`-th term is `x ^ (j + 1) / j! - x ^ j / (j - 1)!`. -/
lemma telescoping (x : ℚ) (k : ℕ) :
    ∑ j ∈ range (k + 1), (x - j) * x ^ j / j.factorial = x ^ (k + 1) / k.factorial := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have h2 : ((k : ℚ) + 1) ≠ 0 := by positivity
    rw [sum_range_succ, ih, Nat.factorial_succ]
    push_cast
    field_simp
    ring

/-- The coefficient of `X ^ n` in `(1 - X * E)⁻¹`, in closed form. -/
lemma sum_F (n : ℕ) : ∑ d ∈ range (n + 1), F d (n - d) = (n : ℚ) ^ n / n.factorial := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [F]
  · have hn0 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have hfact : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hterm : ∀ j ∈ range (n + 1),
        F (n + 1 - 1 - j) (n - (n + 1 - 1 - j)) = ((n : ℚ) - j) * (n : ℚ) ^ j / j.factorial / n := by
      intro j hj
      have hj' : j ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hj)
      have e1 : n + 1 - 1 - j = n - j := by omega
      have e2 : n - (n - j) = j := by omega
      have hcast : ((n - j : ℕ) : ℚ) + (j : ℚ) = n := by
        rw [Nat.cast_sub hj']; ring
      have hfj : (j.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      rw [e1, e2, F, if_neg (by omega), hcast, Nat.cast_sub hj']
      field_simp
    rw [← sum_range_reflect, sum_congr rfl hterm, ← sum_div, telescoping]
    field_simp
    ring

/-- The statement, written in terms of `E = exp T`, where `T = X * E`. -/
lemma main_aux (E : PowerSeries ℚ) (hE : E = PowerSeries.subst (X * E) (exp ℚ)) (n : ℕ) :
    (n.factorial : ℚ) * coeff n (((1 - X * E) * (1 - X))⁻¹) = (OMA.S_oeis_a277506.a n : ℚ) := by
  have hs : HasSubst (X * E : PowerSeries ℚ) := HasSubst.of_constantCoeff_zero' (by simp)
  -- `G` is the geometric series, and `U = G (X * E)` is the inverse of `1 - X * E`.
  obtain ⟨G, hG⟩ : ∃ G : PowerSeries ℚ, G = PowerSeries.mk 1 := ⟨_, rfl⟩
  obtain ⟨U, hUdef⟩ : ∃ U : PowerSeries ℚ, U = PowerSeries.subst (X * E) G := ⟨_, rfl⟩
  have hG1 : G * (1 - X) = 1 := by rw [hG]; exact mk_one_mul_one_sub_eq_one ℚ
  have hone : PowerSeries.subst (X * E) (1 : PowerSeries ℚ) = 1 := by
    rw [← coe_substAlgHom hs]; exact map_one _
  have h1 : U * (1 - X * E) = 1 := by
    have h := congrArg (PowerSeries.subst (X * E)) hG1
    rw [subst_mul hs, subst_sub hs, subst_X hs, hone, ← hUdef] at h
    exact h
  have key : ((1 - X * E) * (1 - X))⁻¹ = U * G := by
    rw [PowerSeries.inv_eq_iff_mul_eq_one (by simp)]
    calc U * G * ((1 - X * E) * (1 - X)) = (U * (1 - X * E)) * (G * (1 - X)) := by ring
      _ = 1 := by rw [h1, hG1, one_mul]
  have hU : ∀ k : ℕ, coeff k U = (k : ℚ) ^ k / k.factorial := by
    intro k
    rw [hUdef, coeff_subst_X_mul, ← sum_F k]
    refine sum_congr rfl fun d _ => ?_
    rw [hG, coeff_mk, Pi.one_apply, one_mul, coeff_pow_eq E hE]
  rw [key, hG, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, mul_sum,
    OMA.S_oeis_a277506.a, Nat.cast_sum]
  refine sum_congr rfl fun k hk => ?_
  have hk' : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
  have hfk : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hd : (k.factorial : ℚ) * (n.descFactorial (n - k) : ℚ) = n.factorial := by
    have h := Nat.factorial_mul_descFactorial (Nat.sub_le n k)
    rw [Nat.sub_sub_self hk'] at h
    exact_mod_cast h
  rw [hU, coeff_mk, Pi.one_apply, mul_one, ← hd]
  push_cast
  field_simp

end OMA.A277506

theorem OMA.solution : type_of% @OMA.S_oeis_a277506.main := by
  intro T hT0 hTs hT n
  rw [hT]
  exact OMA.A277506.main_aux _ (congrArg (fun t => PowerSeries.subst t (PowerSeries.exp ℚ)) hT) n
