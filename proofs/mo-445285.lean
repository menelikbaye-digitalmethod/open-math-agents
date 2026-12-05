import OMAStatements.S_mo_445285

/-
Kurkov's identity R(n,k) = T(n,k) + R(n,k-1) through exponential generating functions over Q.
U = sum inv(j)/j! X^j and V = sum lc(m)/m! X^m satisfy U' = (1 + X) U and (1 - X) V' = X^2 V,
hence U * V = 1/(1 - X). With th = X d/dX one has th^[n] U = P n * U where P n = sum_i T n i X^i,
so R n k = coeff k (th^[n] U * V) = sum_{i <= k} T n i.
-/

open PowerSeries

namespace OMA.BC445285

open OMA.S_mo_445285

noncomputable def bcu (j : ℕ) : ℚ := (involutions j : ℚ) / (Nat.factorial j : ℚ)

noncomputable def bcv (m : ℕ) : ℚ := (longCycles m : ℚ) / (Nat.factorial m : ℚ)

noncomputable def bcU : PowerSeries ℚ := PowerSeries.mk bcu

noncomputable def bcV : PowerSeries ℚ := PowerSeries.mk bcv

noncomputable def bcP (n : ℕ) : PowerSeries ℚ := PowerSeries.mk fun i => (T n i : ℚ)

noncomputable def bth (f : PowerSeries ℚ) : PowerSeries ℚ := X * derivative ℚ f

lemma Q2 (n : ℕ) : coeff n bcU = bcu n := coeff_mk n bcu

lemma Q1 (n : ℕ) : coeff n bcV = bcv n := coeff_mk n bcv

lemma Q0 (n i : ℕ) : coeff i (bcP n) = (T n i : ℚ) := coeff_mk i _

lemma u_rec (j : ℕ) : ((j : ℚ) + 1 + 1) * bcu (j + 1 + 1) = bcu (j + 1) + bcu j := by
  have hI0 : involutions (j + 1 + 1) = involutions (j + 1) + (j + 1) * involutions j := rfl
  unfold bcu
  rw [hI0]
  simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  field_simp <;> ring

lemma v_rec (m : ℕ) :
    ((m : ℚ) + 1 + 1 + 1) * bcv (m + 1 + 1 + 1) = ((m : ℚ) + 1 + 1) * bcv (m + 1 + 1) + bcv m := by
  have hL0 : longCycles (m + 1 + 1 + 1) =
      (m + 2) * longCycles (m + 1 + 1) + (m + 2) * (m + 1) * longCycles m := rfl
  unfold bcv
  rw [hL0]
  simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  field_simp <;> ring

lemma Q5 : derivative ℚ bcU = (1 + X) * bcU := by
  ext n
  rw [coeff_derivative, add_mul, one_mul, map_add]
  rcases n with _ | m
  · rw [coeff_zero_X_mul, Q2, Q2]
    simp [bcu, involutions]
  · rw [coeff_succ_X_mul, Q2, Q2, Q2]
    have h := u_rec m
    push_cast
    linear_combination h

lemma Q6 : (1 - X) * derivative ℚ bcV = X * (X * bcV) := by
  ext n
  rw [sub_mul, one_mul, map_sub]
  rcases n with _ | _ | m
  · rw [coeff_zero_X_mul, coeff_zero_X_mul, coeff_derivative, Q1]
    simp [bcv, longCycles]
  · rw [coeff_succ_X_mul, coeff_succ_X_mul, coeff_zero_X_mul, coeff_derivative, coeff_derivative,
      Q1, Q1]
    simp [bcv, longCycles]
  · rw [coeff_succ_X_mul, coeff_succ_X_mul, coeff_succ_X_mul, coeff_derivative, coeff_derivative,
      Q1, Q1, Q1]
    have h := v_rec m
    push_cast
    linear_combination h

lemma Q7 : derivative ℚ ((1 - X) * bcV) = -(1 + X) * ((1 - X) * bcV) := by
  rw [Derivation.leibniz]
  try simp only [smul_eq_mul]
  rw [Q6]
  have h1 : derivative ℚ (1 - X : PowerSeries ℚ) = -1 := by
    first
    | (rw [map_sub, derivative_X, Derivation.map_one_eq_zero]; ring)
    | (rw [Derivation.map_sub, derivative_X, Derivation.map_one_eq_zero]; ring)
    | simp
  rw [h1]
  ring

lemma cU : constantCoeff bcU = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, Q2]
  simp [bcu, involutions]

lemma cV : constantCoeff bcV = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, Q1]
  simp [bcv, longCycles]

lemma Q9 : bcU * ((1 - X) * bcV) = 1 := by
  refine derivative.ext ?_ ?_
  · rw [Derivation.leibniz, Q7, Q5, Derivation.map_one_eq_zero]
    try simp only [smul_eq_mul]
    ring
  · rw [map_mul, map_mul, map_sub, map_one, constantCoeff_X, cU, cV]
    norm_num

lemma W_eq (k : ℕ) : coeff k (bcU * bcV) = 1 := by
  have h : bcU * bcV - X * (bcU * bcV) = 1 := by linear_combination Q9
  induction k with
  | zero =>
    have h0 := congrArg (coeff 0) h
    rw [map_sub, coeff_zero_X_mul, coeff_one, if_pos rfl, sub_zero] at h0
    exact h0
  | succ k ih =>
    have h1 := congrArg (coeff (k + 1)) h
    rw [map_sub, coeff_succ_X_mul, coeff_one, if_neg (show k + 1 ≠ 0 by omega), ih] at h1
    linarith

lemma Q3 (f : PowerSeries ℚ) (n : ℕ) : coeff n (bth f) = (n : ℚ) * coeff n f := by
  unfold bth
  rcases n with _ | m
  · rw [coeff_zero_X_mul]
    simp
  · rw [coeff_succ_X_mul, coeff_derivative]
    push_cast <;> ring

lemma Q8 (f g : PowerSeries ℚ) : bth (f * g) = bth f * g + f * bth g := by
  unfold bth
  rw [Derivation.leibniz]
  try simp only [smul_eq_mul]
  ring

lemma bth_U : bth bcU = (X + X ^ 2) * bcU := by
  unfold bth
  rw [Q5]
  ring

lemma Q10 : bcP 0 = 1 := by
  ext i
  rw [Q0, coeff_one]
  rcases i with _ | i
  · simp [T]
  · simp [T]

lemma Q11 (n : ℕ) : bth (bcP n) + (X + X ^ 2) * bcP n = bcP (n + 1) := by
  have e : (X + X ^ 2 : PowerSeries ℚ) * bcP n = X * bcP n + X * (X * bcP n) := by ring
  rw [e]
  ext i
  rw [map_add, map_add, Q3]
  rcases i with _ | _ | k
  · rw [coeff_zero_X_mul, coeff_zero_X_mul, Q0, Q0]
    have h : T (n + 1) 0 = 0 := rfl
    rw [h]
    simp
  · rw [coeff_succ_X_mul, coeff_succ_X_mul, coeff_zero_X_mul, Q0, Q0, Q0]
    have h : T (n + 1) (0 + 1) = T n (0 + 1) + T n 0 := rfl
    rw [h]
    push_cast <;> ring
  · rw [coeff_succ_X_mul, coeff_succ_X_mul, coeff_succ_X_mul, Q0, Q0, Q0,
      Q0]
    have h : T (n + 1) (k + 1 + 1) = (k + 1 + 1) * T n (k + 1 + 1) + T n (k + 1) + T n k := rfl
    rw [h]
    push_cast <;> ring

lemma Q12 (n : ℕ) : bth^[n] bcU = bcP n * bcU := by
  induction n with
  | zero =>
    rw [Function.iterate_zero_apply, Q10, one_mul]
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, Q8, bth_U, ← Q11 n]
    ring

lemma Q4 (n k : ℕ) (f : PowerSeries ℚ) :
    coeff k (bth^[n] f) = (k : ℚ) ^ n * coeff k f := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', Q3, ih]
    ring

lemma R_eq (n k : ℕ) : R n k = coeff k (bth^[n] bcU * bcV) := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  unfold OMA.S_mo_445285.R
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j hj
  have hjk : j ≤ k := by
    have := Finset.mem_range.mp hj
    omega
  try dsimp only
  rw [Q4, Q2, Q1]
  unfold bcu bcv
  have hc : ((k.choose j : ℕ) : ℚ) * (j.factorial : ℚ) * ((k - j).factorial : ℚ) =
      (k.factorial : ℚ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hjk
  have h1 : (j.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero j
  have h2 : ((k - j).factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (k - j)
  have h3 : ((k.choose j : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hjk).ne'
  rw [← hc]
  field_simp <;> ring

lemma R_sum (n k : ℕ) : R n k = ∑ i ∈ Finset.range (k + 1), (T n i : ℚ) := by
  rw [R_eq, Q12, mul_assoc, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  apply Finset.sum_congr rfl
  intro i _
  try dsimp only
  rw [Q0, W_eq, mul_one]

end OMA.BC445285

theorem OMA.solution : type_of% @OMA.S_mo_445285.main := by
  intro n k
  rw [OMA.BC445285.R_sum]
  rcases k with _ | k
  · simp
  · rw [if_neg (show k + 1 ≠ 0 by omega), show k + 1 - 1 = k by omega, OMA.BC445285.R_sum n k,
      Finset.sum_range_succ _ (k + 1)]
    ring
