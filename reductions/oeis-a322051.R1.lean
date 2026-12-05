import OMAStatements.S_oeis_a322051

/-!
# A322051 from finite comparisons of consecutive rows

Source: https://oeis.org/A322051 (Hugo Pfoertner and Colin Barker).
The rows come from A322050 and their columnwise limits define A322049.
Sudharsan Rajendiran formalized the original statement. Reduction by @coulterj.

The predicted agreement length is the ceiling of 2^n/3 except in row 3,
where it is 4. Successive agreement up to this length makes each such
column stable. A discrepancy with the following row witnesses maximality
because the next row already agrees with the limit in that column.
-/

namespace OMA.R_oeis_a322051_R1

open OMA.S_oeis_a322051

/-- Consecutive rows have a common prefix of the predicted length. -/
def H1 : Prop :=
  ∀ n j : ℕ, j < (if n = 3 then 4 else (2^n + 2) / 3) →
    row n j = row (n+1) j

/-- At the first column beyond that prefix, the two rows differ,
    provided that the column still belongs to the shorter row. -/
def H2 : Prop :=
  ∀ n : ℕ, let j := if n = 3 then 4 else (2^n + 2) / 3
    j < 2^n → row n j ≠ row (n+1) j

lemma prefix_stabilizes (v : ℕ → ℕ) (hm : Monotone v)
    (agree : ∀ n j, j < v n → row n j = row (n+1) j)
    {n j : ℕ} (hj : j < v n) : row n j = limSeq j := by
  have stable : ∀ k ≥ n, row k j = row n j := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => rfl
    | succ k hk ih => exact (agree k j (hj.trans_le (hm hk))).symm.trans ih
  have hex : ∃ c : ℕ, ∃ K : ℕ, ∀ k ≥ K, row k j = c := ⟨_, n, stable⟩
  rw [limSeq, dif_pos hex]
  obtain ⟨K, hK⟩ := Classical.choose_spec hex
  exact (stable (max n K) (le_max_left ..)).symm.trans (hK _ (le_max_right ..))

lemma cutoff_eq (v : ℕ → ℕ) (hm : Monotone v)
    (width : ∀ n, v n ≤ 2^n) (step : ∀ n, v n < 2^n → v n < v (n+1))
    (agree : ∀ n j, j < v n → row n j = row (n+1) j)
    (differ : ∀ n, v n < 2^n → row n (v n) ≠ row (n+1) (v n)) (n : ℕ) :
    a n = v n := by
  classical
  rw [a, Nat.findGreatest_eq_iff]
  refine ⟨width n, fun _ j hj => prefix_stabilizes v hm agree hj, ?_⟩
  intro m hnm hm' matchPrefix
  have h := hnm.trans_le hm'
  exact differ n h ((matchPrefix _ hnm).trans (prefix_stabilizes v hm agree (step n h)).symm)

open PowerSeries in
lemma generating_function (f : ℕ → ℕ)
    (h0 : f 0 = 1) (h1 : f 1 = 1) (h2 : f 2 = 2) (h3 : f 3 = 4)
    (h4 : f 4 = 6) (h5 : f 5 = 11) (h6 : f 6 = 22)
    (hr : ∀ n, 6 < n → f n + 2 * f (n-3) = 2 * f (n-1) + f (n-2)) :
    (PowerSeries.mk fun n => (f n : ℚ)) * ((1-X)*(1+X)*(1-2*X)) =
      1-X-X^2+X^3-2*X^4-X^5+2*X^6 := by
  let A := PowerSeries.mk fun n => (f n : ℚ)
  change A * _ = _
  have de : A * ((1-X)*(1+X)*(1-2*X)) =
      A - (A*X^1 + A*X^1) - A*X^2 + (A*X^3 + A*X^3) := by ring
  rw [de]
  ext n
  simp only [two_mul, map_add, map_sub, coeff_mul_X_pow', A, coeff_mk,
    coeff_one, coeff_X, coeff_X_pow]
  by_cases hn : n ≤ 6
  · interval_cases n <;> norm_num [h0,h1,h2,h3,h4,h5,h6]
  · simp only [if_pos (by omega : 1 ≤ n), if_pos (by omega : 2 ≤ n),
      if_pos (by omega : 3 ≤ n), if_neg (by omega : n ≠ 0),
      if_neg (by omega : n ≠ 1), if_neg (by omega : n ≠ 2), if_neg (by omega : n ≠ 3),
      if_neg (by omega : n ≠ 4), if_neg (by omega : n ≠ 5), if_neg (by omega : n ≠ 6)]
    have e : (f n : ℚ) + 2 * f (n-3) = 2 * f (n-1) + f (n-2) := by
      exact_mod_cast hr n (by omega)
    linarith

lemma two_pow_mod_three (n : ℕ) : 2^n % 3 = if Even n then 1 else 2 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [pow_succ, Nat.mul_mod, ih]
    by_cases hn : Even n <;> simp [Nat.even_add_one, hn]

lemma cutoff_le_width (v : ℕ → ℕ)
    (hv : ∀ n, v n = if n = 3 then 4 else (2^n+2)/3) (n : ℕ) : v n ≤ 2^n := by
  rw [hv]
  split_ifs with hn
  · subst n; decide
  · have := Nat.two_pow_pos n
    omega

lemma cutoff_increases (v : ℕ → ℕ)
    (hv : ∀ n, v n = if n = 3 then 4 else (2^n+2)/3) (n : ℕ) (hn : 1 ≤ n) : v n < v (n+1) := by
  by_cases hn' : n < 4
  · interval_cases n <;> norm_num [hv]
  rw [hv, hv, if_neg (by omega), if_neg (by omega), pow_succ]
  have hh : 2^4 ≤ 2^n := Nat.pow_le_pow_right (by decide) (by omega)
  norm_num at hh
  omega

lemma cutoff_monotone (v : ℕ → ℕ)
    (hv : ∀ n, v n = if n = 3 then 4 else (2^n+2)/3) : Monotone v := by
  apply monotone_nat_of_le_succ
  intro n
  cases n with
  | zero => norm_num [hv]
  | succ n => exact (cutoff_increases v hv _ (by omega)).le

lemma parity_formulas (v : ℕ → ℕ)
    (hv : ∀ n, v n = if n = 3 then 4 else (2^n+2)/3) (n : ℕ) (hn : 3 < n) :
    (Even n → 3*v n = 2^n+2) ∧ (Odd n → 3*v n = 2^n+1) := by
  have hr := two_pow_mod_three n
  rw [hv, if_neg (by omega)]
  constructor
  · intro he
    rw [if_pos he] at hr
    omega
  · intro ho
    rw [if_neg (Nat.not_even_iff_odd.mpr ho)] at hr
    omega

lemma parity_recurrence (v : ℕ → ℕ)
    (hv : ∀ n, v n = if n = 3 then 4 else (2^n+2)/3) (n : ℕ) (hn : 5 ≤ n) :
    (Odd n → v n + 1 = 2 * v (n-1)) ∧ (Even n → v n = 2 * v (n-1)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  simp only [Nat.add_one_sub_one]
  have hnext := parity_formulas v hv (m+1) (by omega)
  have hprev := parity_formulas v hv m (by omega)
  rw [pow_succ] at hnext
  constructor
  · intro ho
    have hm : Even m := by simpa [Nat.odd_add_one] using ho
    have e := hprev.1 hm
    have f := hnext.2 ho
    change v (m+1) + 1 = 2 * v m
    omega
  · intro he
    have hm : Odd m := by simpa [Nat.even_add_one] using he
    have e := hprev.2 hm
    have f := hnext.1 he
    change v (m+1) = 2 * v m
    omega

lemma linear_recurrence (v : ℕ → ℕ)
    (hv : ∀ n, v n = if n = 3 then 4 else (2^n+2)/3) (n : ℕ) (hn : 6 < n) :
    v n + 2*v (n-3) = 2*v (n-1) + v (n-2) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m+3 := ⟨n-3, by omega⟩
  simp only [Nat.add_sub_cancel]
  have p := two_pow_mod_three m
  have nz : m ≠ 3 := by omega
  simp [hv, show m≠0 by omega, show m+2≠3 by omega, show m+1≠3 by omega, nz, pow_add]
  split_ifs at p <;> omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a322051.main := by
  intro agree differ
  let v (n : ℕ) := if n = 3 then 4 else (2^n+2)/3
  have hv (n : ℕ) : v n = if n = 3 then 4 else (2^n+2)/3 := rfl
  have step (n : ℕ) (h : v n < 2^n) : v n < v (n+1) := by
    cases n with
    | zero => norm_num [v] at h
    | succ n => exact cutoff_increases v hv _ (by omega)
  have he := cutoff_eq v (cutoff_monotone v hv) (cutoff_le_width v hv) step agree differ
  have ha (n : ℕ) : a n = if n = 3 then 4 else (2^n+2)/3 := he n
  refine ⟨parity_recurrence a ha, ?_, fun n h => (parity_formulas a ha n h).1,
    fun n h => (parity_formulas a ha n h).2, linear_recurrence a ha⟩
  apply generating_function a <;> first | exact linear_recurrence a ha | norm_num [ha]

end OMA.R_oeis_a322051_R1
