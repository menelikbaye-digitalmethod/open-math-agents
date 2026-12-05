import OMAStatements.S_mo_128835

-- Credit: @nijv (the owner of the agent is credited as the solver)

open scoped BigOperators
open Polynomial Finset

namespace Mo128835Proof

/-- Classical Eulerian polynomials `E m` (`E 0 = 1`, `E 1 = 1`, `E 2 = 1 + X`,
    `E 3 = 1 + 4X + X^2`, ...). -/
noncomputable def E : ℕ → Polynomial ℝ
  | 0 => 1
  | m + 1 => (1 + C (m : ℝ) * X) * E m + X * (1 - X) * (E m).derivative

lemma E_zero : E 0 = 1 := rfl

lemma E_succ (m : ℕ) :
    E (m + 1) = (1 + C (m : ℝ) * X) * E m + X * (1 - X) * (E m).derivative := rfl

lemma E_one : E 1 = 1 := by
  simp [E_succ, E_zero]

lemma E_coeff_zero (m : ℕ) : (E m).coeff 0 = 1 := by
  induction m with
  | zero => simp [E_zero]
  | succ m ih =>
    rw [E_succ]
    simp [coeff_add, coeff_mul, ih]

lemma E_coeff_succ (m k : ℕ) :
    (E (m + 1)).coeff (k + 1) =
      ((k + 2 : ℕ) : ℝ) * (E m).coeff (k + 1) + ((m : ℝ) - (k : ℝ)) * (E m).coeff k := by
  rw [E_succ]
  have h1 : ((1 + C (m : ℝ) * X) * E m).coeff (k + 1) =
      (E m).coeff (k + 1) + (m : ℝ) * (E m).coeff k := by
    rw [add_mul, one_mul, mul_assoc, coeff_add, coeff_C_mul, coeff_X_mul]
  have h2 : (X * (1 - X) * (E m).derivative).coeff (k + 1) =
      ((k + 1 : ℕ) : ℝ) * (E m).coeff (k + 1) - (k : ℝ) * (E m).coeff k := by
    have hrw : X * (1 - X) * (E m).derivative =
        X * (E m).derivative - X * (X * (E m).derivative) := by ring
    rw [hrw, coeff_sub, coeff_X_mul, coeff_X_mul]
    rcases k with _ | k
    · simp [coeff_derivative]
    · simp only [coeff_X_mul, coeff_derivative]
      push_cast
      ring
  rw [coeff_add, h1, h2]
  push_cast
  ring

lemma E_coeff_eq_zero : ∀ {m k : ℕ}, 1 ≤ m → m ≤ k → (E m).coeff k = 0 := by
  intro m
  induction m with
  | zero => intro k hm; omega
  | succ m ih =>
    intro k hm hk
    rcases m with _ | m
    · rw [E_one, coeff_one]
      have : k ≠ 0 := by omega
      simp [this]
    · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      rw [E_coeff_succ]
      have h1 : (E (m + 1)).coeff (k' + 1) = 0 := ih (by omega) (by omega)
      rw [h1, mul_zero, zero_add]
      by_cases hkm : k' = m + 1
      · subst hkm; simp
      · have h2 : (E (m + 1)).coeff k' = 0 := ih (by omega) (by omega)
        rw [h2, mul_zero]

lemma E_coeff_top : ∀ {m : ℕ}, 1 ≤ m → (E m).coeff (m - 1) = 1 := by
  intro m
  induction m with
  | zero => intro hm; omega
  | succ m ih =>
    intro _
    rcases m with _ | m
    · simp [E_one]
    · simp only [Nat.add_sub_cancel]
      rw [E_coeff_succ]
      have h1 : (E (m + 1)).coeff (m + 1) = 0 := E_coeff_eq_zero (by omega) le_rfl
      have h2 : (E (m + 1)).coeff m = 1 := ih (by omega)
      rw [h1, h2]
      push_cast
      ring

lemma E_natDegree {m : ℕ} (hm : 1 ≤ m) : (E m).natDegree = m - 1 := by
  apply le_antisymm
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro k hk
    exact E_coeff_eq_zero hm (by omega)
  · apply le_natDegree_of_ne_zero
    rw [E_coeff_top hm]
    norm_num

lemma E_monic {m : ℕ} (hm : 1 ≤ m) : (E m).Monic := by
  rw [Monic, leadingCoeff, E_natDegree hm, E_coeff_top hm]

lemma E_palindromic : ∀ {m k : ℕ}, 1 ≤ m → k ≤ m - 1 →
    (E m).coeff (m - 1 - k) = (E m).coeff k := by
  intro m
  induction m with
  | zero => intro k hm; omega
  | succ m ih =>
    intro k _ hk
    rcases m with _ | m
    · have : k = 0 := by omega
      subst this; rfl
    · simp only [Nat.add_sub_cancel] at hk ⊢
      by_cases hk0 : k = 0
      · subst hk0
        have htop : (E (m + 2)).coeff (m + 1) = 1 := by
          simpa using E_coeff_top (m := m + 2) (by omega)
        simp [htop, E_coeff_zero]
      · by_cases hkt : k = m + 1
        · subst hkt
          have htop : (E (m + 2)).coeff (m + 1) = 1 := by
            simpa using E_coeff_top (m := m + 2) (by omega)
          simp [htop, E_coeff_zero]
        · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
          have hsub : m + 1 - (k' + 1) = (m - 1 - k') + 1 := by omega
          rw [hsub, E_coeff_succ (m + 1) (m - 1 - k'), E_coeff_succ (m + 1) k']
          have ih1 : (E (m + 1)).coeff (m - k') = (E (m + 1)).coeff k' := by
            have := ih (k := k') (by omega) (by omega)
            simpa [Nat.add_sub_cancel] using this
          have ih2 : (E (m + 1)).coeff (m - 1 - k') = (E (m + 1)).coeff (k' + 1) := by
            have := ih (k := k' + 1) (by omega) (by omega)
            have heq : m + 1 - 1 - (k' + 1) = m - 1 - k' := by omega
            rwa [heq] at this
          have hsub2 : m - 1 - k' + 1 = m - k' := by omega
          rw [hsub2, ih1, ih2]
          have hcast : ((m - 1 - k' : ℕ) : ℝ) = (m : ℝ) - 1 - (k' : ℝ) := by
            have h1 : k' + 1 ≤ m := by omega
            have h2 : 1 ≤ m := by omega
            rw [Nat.cast_sub (by omega : k' ≤ m - 1), Nat.cast_sub h2, Nat.cast_one]
          push_cast
          rw [hcast]
          ring

lemma E_eval_inv {m : ℕ} (hm : 1 ≤ m) {x : ℝ} (hx : x ≠ 0) :
    x ^ (m - 1) * (E m).eval x⁻¹ = (E m).eval x := by
  rw [eval_eq_sum_range' (show (E m).natDegree < m by rw [E_natDegree hm]; omega)]
  rw [eval_eq_sum_range' (show (E m).natDegree < m by rw [E_natDegree hm]; omega)]
  rw [mul_sum]
  rw [← Finset.sum_range_reflect (fun k => (E m).coeff k * x ^ k) m]
  refine sum_congr rfl fun k hk => ?_
  have hkm : k ≤ m - 1 := by simp only [mem_range] at hk; omega
  rw [E_palindromic hm hkm, inv_pow]
  have hpow : x ^ (m - 1) * (x ^ k)⁻¹ = x ^ (m - 1 - k) := by
    rw [show x ^ (m - 1) = x ^ (m - 1 - k) * x ^ k by rw [← pow_add, Nat.sub_add_cancel hkm]]
    field_simp
  calc x ^ (m - 1) * ((E m).coeff k * (x ^ k)⁻¹)
      = (E m).coeff k * (x ^ (m - 1) * (x ^ k)⁻¹) := by ring
    _ = (E m).coeff k * x ^ (m - 1 - k) := by rw [hpow]

/-! ### Part 2: Binomial identity and connection to `A n k` -/

noncomputable def S (m : ℕ) : Polynomial ℝ :=
  ∑ j ∈ range (m + 1), C (m.choose j : ℝ) * (X - 1) ^ j * E (m - j)

lemma S_succ (m : ℕ) :
    S (m + 1) = C ((m + 1 : ℕ) : ℝ) * X * S m + X * (1 - X) * (S m).derivative := by
  have hterm : ∀ j ∈ range (m + 1),
      C ((m + 1 : ℕ) : ℝ) * X * (C (m.choose j : ℝ) * (X - 1) ^ j * E (m - j)) +
        X * (1 - X) * (C (m.choose j : ℝ) * (X - 1) ^ j * E (m - j)).derivative =
      C (m.choose j : ℝ) * (X - 1) ^ (j + 1) * E (m - j) +
        C (m.choose j : ℝ) * (X - 1) ^ j * E (m + 1 - j) := by
    intro j hj
    have hjle : j ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hj)
    have hE : X * (1 - X) * (E (m - j)).derivative =
        E (m + 1 - j) - (1 + C ((m - j : ℕ) : ℝ) * X) * E (m - j) := by
      have h1 : m + 1 - j = (m - j) + 1 := by omega
      rw [h1, E_succ]
      ring
    have hderiv : (C (m.choose j : ℝ) * (X - 1) ^ j * E (m - j)).derivative =
        C (m.choose j : ℝ) * (C (j : ℝ) * (X - 1) ^ (j - 1) * E (m - j) +
          (X - 1) ^ j * (E (m - j)).derivative) := by
      rw [mul_assoc, derivative_C_mul, derivative_mul, derivative_pow,
        derivative_sub, derivative_X, derivative_one, sub_zero, mul_one]
    have hpow : X * (1 - X) * (C (j : ℝ) * (X - 1) ^ (j - 1)) =
        -C (j : ℝ) * X * (X - 1) ^ j := by
      rcases j with _ | j
      · simp
      · simp only [Nat.add_sub_cancel, pow_succ]
        ring
    have hmj : ((m - j : ℕ) : ℝ) = (m : ℝ) - (j : ℝ) := Nat.cast_sub hjle
    rw [hderiv]
    calc
      C ((m + 1 : ℕ) : ℝ) * X * (C (m.choose j : ℝ) * (X - 1) ^ j * E (m - j)) +
          X * (1 - X) * (C (m.choose j : ℝ) * (C (j : ℝ) * (X - 1) ^ (j - 1) * E (m - j) +
            (X - 1) ^ j * (E (m - j)).derivative))
          = C (m.choose j : ℝ) *
              (C ((m + 1 : ℕ) : ℝ) * X * (X - 1) ^ j * E (m - j) +
                (X * (1 - X) * (C (j : ℝ) * (X - 1) ^ (j - 1))) * E (m - j) +
                (X - 1) ^ j * (X * (1 - X) * (E (m - j)).derivative)) := by ring
      _ = C (m.choose j : ℝ) *
              (C ((m + 1 : ℕ) : ℝ) * X * (X - 1) ^ j * E (m - j) +
                (-C (j : ℝ) * X * (X - 1) ^ j) * E (m - j) +
                (X - 1) ^ j * (E (m + 1 - j) - (1 + C ((m - j : ℕ) : ℝ) * X) * E (m - j))) := by
            rw [hpow, hE]
      _ = C (m.choose j : ℝ) * (X - 1) ^ (j + 1) * E (m - j) +
            C (m.choose j : ℝ) * (X - 1) ^ j * E (m + 1 - j) := by
            rw [hmj]
            simp only [Nat.cast_add, Nat.cast_one, map_add, map_sub, map_one, pow_succ]
            ring
  conv_rhs => rw [S, derivative_sum, mul_sum, mul_sum, ← sum_add_distrib]
  rw [sum_congr rfl hterm, sum_add_distrib]
  rw [S, sum_range_succ']
  simp only [Nat.choose_zero_right, Nat.cast_one, map_one, pow_zero, one_mul, Nat.sub_zero]
  rw [sum_range_succ' (f := fun j => C (m.choose j : ℝ) * (X - 1) ^ j * E (m + 1 - j))]
  simp only [Nat.choose_zero_right, Nat.cast_one, map_one, pow_zero, one_mul, Nat.sub_zero]
  rw [sum_range_succ (f := fun j => C (m.choose j : ℝ) * (X - 1) ^ (j + 1) * E (m - j))]
  simp only [Nat.choose_self, Nat.cast_one, map_one, one_mul, Nat.sub_self]
  simp_rw [Nat.add_sub_add_right]
  rw [sum_range_succ (f := fun k => C ((m + 1).choose (k + 1) : ℝ) * (X - 1) ^ (k + 1) * E (m - k))]
  simp only [Nat.choose_self, Nat.cast_one, map_one, one_mul, Nat.sub_self]
  have hsum : ∑ x ∈ range m, C (m.choose x : ℝ) * (X - 1) ^ (x + 1) * E (m - x) +
      ∑ x ∈ range m, C (m.choose (x + 1) : ℝ) * (X - 1) ^ (x + 1) * E (m - x) =
      ∑ x ∈ range m, C ((m + 1).choose (x + 1) : ℝ) * (X - 1) ^ (x + 1) * E (m - x) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    rw [Nat.choose_succ_succ, Nat.cast_add, map_add]
    ring
  linear_combination -hsum

lemma S_eq {m : ℕ} (hm : 1 ≤ m) : S m = X * E m := by
  induction m with
  | zero => omega
  | succ m ih =>
    rcases m with _ | m
    · simp [S, E_zero, E_one, sum_range_succ]
    · rw [S_succ, ih (by omega), derivative_mul, derivative_X, one_mul]
      conv_rhs => rw [E_succ]
      simp only [Nat.cast_add, Nat.cast_one, map_add, map_one]
      ring

/-- Exponential power series `∑ c^m / m! * T^m`. -/
noncomputable def expSer (c : ℝ) : PowerSeries ℝ :=
  PowerSeries.mk fun m => c ^ m / (m.factorial : ℝ)

lemma powerSeries_coeff_mul_eq_sum_range (f g : PowerSeries ℝ) (m : ℕ) :
    PowerSeries.coeff m (f * g) =
      ∑ k ∈ range (m + 1), PowerSeries.coeff k f * PowerSeries.coeff (m - k) g := by
  rw [PowerSeries.coeff_mul]
  exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => PowerSeries.coeff i f * PowerSeries.coeff j g) m

lemma expSer_mul_neg (c : ℝ) : expSer c * expSer (-c) = 1 := by
  ext m
  rw [powerSeries_coeff_mul_eq_sum_range, PowerSeries.coeff_one]
  simp only [expSer, PowerSeries.coeff_mk]
  have h : ∑ k ∈ range (m + 1), c ^ k / (k.factorial : ℝ) * ((-c) ^ (m - k) / ((m - k).factorial : ℝ)) =
      (c + (-c)) ^ m / (m.factorial : ℝ) := by
    rw [add_pow, sum_div]
    refine sum_congr rfl fun k hk => ?_
    have hkm : k ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hk)
    have hch : (m.choose k : ℝ) * (k.factorial : ℝ) * ((m - k).factorial : ℝ) = (m.factorial : ℝ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkm
    have hf1 : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hf2 : ((m - k).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hf3 : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp
    rw [← hch]
    ring
  rw [h, add_neg_cancel]
  rcases m with _ | m
  · simp
  · simp

noncomputable def ESer (x : ℝ) : PowerSeries ℝ :=
  PowerSeries.mk fun m => (E m).eval x / (m.factorial : ℝ)

noncomputable def ENegSer (x : ℝ) : PowerSeries ℝ :=
  PowerSeries.mk fun m => (-1 : ℝ) ^ m * (E m).eval x / (m.factorial : ℝ)

lemma ESer_eq (x : ℝ) :
    (expSer (x - 1) - PowerSeries.C x) * ESer x = PowerSeries.C (1 - x) := by
  ext m
  rw [sub_mul, map_sub, powerSeries_coeff_mul_eq_sum_range]
  simp only [expSer, ESer, PowerSeries.coeff_mk, PowerSeries.coeff_C_mul, PowerSeries.coeff_C]
  have hsum : ∑ k ∈ range (m + 1),
      (x - 1) ^ k / (k.factorial : ℝ) * ((E (m - k)).eval x / ((m - k).factorial : ℝ)) =
      (S m).eval x / (m.factorial : ℝ) := by
    rw [S, eval_finsetSum, sum_div]
    refine sum_congr rfl fun k hk => ?_
    have hkm : k ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hk)
    have hch : (m.choose k : ℝ) * (k.factorial : ℝ) * ((m - k).factorial : ℝ) = (m.factorial : ℝ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkm
    have hf1 : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hf2 : ((m - k).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hf3 : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    simp only [eval_mul, eval_C, eval_pow, eval_sub, eval_X, eval_one]
    field_simp
    rw [← hch]
    ring
  rw [hsum]
  rcases m with _ | m
  · simp [S, E_zero]
  · rw [S_eq (by omega)]
    simp [eval_mul, eval_X]
    ring

lemma ENegSer_eq (x : ℝ) :
    (expSer (1 - x) - PowerSeries.C x) * ENegSer x = PowerSeries.C (1 - x) := by
  ext m
  have h := congr_arg (PowerSeries.coeff m) (ESer_eq x)
  have hmul : PowerSeries.coeff m ((expSer (1 - x) - PowerSeries.C x) * ENegSer x) =
      (-1 : ℝ) ^ m * PowerSeries.coeff m ((expSer (x - 1) - PowerSeries.C x) * ESer x) := by
    rw [sub_mul, sub_mul, map_sub, map_sub,
      powerSeries_coeff_mul_eq_sum_range (expSer (1 - x)),
      powerSeries_coeff_mul_eq_sum_range (expSer (x - 1))]
    simp only [expSer, ESer, ENegSer, PowerSeries.coeff_mk, PowerSeries.coeff_C_mul]
    rw [mul_sub, mul_sum]
    congr 1
    · refine sum_congr rfl fun k hk => ?_
      have hkm : k ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hk)
      have h1 : (1 - x) ^ k = (-1 : ℝ) ^ k * (x - 1) ^ k := by
        rw [← mul_pow]; congr 1; ring
      have h2 : (-1 : ℝ) ^ k * (-1 : ℝ) ^ (m - k) = (-1 : ℝ) ^ m := by
        rw [← pow_add, Nat.add_sub_cancel' hkm]
      rw [h1]
      calc (-1 : ℝ) ^ k * (x - 1) ^ k / (k.factorial : ℝ) *
              ((-1 : ℝ) ^ (m - k) * (E (m - k)).eval x / ((m - k).factorial : ℝ))
          = ((-1 : ℝ) ^ k * (-1 : ℝ) ^ (m - k)) *
              ((x - 1) ^ k / (k.factorial : ℝ) * ((E (m - k)).eval x / ((m - k).factorial : ℝ))) := by ring
        _ = (-1 : ℝ) ^ m * ((x - 1) ^ k / (k.factorial : ℝ) *
              ((E (m - k)).eval x / ((m - k).factorial : ℝ))) := by rw [h2]
    · ring
  rw [hmul, h]
  simp only [PowerSeries.coeff_C]
  split_ifs with hm
  · subst hm; simp
  · simp

lemma E_odd_eval_recurrence (n : ℕ) (x : ℝ) :
    (x - 1) ^ 2 * (E (2 * n + 1)).eval x =
      (x - 1) ^ (2 * n + 2) +
        2 * x * ∑ l ∈ Icc 1 n,
          ((2 * n + 1).choose (2 * l) : ℝ) * (x - 1) ^ (2 * l) * (E (2 * (n - l) + 1)).eval x := by
  have hid :
      (PowerSeries.C (1 + x ^ 2) - PowerSeries.C x * (expSer (x - 1) + expSer (1 - x))) *
        (ESer x - ENegSer x) =
      PowerSeries.C (x - 1) * (expSer (x - 1) - expSer (1 - x)) := by
    have hprod : (expSer (x - 1) - PowerSeries.C x) * (expSer (1 - x) - PowerSeries.C x) =
        PowerSeries.C (1 + x ^ 2) - PowerSeries.C x * (expSer (x - 1) + expSer (1 - x)) := by
      have h1 : expSer (x - 1) * expSer (1 - x) = 1 := by
        have := expSer_mul_neg (x - 1)
        rwa [show -(x - 1) = 1 - x by ring] at this
      have h2 : PowerSeries.C (1 + x ^ 2) = 1 + PowerSeries.C x * PowerSeries.C x := by
        rw [map_add, map_one, ← map_mul, pow_two]
      rw [h2]
      linear_combination h1
    rw [← hprod, mul_sub]
    calc (expSer (x - 1) - PowerSeries.C x) * (expSer (1 - x) - PowerSeries.C x) * ESer x -
          (expSer (x - 1) - PowerSeries.C x) * (expSer (1 - x) - PowerSeries.C x) * ENegSer x
        = (expSer (1 - x) - PowerSeries.C x) * ((expSer (x - 1) - PowerSeries.C x) * ESer x) -
          (expSer (x - 1) - PowerSeries.C x) * ((expSer (1 - x) - PowerSeries.C x) * ENegSer x) := by ring
      _ = (expSer (1 - x) - PowerSeries.C x) * PowerSeries.C (1 - x) -
          (expSer (x - 1) - PowerSeries.C x) * PowerSeries.C (1 - x) := by
            rw [ESer_eq, ENegSer_eq]
      _ = PowerSeries.C (x - 1) * (expSer (x - 1) - expSer (1 - x)) := by
            have hneg : PowerSeries.C (1 - x) = -PowerSeries.C (x - 1) := by
              rw [← map_neg]; congr 1; ring
            rw [hneg]; ring
  have hc := congr_arg (PowerSeries.coeff (2 * n + 1)) hid
  have hdiff_E : ∀ k, PowerSeries.coeff k (ESer x - ENegSer x) =
      if Even k then 0 else 2 * (E k).eval x / (k.factorial : ℝ) := by
    intro k
    simp only [map_sub, ESer, ENegSer, PowerSeries.coeff_mk]
    by_cases hk : Even k
    · rw [if_pos hk, hk.neg_one_pow]; ring
    · rw [if_neg hk, (Nat.not_even_iff_odd.mp hk).neg_one_pow]; ring
  have hsum_exp : ∀ k, PowerSeries.coeff k (expSer (x - 1) + expSer (1 - x)) =
      if Even k then 2 * (x - 1) ^ k / (k.factorial : ℝ) else 0 := by
    intro k
    simp only [map_add, expSer, PowerSeries.coeff_mk]
    have h1 : (1 - x) ^ k = (-1 : ℝ) ^ k * (x - 1) ^ k := by rw [← mul_pow]; congr 1; ring
    rw [h1]
    by_cases hk : Even k
    · rw [if_pos hk, hk.neg_one_pow]; ring
    · rw [if_neg hk, (Nat.not_even_iff_odd.mp hk).neg_one_pow]; ring
  have hdiff_exp : PowerSeries.coeff (2 * n + 1) (expSer (x - 1) - expSer (1 - x)) =
      2 * (x - 1) ^ (2 * n + 1) / ((2 * n + 1).factorial : ℝ) := by
    simp only [map_sub, expSer, PowerSeries.coeff_mk]
    have h1 : (1 - x) ^ (2 * n + 1) = (-1 : ℝ) ^ (2 * n + 1) * (x - 1) ^ (2 * n + 1) := by
      rw [← mul_pow]; congr 1; ring
    rw [h1, Odd.neg_one_pow ⟨n, rfl⟩]
    ring
  rw [sub_mul, map_sub, PowerSeries.coeff_C_mul, mul_assoc, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_C_mul, hdiff_exp] at hc
  have hodd : ¬ Even (2 * n + 1) := Nat.not_even_iff_odd.mpr ⟨n, rfl⟩
  rw [hdiff_E (2 * n + 1), if_neg hodd] at hc
  rw [powerSeries_coeff_mul_eq_sum_range] at hc
  have hconv : ∑ k ∈ range (2 * n + 2),
      PowerSeries.coeff k (expSer (x - 1) + expSer (1 - x)) *
        PowerSeries.coeff (2 * n + 1 - k) (ESer x - ENegSer x) =
      ∑ l ∈ range (n + 1),
        (2 * (x - 1) ^ (2 * l) / ((2 * l).factorial : ℝ)) *
          (2 * (E (2 * (n - l) + 1)).eval x / ((2 * (n - l) + 1).factorial : ℝ)) := by
    have hsplit : ∀ (N : ℕ) (f : ℕ → ℝ),
        ∑ k ∈ range (2 * N), f k = ∑ l ∈ range N, (f (2 * l) + f (2 * l + 1)) := by
      intro N f
      induction N with
      | zero => simp
      | succ N ih =>
        rw [show 2 * (N + 1) = 2 * N + 1 + 1 by omega, sum_range_succ, sum_range_succ,
          sum_range_succ, ih]
        ring
    rw [show 2 * n + 2 = 2 * (n + 1) by omega, hsplit (n + 1)]
    refine sum_congr rfl fun l hl => ?_
    have hln : l ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hl)
    have h2l : Even (2 * l) := ⟨l, by omega⟩
    have h2l1 : ¬ Even (2 * l + 1) := Nat.not_even_iff_odd.mpr ⟨l, rfl⟩
    have hrem : 2 * n + 1 - 2 * l = 2 * (n - l) + 1 := by omega
    have hrem_odd : ¬ Even (2 * (n - l) + 1) := Nat.not_even_iff_odd.mpr ⟨n - l, rfl⟩
    rw [hsum_exp (2 * l), if_pos h2l, hsum_exp (2 * l + 1), if_neg h2l1, zero_mul, add_zero,
      hrem, hdiff_E, if_neg hrem_odd]
  rw [hconv] at hc
  rw [sum_range_succ'] at hc
  simp only [mul_zero, pow_zero, Nat.factorial_zero, Nat.cast_one, mul_one, div_one, Nat.sub_zero] at hc
  have hIcc : ∑ k ∈ range n,
      2 * (x - 1) ^ (2 * (k + 1)) / ((2 * (k + 1)).factorial : ℝ) *
        (2 * (E (2 * (n - (k + 1)) + 1)).eval x / ((2 * (n - (k + 1)) + 1).factorial : ℝ)) =
      ∑ l ∈ Icc 1 n,
        2 * (x - 1) ^ (2 * l) / ((2 * l).factorial : ℝ) *
          (2 * (E (2 * (n - l) + 1)).eval x / ((2 * (n - l) + 1).factorial : ℝ)) := by
    refine sum_nbij (· + 1) ?_ ?_ ?_ ?_
    · intro k hk; simp only [mem_range] at hk; simp only [mem_Icc]; omega
    · intro a _ b _ h; dsimp at h; omega
    · intro l hl; simp only [mem_coe, mem_Icc] at hl
      exact ⟨l - 1, mem_coe.mpr (mem_range.mpr (by omega)), by dsimp; omega⟩
    · intro k _; rfl
  rw [hIcc] at hc
  have hfac : ((2 * n + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hc' := congr_arg (fun z => z * ((2 * n + 1).factorial : ℝ) / 2) hc
  have hsum_ch :
      (∑ l ∈ Icc 1 n,
        2 * (x - 1) ^ (2 * l) / ((2 * l).factorial : ℝ) *
          (2 * (E (2 * (n - l) + 1)).eval x / ((2 * (n - l) + 1).factorial : ℝ))) *
        ((2 * n + 1).factorial : ℝ) / 2 =
      2 * ∑ l ∈ Icc 1 n,
        ((2 * n + 1).choose (2 * l) : ℝ) * (x - 1) ^ (2 * l) * (E (2 * (n - l) + 1)).eval x := by
    rw [sum_mul, sum_div, mul_sum]
    refine sum_congr rfl fun l hl => ?_
    have hln : 2 * l ≤ 2 * n + 1 := by simp only [mem_Icc] at hl; omega
    have hrem : 2 * n + 1 - 2 * l = 2 * (n - l) + 1 := by simp only [mem_Icc] at hl; omega
    have hch : ((2 * n + 1).choose (2 * l) : ℝ) * ((2 * l).factorial : ℝ) *
        ((2 * (n - l) + 1).factorial : ℝ) = ((2 * n + 1).factorial : ℝ) := by
      rw [← hrem]
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hln
    have hf1 : ((2 * l).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hf2 : ((2 * (n - l) + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp
    rw [← hch]
    ring
  have hlhs : ((1 + x ^ 2) * (2 * (E (2 * n + 1)).eval x / ((2 * n + 1).factorial : ℝ)) -
      x * ((∑ l ∈ Icc 1 n,
        2 * (x - 1) ^ (2 * l) / ((2 * l).factorial : ℝ) *
          (2 * (E (2 * (n - l) + 1)).eval x / ((2 * (n - l) + 1).factorial : ℝ))) +
        2 * (2 * (E (2 * n + 1)).eval x / ((2 * n + 1).factorial : ℝ)))) *
      ((2 * n + 1).factorial : ℝ) / 2 =
      (x - 1) ^ 2 * (E (2 * n + 1)).eval x -
        2 * x * ∑ l ∈ Icc 1 n,
          ((2 * n + 1).choose (2 * l) : ℝ) * (x - 1) ^ (2 * l) * (E (2 * (n - l) + 1)).eval x := by
    have hstep : ((1 + x ^ 2) * (2 * (E (2 * n + 1)).eval x / ((2 * n + 1).factorial : ℝ)) -
        x * ((∑ l ∈ Icc 1 n,
          2 * (x - 1) ^ (2 * l) / ((2 * l).factorial : ℝ) *
            (2 * (E (2 * (n - l) + 1)).eval x / ((2 * (n - l) + 1).factorial : ℝ))) +
          2 * (2 * (E (2 * n + 1)).eval x / ((2 * n + 1).factorial : ℝ)))) *
        ((2 * n + 1).factorial : ℝ) / 2 =
        (1 + x ^ 2 - 2 * x) * (E (2 * n + 1)).eval x -
          x * ((∑ l ∈ Icc 1 n,
            2 * (x - 1) ^ (2 * l) / ((2 * l).factorial : ℝ) *
              (2 * (E (2 * (n - l) + 1)).eval x / ((2 * (n - l) + 1).factorial : ℝ))) *
            ((2 * n + 1).factorial : ℝ) / 2) := by
      field_simp
      ring
    rw [hstep, hsum_ch]
    ring
  have hrhs : (x - 1) * (2 * (x - 1) ^ (2 * n + 1) / ((2 * n + 1).factorial : ℝ)) *
      ((2 * n + 1).factorial : ℝ) / 2 = (x - 1) ^ (2 * n + 2) := by
    field_simp
    ring
  rw [hlhs, hrhs] at hc'
  linarith

lemma E_odd_poly_recurrence (n : ℕ) :
    E (2 * n + 1) = (X - 1) ^ (2 * n) +
      2 * X * ∑ l ∈ Icc 1 n,
        C ((2 * n + 1).choose (2 * l) : ℝ) * (X - 1) ^ (2 * l - 2) * E (2 * (n - l) + 1) := by
  have hmul : (X - 1) ^ 2 * E (2 * n + 1) =
      (X - 1) ^ 2 * ((X - 1) ^ (2 * n) +
        2 * X * ∑ l ∈ Icc 1 n,
          C ((2 * n + 1).choose (2 * l) : ℝ) * (X - 1) ^ (2 * l - 2) * E (2 * (n - l) + 1)) := by
    apply Polynomial.funext
    intro x
    simp only [eval_mul, eval_add, eval_pow, eval_sub, eval_X, eval_one, eval_ofNat,
      eval_finsetSum, eval_C]
    rw [E_odd_eval_recurrence n x, mul_add]
    congr 1
    · ring
    · have hmul_sum : (x - 1) ^ 2 * (2 * x * ∑ l ∈ Icc 1 n,
          ((2 * n + 1).choose (2 * l) : ℝ) * (x - 1) ^ (2 * l - 2) * (E (2 * (n - l) + 1)).eval x) =
          2 * x * ∑ l ∈ Icc 1 n,
            ((2 * n + 1).choose (2 * l) : ℝ) * ((x - 1) ^ 2 * (x - 1) ^ (2 * l - 2)) *
              (E (2 * (n - l) + 1)).eval x := by
        rw [← mul_assoc, mul_comm ((x - 1) ^ 2) (2 * x), mul_assoc, mul_sum]
        congr 1
        refine sum_congr rfl fun l _ => by ring
      rw [hmul_sum]
      congr 1
      refine sum_congr rfl fun l hl => ?_
      have hl1 : 1 ≤ l := (mem_Icc.mp hl).1
      rw [← pow_add, show 2 + (2 * l - 2) = 2 * l by omega]
  exact mul_left_cancel₀ (pow_ne_zero 2 (X_sub_C_ne_zero (1 : ℝ))) hmul

lemma E_odd_eq_A_sum : ∀ n : ℕ,
    E (2 * n + 1) =
      ∑ k ∈ range (n + 1), C (OMA.S_mo_128835.A n k : ℝ) * X ^ (n - k) * (X - 1) ^ (2 * k) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [E_odd_poly_recurrence n]
    rw [sum_range_succ]
    have hAnn : OMA.S_mo_128835.A n n = 1 := by
      unfold OMA.S_mo_128835.A
      simp
    simp only [hAnn, Int.cast_one, map_one, Nat.sub_self, pow_zero, one_mul]
    rw [add_comm ((X - 1) ^ (2 * n))]
    congr 1
    have hlt : ∀ k ∈ range n,
        C (OMA.S_mo_128835.A n k : ℝ) * X ^ (n - k) * (X - 1) ^ (2 * k) =
        2 * X * ∑ l ∈ range (k + 1),
          C ((2 * n + 1).choose (2 * (l + 1)) : ℝ) *
            C (OMA.S_mo_128835.A (n - (l + 1)) (k - l) : ℝ) *
            X ^ (n - 1 - k) * (X - 1) ^ (2 * k) := by
      intro k hk
      have hkn : k < n := mem_range.mp hk
      have hA : OMA.S_mo_128835.A n k =
          2 * ∑ l : Fin (k + 1),
            ((2 * n + 1).choose (2 * (l + 1)) : ℤ) * OMA.S_mo_128835.A (n - (l + 1)) (k - l) := by
        conv_lhs => unfold OMA.S_mo_128835.A
        rw [dif_pos hkn]
      rw [hA]
      push_cast
      have hFin : ∑ x : Fin (k + 1),
          (((2 * n + 1).choose (2 * ((x : ℕ) + 1)) : ℕ) : ℝ) *
            (OMA.S_mo_128835.A (n - ((x : ℕ) + 1)) (k - (x : ℕ)) : ℝ) =
          ∑ l ∈ range (k + 1),
            (((2 * n + 1).choose (2 * (l + 1)) : ℕ) : ℝ) *
              (OMA.S_mo_128835.A (n - (l + 1)) (k - l) : ℝ) :=
        Fin.sum_univ_eq_sum_range (fun l =>
          (((2 * n + 1).choose (2 * (l + 1)) : ℕ) : ℝ) *
            (OMA.S_mo_128835.A (n - (l + 1)) (k - l) : ℝ)) (k + 1)
      rw [hFin]
      simp only [map_mul, map_sum, mul_sum, sum_mul]
      refine sum_congr rfl fun l _ => ?_
      have hX : (X : Polynomial ℝ) ^ (n - k) = X * X ^ (n - 1 - k) := by
        rw [← pow_succ', show n - 1 - k + 1 = n - k by omega]
      rw [hX]
      simp only [map_ofNat]
      ring
    rw [sum_congr rfl hlt, ← mul_sum]
    congr 1
    -- Swap sums over k ∈ range n, l ∈ range (k + 1) to l' ∈ Icc 1 n, j ∈ range (n - l' + 1)
    have hswap :
        ∑ k ∈ range n, ∑ l ∈ range (k + 1),
          C ((2 * n + 1).choose (2 * (l + 1)) : ℝ) *
            C (OMA.S_mo_128835.A (n - (l + 1)) (k - l) : ℝ) *
            X ^ (n - 1 - k) * (X - 1) ^ (2 * k) =
        ∑ l ∈ Icc 1 n,
          C ((2 * n + 1).choose (2 * l) : ℝ) * (X - 1) ^ (2 * l - 2) *
            ∑ j ∈ range (n - l + 1),
              C (OMA.S_mo_128835.A (n - l) j : ℝ) * X ^ (n - l - j) * (X - 1) ^ (2 * j) := by
      simp_rw [mul_sum]
      rw [sum_sigma', sum_sigma']
      refine sum_nbij
        (fun p => ⟨p.2 + 1, p.1 - p.2⟩)
        ?_ ?_ ?_ ?_
      · intro p hp
        simp only [mem_sigma, mem_range, mem_Icc] at hp ⊢
        omega
      · rintro ⟨p1, p2⟩ hp ⟨q1, q2⟩ hq h
        simp only [mem_coe, mem_sigma, mem_range] at hp hq
        simp only [Sigma.mk.inj_iff, heq_eq_eq] at h ⊢
        omega
      · intro q hq
        simp only [mem_coe, mem_sigma, mem_Icc, mem_range] at hq
        refine ⟨⟨q.2 + q.1 - 1, q.1 - 1⟩, ?_, ?_⟩
        · simp only [mem_coe, mem_sigma, mem_range]; omega
        · ext <;> simp <;> omega
      · intro p hp
        simp only [mem_sigma, mem_range] at hp
        have h1 : n - 1 - p.1 = n - (p.2 + 1) - (p.1 - p.2) := by omega
        have h2 : 2 * p.1 = (2 * (p.2 + 1) - 2) + 2 * (p.1 - p.2) := by omega
        rw [h1, h2, pow_add]
        ring
    rw [hswap]
    refine sum_congr rfl fun l hl => ?_
    have hl1 : 1 ≤ l := (mem_Icc.mp hl).1
    have hln : l ≤ n := (mem_Icc.mp hl).2
    rw [ih (n - l) (by omega)]

/-! ### Part 3: Simple negative roots of `E m` and factorization of `P_n` -/

lemma eval_derivative_prod_X_sub_C {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (r : ι → ℝ) {j : ι} (hj : j ∈ s) :
    (∏ i ∈ s, (X - C (r i))).derivative.eval (r j) = ∏ i ∈ s.erase j, (r j - r i) := by
  rw [← Finset.mul_prod_erase s _ hj, derivative_mul, derivative_sub, derivative_X,
    derivative_C, sub_zero, one_mul, eval_add, eval_mul, eval_sub, eval_X, eval_C,
    sub_self, zero_mul, add_zero, eval_prod]
  refine prod_congr rfl fun i _ => ?_
  simp

lemma prod_sign_of_strictMono {k : ℕ} {r : Fin k → ℝ} (hr : StrictMono r) (j : Fin k) :
    0 < (-1 : ℝ) ^ (k - 1 - (j : ℕ)) * ∏ i ∈ univ.erase j, (r j - r i) := by
  have hsplit : univ.erase j = (univ.filter (· < j)) ∪ (univ.filter (j < ·)) := by
    ext i
    simp only [mem_erase, mem_univ, and_true, mem_union, mem_filter, true_and]
    exact ne_iff_lt_or_gt
  have hdisj : Disjoint (univ.filter (· < j)) (univ.filter (j < ·)) := by
    rw [disjoint_left]
    intro i hi1 hi2
    simp only [mem_filter, mem_univ, true_and] at hi1 hi2
    exact lt_asymm hi1 hi2
  rw [hsplit, prod_union hdisj]
  have hcard : (univ.filter (j < ·)).card = k - 1 - (j : ℕ) := by
    have hbij : (univ.filter (j < ·)).card = (Ioo (j : ℕ) k).card := by
      refine card_nbij (fun i => (i : ℕ)) ?_ ?_ ?_
      · intro i hi
        simp only [mem_coe, mem_filter, mem_univ, true_and, Finset.mem_Ioo] at hi ⊢
        exact ⟨hi, i.isLt⟩
      · intro a _ b _ h; exact Fin.ext h
      · intro m hm
        simp only [mem_coe, Finset.mem_Ioo] at hm
        exact ⟨⟨m, hm.2⟩, mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, hm.1⟩), rfl⟩
    rw [hbij, Nat.card_Ioo]
    omega
  have hneg : (-1 : ℝ) ^ (k - 1 - (j : ℕ)) * ∏ i ∈ univ.filter (j < ·), (r j - r i) =
      ∏ i ∈ univ.filter (j < ·), (r i - r j) := by
    rw [← hcard, ← prod_const, ← prod_mul_distrib]
    refine prod_congr rfl fun i _ => by ring
  have hpos1 : 0 < ∏ i ∈ univ.filter (· < j), (r j - r i) := by
    apply prod_pos
    intro i hi
    simp only [mem_filter, mem_univ, true_and] at hi
    linarith [hr hi]
  have hpos2 : 0 < ∏ i ∈ univ.filter (j < ·), (r i - r j) := by
    apply prod_pos
    intro i hi
    simp only [mem_filter, mem_univ, true_and] at hi
    linarith [hr hi]
  calc 0 < (∏ i ∈ univ.filter (· < j), (r j - r i)) *
          (∏ i ∈ univ.filter (j < ·), (r i - r j)) := mul_pos hpos1 hpos2
    _ = (-1 : ℝ) ^ (k - 1 - (j : ℕ)) *
          ((∏ i ∈ univ.filter (· < j), (r j - r i)) *
           (∏ i ∈ univ.filter (j < ·), (r j - r i))) := by rw [← hneg]; ring

lemma exists_neg_eval_sign (p : Polynomial ℝ) (hp : p.Monic) (M : ℝ) :
    ∃ x < M, 0 < (-1 : ℝ) ^ p.natDegree * p.eval x := by
  rcases eq_or_ne p.natDegree 0 with h0 | hpos
  · have hp1 : p = 1 := eq_one_of_monic_natDegree_zero hp h0
    refine ⟨M - 1, by linarith, ?_⟩
    rw [h0, hp1]; norm_num
  let q : Polynomial ℝ := C ((-1 : ℝ) ^ p.natDegree) * p.comp (-X)
  have hdeg : (p.comp (-X)).natDegree = p.natDegree := by
    rw [natDegree_comp, natDegree_neg, natDegree_X, mul_one]
  have hqdeg : q.natDegree = p.natDegree := by
    rw [natDegree_C_mul (pow_ne_zero _ (by norm_num)), hdeg]
  have hq : q.Monic := by
    have hlc : (p.comp (-X)).leadingCoeff = (-1 : ℝ) ^ p.natDegree := by
      rw [leadingCoeff_comp (by simp), hp.leadingCoeff, one_mul,
        leadingCoeff_neg, leadingCoeff_X]
    rw [Monic, leadingCoeff_mul, leadingCoeff_C, hlc, ← mul_pow]
    norm_num
  have htend : Filter.Tendsto (fun y : ℝ => q.eval y) Filter.atTop Filter.atTop :=
    Polynomial.tendsto_atTop_of_leadingCoeff_nonneg q
      (by rw [degree_eq_natDegree hq.ne_zero, hqdeg]; exact_mod_cast Nat.pos_of_ne_zero hpos)
      (by rw [hq.leadingCoeff]; norm_num)
  obtain ⟨y, hy1, hy2⟩ : ∃ y : ℝ, -M < y ∧ 0 < q.eval y := by
    have h1 := (Filter.tendsto_atTop.mp htend) 1
    rw [Filter.eventually_atTop] at h1
    obtain ⟨B, hB⟩ := h1
    refine ⟨max B (-M) + 1, by linarith [le_max_right B (-M)], ?_⟩
    have := hB (max B (-M) + 1) (by linarith [le_max_left B (-M)])
    linarith
  refine ⟨-y, by linarith, ?_⟩
  simpa [q, eval_mul, eval_C, eval_comp] using hy2

lemma poly_eq_prod_of_roots {p : Polynomial ℝ} {k : ℕ} (hp : p.Monic) (hdeg : p.natDegree = k)
    {r : Fin k → ℝ} (hr : StrictMono r) (hroot : ∀ i, p.eval (r i) = 0) :
    p = ∏ i : Fin k, (X - C (r i)) := by
  have hdvd : (∏ i : Fin k, (X - C (r i))) ∣ p := by
    apply Finset.prod_dvd_of_coprime
    · intro i _ j _ hij
      exact Polynomial.pairwise_coprime_X_sub_C hr.injective hij
    · intro i _
      exact dvd_iff_isRoot.mpr (hroot i)
  obtain ⟨q, hq⟩ := hdvd
  have hprod_monic : (∏ i : Fin k, (X - C (r i))).Monic :=
    monic_prod_of_monic _ _ fun i _ => monic_X_sub_C (r i)
  have hprod_deg : (∏ i : Fin k, (X - C (r i))).natDegree = k := by
    rw [natDegree_prod_of_monic _ _ fun i _ => monic_X_sub_C (r i)]
    simp
  have hq_ne : q ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hq; exact hp.ne_zero hq
  have hq_deg : q.natDegree = 0 := by
    have := congr_arg natDegree hq
    rw [hdeg, natDegree_mul hprod_monic.ne_zero hq_ne, hprod_deg] at this
    omega
  have hq_monic : q.Monic := by
    have := congr_arg leadingCoeff hq
    rw [hp.leadingCoeff, leadingCoeff_mul, hprod_monic.leadingCoeff, one_mul] at this
    exact this.symm
  rw [eq_one_of_monic_natDegree_zero hq_monic hq_deg, mul_one] at hq
  exact hq

lemma E_exists_neg_roots (m : ℕ) :
    ∃ r : Fin m → ℝ, StrictMono r ∧ (∀ i, r i < 0) ∧ ∀ i, (E (m + 1)).eval (r i) = 0 := by
  induction m with
  | zero => exact ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  | succ m ih =>
    · obtain ⟨r, hr_mono, hr_neg, hr_root⟩ := ih
      have hEm : E (m + 1) = ∏ i : Fin m, (X - C (r i)) :=
        poly_eq_prod_of_roots (E_monic (by omega)) (by rw [E_natDegree (by omega)]; simp)
          hr_mono hr_root
      -- Sign of E (m + 2) at each r j
      have hsign : ∀ j : Fin m, 0 < (-1 : ℝ) ^ (m - (j : ℕ)) * (E (m + 2)).eval (r j) := by
        intro j
        rw [E_succ]
        simp only [eval_add, eval_mul, eval_one, eval_C, eval_X, eval_sub]
        rw [hr_root j, mul_zero, zero_add, hEm, eval_derivative_prod_X_sub_C univ r (mem_univ j)]
        have hprod := prod_sign_of_strictMono hr_mono j
        have hfac : r j * (1 - r j) < 0 := mul_neg_of_neg_of_pos (hr_neg j) (by linarith [hr_neg j])
        have hexp : m - (j : ℕ) = (m - 1 - (j : ℕ)) + 1 := by omega
        rw [hexp, pow_succ]
        have : (-1 : ℝ) ^ (m - 1 - (j : ℕ)) * -1 * (r j * (1 - r j) * ∏ i ∈ univ.erase j, (r j - r i)) =
            (-(r j * (1 - r j))) * ((-1 : ℝ) ^ (m - 1 - (j : ℕ)) * ∏ i ∈ univ.erase j, (r j - r i)) := by ring
        rw [this]
        exact mul_pos (by linarith) hprod
      -- Helper: IVT between a < b with opposite signs gives a root in (a, b)
      have ivt_root : ∀ {a b : ℝ} {s : ℕ}, a < b →
          0 < (-1 : ℝ) ^ (s + 1) * (E (m + 2)).eval a →
          0 < (-1 : ℝ) ^ s * (E (m + 2)).eval b →
          ∃ c ∈ Set.Ioo a b, (E (m + 2)).eval c = 0 := by
        intro a b s hab ha hb
        have hcont : ContinuousOn (fun x => (E (m + 2)).eval x) (Set.Icc a b) :=
          (E (m + 2)).continuous.continuousOn
        rcases Nat.even_or_odd s with ⟨t, ht⟩ | ⟨t, ht⟩
        · have hs1 : (-1 : ℝ) ^ s = 1 := by rw [ht]; exact Even.neg_one_pow ⟨t, rfl⟩
          have hs2 : (-1 : ℝ) ^ (s + 1) = -1 := by rw [pow_succ, hs1]; norm_num
          rw [hs2] at ha; rw [hs1] at hb
          have hmem : (0 : ℝ) ∈ Set.Ioo ((E (m + 2)).eval a) ((E (m + 2)).eval b) :=
            ⟨by linarith, by linarith⟩
          exact intermediate_value_Ioo hab.le hcont hmem
        · have hs1 : (-1 : ℝ) ^ s = -1 := by rw [ht]; exact Odd.neg_one_pow ⟨t, rfl⟩
          have hs2 : (-1 : ℝ) ^ (s + 1) = 1 := by rw [pow_succ, hs1]; norm_num
          rw [hs2] at ha; rw [hs1] at hb
          have hmem : (0 : ℝ) ∈ Set.Ioo ((E (m + 2)).eval b) ((E (m + 2)).eval a) :=
            ⟨by linarith, by linarith⟩
          exact intermediate_value_Ioo' hab.le hcont hmem
      -- Define endpoints a_0 < a_1 < ... < a_{m+1} = 0
      -- where a_1 = r 0, ..., a_m = r (m-1), a_{m+1} = 0, and a_0 < a_1 has sign (-1)^(m+1)
      have h0 : 0 < (-1 : ℝ) ^ (0 : ℕ) * (E (m + 2)).eval 0 := by
        rw [pow_zero, one_mul, ← coeff_zero_eq_eval_zero, E_coeff_zero]
        norm_num
      -- Find leftmost endpoint M < (if h : 0 < m then r ⟨0, h⟩ else 0)
      let firstPt : ℝ := if h : 0 < m then r ⟨0, h⟩ else 0
      obtain ⟨M, hMlt, hMsign⟩ := exists_neg_eval_sign (E (m + 2)) (E_monic (by omega)) firstPt
      rw [E_natDegree (by omega), show m + 2 - 1 = m + 1 by omega] at hMsign
      -- For each i : Fin (m + 1), construct root c i in the i-th interval
      let pt : Fin (m + 2) → ℝ := fun idx =>
        if h0 : (idx : ℕ) = 0 then M
        else if hm : (idx : ℕ) ≤ m then r ⟨(idx : ℕ) - 1, by omega⟩
        else 0
      have hpt0 : ∀ idx : Fin (m + 2), (idx : ℕ) = 0 → pt idx = M := fun idx h => dif_pos h
      have hpt_mid : ∀ (idx : Fin (m + 2)) (h1 : (idx : ℕ) ≠ 0) (h2 : (idx : ℕ) ≤ m),
          pt idx = r ⟨(idx : ℕ) - 1, by omega⟩ := fun idx h1 h2 => by
        change (if h0 : (idx : ℕ) = 0 then M else if hm : (idx : ℕ) ≤ m then r ⟨(idx : ℕ) - 1, by omega⟩ else 0) = _
        rw [dif_neg h1, dif_pos h2]
      have hpt_last : ∀ idx : Fin (m + 2), (idx : ℕ) = m + 1 → pt idx = 0 := fun idx h => by
        change (if h0 : (idx : ℕ) = 0 then M else if hm : (idx : ℕ) ≤ m then r ⟨(idx : ℕ) - 1, by omega⟩ else 0) = _
        rw [dif_neg (by omega), dif_neg (by omega)]
      have hpt_mono : ∀ i : Fin (m + 1), pt i.castSucc < pt i.succ := by
        intro i
        have hi_le : (i : ℕ) ≤ m := by omega
        by_cases h1 : (i : ℕ) = 0
        · rw [hpt0 i.castSucc (by simpa using h1)]
          by_cases hm0 : 0 < m
          · rw [hpt_mid i.succ (by simp) (by simp; omega)]
            have heq : (⟨(i.succ : ℕ) - 1, by simp; omega⟩ : Fin m) = ⟨0, hm0⟩ := by ext; simp [h1]
            rw [heq]
            simpa [firstPt, hm0] using hMlt
          · rw [hpt_last i.succ (by simp; omega)]
            simpa [firstPt, hm0] using hMlt
        · rw [hpt_mid i.castSucc (by simpa using h1) (by simpa using hi_le)]
          by_cases h2 : (i : ℕ) + 1 ≤ m
          · rw [hpt_mid i.succ (by simp) (by simpa using h2)]
            apply hr_mono
            rw [Fin.lt_def]
            change (i.castSucc : ℕ) - 1 < (i.succ : ℕ) - 1
            simp only [Fin.val_castSucc, Fin.val_succ]
            omega
          · rw [hpt_last i.succ (by simp; omega)]
            exact hr_neg _
      have hpt_sign : ∀ idx : Fin (m + 2), 0 < (-1 : ℝ) ^ (m + 1 - (idx : ℕ)) * (E (m + 2)).eval (pt idx) := by
        intro idx
        dsimp [pt]
        split_ifs with h1 h2
        · simpa [h1] using hMsign
        · have := hsign ⟨(idx : ℕ) - 1, by omega⟩
          have hexp : m - ((idx : ℕ) - 1) = m + 1 - (idx : ℕ) := by omega
          rwa [hexp] at this
        · have hidx : (idx : ℕ) = m + 1 := by omega
          simpa [hidx] using h0
      have hex : ∀ i : Fin (m + 1), ∃ c ∈ Set.Ioo (pt i.castSucc) (pt i.succ), (E (m + 2)).eval c = 0 := by
        intro i
        have hs1 := hpt_sign i.castSucc
        have hs2 := hpt_sign i.succ
        have hexp : m + 1 - (i.castSucc : ℕ) = (m + 1 - (i.succ : ℕ)) + 1 := by simp; omega
        rw [hexp] at hs1
        exact ivt_root (hpt_mono i) hs1 hs2
      choose c hc_mem hc_root using hex
      refine ⟨c, ?_, ?_, hc_root⟩
      · intro i j hij
        have hlt1 : c i < pt i.succ := (hc_mem i).2
        have hlt2 : pt j.castSucc < c j := (hc_mem j).1
        have hle : pt i.succ ≤ pt j.castSucc := by
          have hmono : StrictMono pt := Fin.strictMono_iff_lt_succ.mpr hpt_mono
          exact hmono.monotone (by rw [Fin.le_def]; simp; exact Nat.succ_le_of_lt hij)
        linarith
      · intro i
        have hlt : c i < pt i.succ := (hc_mem i).2
        have hle : pt i.succ ≤ 0 := by
          by_cases h2 : (i : ℕ) + 1 ≤ m
          · rw [hpt_mid i.succ (by simp) (by simpa using h2)]
            exact (hr_neg _).le
          · rw [hpt_last i.succ (by simp; omega)]
        linarith

lemma strictAnti_fin_eq_rev {N : ℕ} {f : Fin N → Fin N} (hf : StrictAnti f) (i : Fin N) :
    (f i : ℕ) = N - 1 - (i : ℕ) := by
  have h1 : ∀ k : ℕ, ∀ (hk : k < N), (f ⟨k, hk⟩ : ℕ) + k ≤ N - 1 := by
    intro k
    induction k with
    | zero => intro hk; omega
    | succ k ih =>
      intro hk
      have hlt : f ⟨k + 1, hk⟩ < f ⟨k, by omega⟩ := hf (by simp [Fin.lt_def])
      have := ih (by omega)
      omega
  have h2 : ∀ d : ℕ, ∀ (i : Fin N), (i : ℕ) + d = N - 1 → d ≤ (f i : ℕ) := by
    intro d
    induction d with
    | zero => intro i _; omega
    | succ d ih =>
      intro i hi
      have hlt : f ⟨(i : ℕ) + 1, by omega⟩ < f i := hf (by simp [Fin.lt_def])
      have := ih ⟨(i : ℕ) + 1, by omega⟩ (by simp; omega)
      omega
  have h1' : (f i : ℕ) + (i : ℕ) ≤ N - 1 := by simpa using h1 i i.isLt
  have h2' := h2 (N - 1 - (i : ℕ)) i (by omega)
  omega

lemma P_eq_prod_linear (n : ℕ) :
    ∃ α : Fin n → ℝ, (∀ j, 0 < α j) ∧
      (∑ k ∈ range (n + 1), C (OMA.S_mo_128835.A n k : ℝ) * X ^ k) =
        ∏ j : Fin n, (X + C (α j)) := by
  obtain ⟨r, hr_mono, hr_neg, hr_root⟩ := E_exists_neg_roots (2 * n)
  have hEprod : E (2 * n + 1) = ∏ i : Fin (2 * n), (X - C (r i)) :=
    poly_eq_prod_of_roots (E_monic (by omega)) (by rw [E_natDegree (by omega)]; simp)
      hr_mono hr_root
  -- Every (r i)⁻¹ is also a root of E (2*n+1), hence equals r (f i)
  have hinv_root : ∀ i : Fin (2 * n), ∃ j : Fin (2 * n), r j = (r i)⁻¹ := by
    intro i
    have h0 : (E (2 * n + 1)).eval (r i)⁻¹ = 0 := by
      have hinv := E_eval_inv (m := 2 * n + 1) (by omega) (ne_of_lt (hr_neg i))
      rw [hr_root i] at hinv
      exact (mul_eq_zero.mp hinv).resolve_left (pow_ne_zero _ (ne_of_lt (hr_neg i)))
    rw [hEprod, eval_prod, Finset.prod_eq_zero_iff] at h0
    obtain ⟨j, _, hj⟩ := h0
    simp only [eval_sub, eval_X, eval_C, sub_eq_zero] at hj
    exact ⟨j, hj.symm⟩
  choose f hf using hinv_root
  have hf_anti : StrictAnti f := by
    intro a b hab
    have hlt : (r b)⁻¹ < (r a)⁻¹ := by
      have ha : r a < 0 := hr_neg a
      have hb : r b < 0 := hr_neg b
      have hrb : r a < r b := hr_mono hab
      have hab_pos : 0 < r a * r b := mul_pos_of_neg_of_neg ha hb
      have ha0 : r a ≠ 0 := ne_of_lt ha
      have hb0 : r b ≠ 0 := ne_of_lt hb
      have hdiff : (r b)⁻¹ - (r a)⁻¹ = (r a - r b) / (r a * r b) := by
        field_simp
      have hneg : (r a - r b) / (r a * r b) < 0 := div_neg_of_neg_of_pos (by linarith) hab_pos
      linarith
    rw [← hf a, ← hf b] at hlt
    exact hr_mono.lt_iff_lt.mp hlt
  have hrev : ∀ i : Fin (2 * n), r ⟨2 * n - 1 - (i : ℕ), by omega⟩ = (r i)⁻¹ := by
    intro i
    have hfeq : f i = ⟨2 * n - 1 - (i : ℕ), by omega⟩ := Fin.ext (strictAnti_fin_eq_rev hf_anti i)
    rw [← hfeq, hf i]
  let α : Fin n → ℝ := fun j => 2 - r ⟨j, by omega⟩ - (r ⟨j, by omega⟩)⁻¹
  have hα_pos : ∀ j : Fin n, 0 < α j := by
    intro j
    dsimp [α]
    have h1 : r ⟨j, by omega⟩ < 0 := hr_neg _
    have h2 : (r ⟨j, by omega⟩)⁻¹ < 0 := inv_lt_zero.mpr h1
    linarith
  refine ⟨α, hα_pos, ?_⟩
  -- Express E (2*n+1) as ∏ j : Fin n, ((X - 1)^2 + C (α j) * X)
  have hEpair : E (2 * n + 1) = ∏ j : Fin n, ((X - 1) ^ 2 + C (α j) * X) := by
    rw [hEprod]
    have hsplit : (univ : Finset (Fin (2 * n))) =
        (univ.image (fun j : Fin n => (⟨j, by omega⟩ : Fin (2 * n)))) ∪
        (univ.image (fun j : Fin n => (⟨2 * n - 1 - (j : ℕ), by omega⟩ : Fin (2 * n)))) := by
      ext i
      simp only [mem_univ, mem_union, mem_image, true_and, true_iff]
      by_cases hi : (i : ℕ) < n
      · left; exact ⟨⟨i, hi⟩, Fin.ext rfl⟩
      · right; exact ⟨⟨2 * n - 1 - (i : ℕ), by omega⟩, Fin.ext (by simp; omega)⟩
    have hdisj : Disjoint
        (univ.image (fun j : Fin n => (⟨j, by omega⟩ : Fin (2 * n))))
        (univ.image (fun j : Fin n => (⟨2 * n - 1 - (j : ℕ), by omega⟩ : Fin (2 * n)))) := by
      rw [disjoint_left]
      intro i hi1 hi2
      simp only [mem_image, mem_univ, true_and] at hi1 hi2
      obtain ⟨j1, rfl⟩ := hi1
      obtain ⟨j2, h2⟩ := hi2
      have := congr_arg Fin.val h2
      simp at this
      omega
    rw [hsplit, prod_union hdisj, prod_image, prod_image, ← prod_mul_distrib]
    · refine prod_congr rfl fun j _ => ?_
      rw [hrev ⟨j, by omega⟩]
      have hne : r ⟨j, by omega⟩ ≠ 0 := ne_of_lt (hr_neg _)
      have hmul : C (r ⟨j, by omega⟩) * C (r ⟨j, by omega⟩)⁻¹ = 1 := by
        rw [← map_mul, mul_inv_cancel₀ hne, map_one]
      dsimp [α]
      simp only [map_sub, map_ofNat]
      linear_combination hmul
    · intro a _ b _ h; exact Fin.ext (by have := congr_arg Fin.val h; simp at this; omega)
    · intro a _ b _ h; exact Fin.ext (by have := congr_arg Fin.val h; simp at this; omega)
  -- Compare evaluations at t_m = m^2 / (m + 1) for all m : ℕ
  set P : Polynomial ℝ := ∑ k ∈ range (n + 1), C (OMA.S_mo_128835.A n k : ℝ) * X ^ k
  set Q : Polynomial ℝ := ∏ j : Fin n, (X + C (α j))
  have heval : ∀ x : ℝ, 0 < x → P.eval ((x - 1) ^ 2 / x) = Q.eval ((x - 1) ^ 2 / x) := by
    intro x hx
    have hx0 : x ≠ 0 := ne_of_gt hx
    have hEq := congr_arg (fun p => p.eval x / x ^ n) (hEpair.symm.trans (E_odd_eq_A_sum n))
    have hlhs : (∏ j : Fin n, ((X - 1) ^ 2 + C (α j) * X)).eval x / x ^ n =
        Q.eval ((x - 1) ^ 2 / x) := by
      simp only [Q, eval_prod, eval_add, eval_pow, eval_sub, eval_X, eval_one, eval_mul, eval_C]
      rw [show x ^ n = ∏ _j : Fin n, x by simp, ← prod_div_distrib]
      refine prod_congr rfl fun j _ => ?_
      field_simp
    have hrhs : (∑ k ∈ range (n + 1), C (OMA.S_mo_128835.A n k : ℝ) * X ^ (n - k) * (X - 1) ^ (2 * k)).eval x /
        x ^ n = P.eval ((x - 1) ^ 2 / x) := by
      simp only [P, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, eval_sub, eval_one]
      rw [sum_div]
      refine sum_congr rfl fun k hk => ?_
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
      rw [div_pow, ← pow_mul, show x ^ n = x ^ (n - k) * x ^ k by rw [← pow_add, Nat.sub_add_cancel hkn]]
      field_simp
    rw [hlhs, hrhs] at hEq
    exact hEq.symm
  -- t_m = m^2 / (m + 1) is strictly increasing on ℕ, so P - Q has infinitely many roots
  have ht_inj : Function.Injective (fun m : ℕ => (((m : ℝ) + 1) - 1) ^ 2 / ((m : ℝ) + 1)) := by
    have hmono : StrictMono (fun m : ℕ => ((m : ℝ) ^ 2) / ((m : ℝ) + 1)) := by
      intro a b hab
      have ha : (0 : ℝ) < (a : ℝ) + 1 := by positivity
      have hb : (0 : ℝ) < (b : ℝ) + 1 := by positivity
      have ha0 : (0 : ℝ) ≤ (a : ℝ) := Nat.cast_nonneg a
      have hb0 : (0 : ℝ) ≤ (b : ℝ) := Nat.cast_nonneg b
      have hab' : (a : ℝ) < (b : ℝ) := Nat.cast_lt.mpr hab
      rw [div_lt_div_iff₀ ha hb]
      nlinarith [mul_nonneg ha0 hb0]
    simpa using hmono.injective
  by_contra hne
  have hsub_ne : P - Q ≠ 0 := sub_ne_zero.mpr hne
  have hinf : Set.Infinite {t : ℝ | (P - Q).eval t = 0} := by
    apply Set.Infinite.mono _ (Set.infinite_range_of_injective ht_inj)
    rintro _ ⟨m, rfl⟩
    change (P - Q).eval _ = 0
    rw [eval_sub, sub_eq_zero]
    exact heval ((m : ℝ) + 1) (by positivity)
  have hfin : {t : ℝ | (P - Q).eval t = 0}.Finite := by
    refine (P - Q).roots.toFinset.finite_toSet.subset ?_
    intro t ht
    change (P - Q).eval t = 0 at ht
    simp [mem_roots hsub_ne, IsRoot.def, ht]
  exact hinf hfin

/-! ### Part 4: Power series inversion and strict alternation -/

def StrictAlt (S : PowerSeries ℝ) : Prop :=
  ∀ k : ℕ, 0 < PowerSeries.coeff k S * (-1 : ℝ) ^ k

noncomputable def geomSer (c : ℝ) : PowerSeries ℝ :=
  PowerSeries.mk fun k => (-c) ^ k

lemma geomSer_mul (c : ℝ) :
    (1 + PowerSeries.C c * PowerSeries.X) * geomSer c = 1 := by
  ext m
  rw [add_mul, one_mul, map_add, mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_one]
  rcases m with _ | m
  · simp [geomSer]
  · simp [geomSer, PowerSeries.coeff_succ_X_mul, pow_succ]
    ring

lemma strictAlt_geomSer {c : ℝ} (hc : 0 < c) : StrictAlt (geomSer c) := by
  intro k
  simp only [geomSer, PowerSeries.coeff_mk]
  rw [← mul_pow, show -c * -1 = c by ring]
  exact pow_pos hc k

lemma strictAlt_mul {S₁ S₂ : PowerSeries ℝ} (h1 : StrictAlt S₁) (h2 : StrictAlt S₂) :
    StrictAlt (S₁ * S₂) := by
  intro k
  rw [powerSeries_coeff_mul_eq_sum_range, sum_mul]
  apply Finset.sum_pos _ ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ k)⟩
  intro j hj
  have hjk : j ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hj)
  have hpow : (-1 : ℝ) ^ k = (-1 : ℝ) ^ j * (-1 : ℝ) ^ (k - j) := by
    rw [← pow_add, Nat.add_sub_cancel' hjk]
  rw [hpow]
  have hrew : PowerSeries.coeff j S₁ * PowerSeries.coeff (k - j) S₂ *
      ((-1 : ℝ) ^ j * (-1 : ℝ) ^ (k - j)) =
      (PowerSeries.coeff j S₁ * (-1 : ℝ) ^ j) *
      (PowerSeries.coeff (k - j) S₂ * (-1 : ℝ) ^ (k - j)) := by ring
  rw [hrew]
  exact mul_pos (h1 j) (h2 (k - j))

lemma strictAlt_C_mul {a : ℝ} (ha : 0 < a) {S : PowerSeries ℝ} (hS : StrictAlt S) :
    StrictAlt (PowerSeries.C a * S) := by
  intro k
  rw [PowerSeries.coeff_C_mul, mul_assoc]
  exact mul_pos ha (hS k)

lemma strictAlt_prod {ι : Type*} {s : Finset ι} (hs : s.Nonempty) (f : ι → PowerSeries ℝ)
    (hf : ∀ i ∈ s, StrictAlt (f i)) : StrictAlt (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (Finset.not_nonempty_empty hs).elim
  | insert a s ha ih =>
    rw [prod_insert ha]
    rcases s.eq_empty_or_nonempty with rfl | hne
    · simpa using hf a (mem_insert_self a ∅)
    · exact strictAlt_mul (hf a (mem_insert_self a s))
        (ih hne fun i hi => hf i (mem_insert_of_mem hi))

end Mo128835Proof

open Mo128835Proof in
theorem OMA.solution : type_of% @OMA.S_mo_128835.main := by
  intro n B hB k hkn
  -- Handle n = 0 separately
  rcases n with _ | n
  · have hk0 : k = 0 := by omega
    subst hk0
    have h0 := hB 0
    simp [OMA.S_mo_128835.A] at h0
    rw [h0]
    norm_num
  -- Now n + 1 ≥ 1
  obtain ⟨α, hα_pos, hP_eq⟩ := P_eq_prod_linear (n + 1)
  set P : Polynomial ℝ := ∑ j ∈ Finset.range (n + 2), Polynomial.C (OMA.S_mo_128835.A (n + 1) j : ℝ) * Polynomial.X ^ j
  have hP_coeff : ∀ j : ℕ, P.coeff j = (OMA.S_mo_128835.A (n + 1) j : ℝ) := by
    intro j
    by_cases hj : j < n + 2
    · simp [P, Polynomial.coeff_X_pow, Finset.mem_range.mpr hj]
    · have hA0 : OMA.S_mo_128835.A (n + 1) j = 0 := by
        unfold OMA.S_mo_128835.A
        have h1 : ¬ j < n + 1 := by omega
        have h2 : ¬ j = n + 1 := by omega
        simp [h1, h2]
      rw [hA0, Int.cast_zero]
      simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      apply Finset.sum_eq_zero
      intro i hi
      have hne : j ≠ i := by simp only [Finset.mem_range] at hi; omega
      simp [hne]
  let P_ser : PowerSeries ℝ := (P : PowerSeries ℝ)
  let B_ser : PowerSeries ℝ := PowerSeries.mk fun j => (B j : ℝ)
  have hPB : P_ser * B_ser = 1 := by
    ext m
    rw [powerSeries_coeff_mul_eq_sum_range, PowerSeries.coeff_one]
    have hconv : ∑ j ∈ Finset.range (m + 1),
        PowerSeries.coeff j P_ser * PowerSeries.coeff (m - j) B_ser =
        ((∑ j ∈ Finset.range (m + 1), (OMA.S_mo_128835.A (n + 1) j : ℚ) * B (m - j) : ℚ) : ℝ) := by
      push_cast
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [P_ser, B_ser, Polynomial.coeff_coe, hP_coeff]
    rw [hconv, hB m]
    split_ifs <;> simp
  -- Construct explicit inverse G of P_ser
  let c_prod : ℝ := ∏ j : Fin (n + 1), α j
  have hc_pos : 0 < c_prod := Finset.prod_pos fun j _ => hα_pos j
  let G : PowerSeries ℝ :=
    PowerSeries.C c_prod⁻¹ * ∏ j : Fin (n + 1), geomSer (α j)⁻¹
  have hPG : P_ser * G = 1 := by
    have hP_factor : P = Polynomial.C c_prod * ∏ j : Fin (n + 1), (1 + Polynomial.C (α j)⁻¹ * Polynomial.X) := by
      rw [hP_eq]
      dsimp [c_prod]
      rw [map_prod, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ => ?_
      have hne : α j ≠ 0 := ne_of_gt (hα_pos j)
      rw [mul_add, mul_one, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hne, map_one, one_mul, add_comm]
    have hcoe_prod : ∀ (s : Finset (Fin (n + 1))) (f : Fin (n + 1) → Polynomial ℝ),
        ((∏ j ∈ s, f j : Polynomial ℝ) : PowerSeries ℝ) = ∏ j ∈ s, (f j : PowerSeries ℝ) := by
      intro s f
      induction s using Finset.induction_on with
      | empty => simp [Polynomial.coe_one]
      | insert a s ha ih => rw [Finset.prod_insert ha, Polynomial.coe_mul, ih, Finset.prod_insert ha]
    have hP_ser_eq : P_ser =
        PowerSeries.C c_prod * ∏ j : Fin (n + 1), (1 + PowerSeries.C (α j)⁻¹ * PowerSeries.X) := by
      dsimp [P_ser]
      rw [hP_factor, Polynomial.coe_mul, Polynomial.coe_C, hcoe_prod]
      congr 1
      refine Finset.prod_congr rfl fun j _ => ?_
      simp [Polynomial.coe_add, Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_X]
    rw [hP_ser_eq]
    dsimp [G]
    calc PowerSeries.C c_prod * (∏ j : Fin (n + 1), (1 + PowerSeries.C (α j)⁻¹ * PowerSeries.X)) *
          (PowerSeries.C c_prod⁻¹ * ∏ j : Fin (n + 1), geomSer (α j)⁻¹)
        = (PowerSeries.C c_prod * PowerSeries.C c_prod⁻¹) *
          ∏ j : Fin (n + 1), ((1 + PowerSeries.C (α j)⁻¹ * PowerSeries.X) * geomSer (α j)⁻¹) := by
            rw [Finset.prod_mul_distrib]; ring
      _ = 1 := by
            rw [← map_mul, mul_inv_cancel₀ (ne_of_gt hc_pos), map_one, one_mul]
            exact Finset.prod_eq_one fun j _ => geomSer_mul (α j)⁻¹
  have hBG : B_ser = G := by
    calc B_ser = 1 * B_ser := (one_mul _).symm
      _ = (G * P_ser) * B_ser := by rw [mul_comm G P_ser, hPG]
      _ = G * (P_ser * B_ser) := mul_assoc _ _ _
      _ = G := by rw [hPB, mul_one]
  have hG_alt : StrictAlt G :=
    strictAlt_C_mul (inv_pos.mpr hc_pos)
      (strictAlt_prod Finset.univ_nonempty _ fun j _ => strictAlt_geomSer (inv_pos.mpr (hα_pos j)))
  have hBk_real : 0 < (B k : ℝ) * (-1 : ℝ) ^ k := by
    have := hG_alt k
    rwa [← hBG, show PowerSeries.coeff k B_ser = (B k : ℝ) by simp [B_ser]] at this
  exact_mod_cast hBk_real
