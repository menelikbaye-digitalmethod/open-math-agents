import OMAStatements.S_oeis_a032132

/-!
Let `proj m F` be the power series in `ℚ[[y]]` formed by extracting the coefficient of `x^m`
from each `y^n`-coefficient of `F`. Evaluating the functional equation at `m = 0` gives
`2 * (B0 - y) * (1 - B0) * (1 - B0(y^2)) = 0`; since `constantCoeff B = 0`, the factors
`2`, `1 - B0`, and `1 - B0(y^2)` are units in `ℚ[[y]]`, forcing `B0 = y` and hence
`proj 0 (doubled B) = y^2` and `proj 1 (doubled B) = 0`.
Extracting `m = 1` then yields `B1 * (1 - y) = y^2`, and extracting `m = 2` and multiplying by
`(1 - y)^2` yields `B2 * (1 - y)^2 * (1 - y^2) = y^3 * (1 + y - y^2)`, matching the closed
form `⌊n^2 / 4⌋ - 1` for `n ≥ 2`.
-/

namespace OMA.P_oeis_a032132

open OMA.S_oeis_a032132
open PowerSeries

private noncomputable def proj (m : ℕ) (F : PowerSeries (Polynomial ℚ)) : PowerSeries ℚ :=
  PowerSeries.mk fun n => (coeff n F).coeff m

@[simp]
private lemma coeff_proj (m n : ℕ) (F : PowerSeries (Polynomial ℚ)) :
    coeff n (proj m F) = (coeff n F).coeff m :=
  PowerSeries.coeff_mk n _

private lemma proj_add (m : ℕ) (F G : PowerSeries (Polynomial ℚ)) :
    proj m (F + G) = proj m F + proj m G := by
  ext n
  simp

private lemma proj_sub (m : ℕ) (F G : PowerSeries (Polynomial ℚ)) :
    proj m (F - G) = proj m F - proj m G := by
  ext n
  simp

private lemma proj_two_mul (m : ℕ) (F : PowerSeries (Polynomial ℚ)) :
    proj m (2 * F) = 2 * proj m F := by
  ext n
  simp [two_mul]

private lemma proj_zero_one : proj 0 1 = 1 := by
  ext n
  cases n with
  | zero => simp
  | succ n => simp

private lemma proj_one_one : proj 1 1 = 0 := by
  ext n
  cases n with
  | zero => simp [Polynomial.coeff_one]
  | succ n => simp

private lemma proj_two_one : proj 2 1 = 0 := by
  ext n
  cases n with
  | zero => simp [Polynomial.coeff_one]
  | succ n => simp

private lemma proj_zero_X : proj 0 X = X := by
  ext n
  by_cases hn : n = 1 <;> simp [PowerSeries.coeff_X, hn]

private lemma proj_one_X : proj 1 X = 0 := by
  ext n
  by_cases hn : n = 1 <;> simp [PowerSeries.coeff_X, hn, Polynomial.coeff_one]

private lemma proj_two_X : proj 2 X = 0 := by
  ext n
  by_cases hn : n = 1 <;> simp [PowerSeries.coeff_X, hn, Polynomial.coeff_one]

private lemma poly_mul_coeff_zero (P Q : Polynomial ℚ) :
    (P * Q).coeff 0 = P.coeff 0 * Q.coeff 0 := by
  simp [Polynomial.coeff_mul]

private lemma poly_mul_coeff_one (P Q : Polynomial ℚ) :
    (P * Q).coeff 1 = P.coeff 0 * Q.coeff 1 + P.coeff 1 * Q.coeff 0 := by
  rw [Polynomial.coeff_mul]
  have h1 : Finset.HasAntidiagonal.antidiagonal (1 : ℕ) = {(0, 1), (1, 0)} := by decide
  rw [h1, Finset.sum_insert (by decide), Finset.sum_singleton]

private lemma poly_mul_coeff_two (P Q : Polynomial ℚ) :
    (P * Q).coeff 2 =
      P.coeff 0 * Q.coeff 2 + P.coeff 1 * Q.coeff 1 + P.coeff 2 * Q.coeff 0 := by
  rw [Polynomial.coeff_mul]
  have h2 : Finset.HasAntidiagonal.antidiagonal (2 : ℕ) = {(0, 2), (1, 1), (2, 0)} := by decide
  rw [h2, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  ring

private lemma proj_zero_mul (F G : PowerSeries (Polynomial ℚ)) :
    proj 0 (F * G) = proj 0 F * proj 0 G := by
  ext n
  simp [PowerSeries.coeff_mul]

private lemma proj_one_mul (F G : PowerSeries (Polynomial ℚ)) :
    proj 1 (F * G) = proj 0 F * proj 1 G + proj 1 F * proj 0 G := by
  ext n
  simp [PowerSeries.coeff_mul, poly_mul_coeff_one, Finset.sum_add_distrib]

private lemma proj_two_mul_series (F G : PowerSeries (Polynomial ℚ)) :
    proj 2 (F * G) =
      proj 0 F * proj 2 G + proj 1 F * proj 1 G + proj 2 F * proj 0 G := by
  ext n
  simp [PowerSeries.coeff_mul, poly_mul_coeff_two, Finset.sum_add_distrib, add_assoc]

private lemma proj_zero_pow_two (F : PowerSeries (Polynomial ℚ)) :
    proj 0 (F ^ 2) = proj 0 F ^ 2 := by
  rw [sq, sq, proj_zero_mul]

private lemma proj_one_pow_two (F : PowerSeries (Polynomial ℚ)) :
    proj 1 (F ^ 2) = 2 * proj 0 F * proj 1 F := by
  rw [sq, proj_one_mul]
  ring

private lemma proj_zero_C_X : proj 0 (C Polynomial.X) = 0 := by
  ext n
  cases n <;> simp

private lemma proj_one_C_X : proj 1 (C Polynomial.X) = 1 := by
  ext n
  cases n <;> simp

private lemma proj_two_C_X : proj 2 (C Polynomial.X) = 0 := by
  ext n
  cases n <;> simp [Polynomial.coeff_X]

private lemma constantCoeff_proj_zero {F : PowerSeries (Polynomial ℚ)}
    (hF : constantCoeff F = 0) : constantCoeff (proj 0 F) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff] at hF ⊢
  simp [hF]

private lemma constantCoeff_doubled {F : PowerSeries (Polynomial ℚ)}
    (hF : constantCoeff F = 0) : constantCoeff (doubled F) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff] at hF ⊢
  simp [doubled, hF]

private lemma unit_two : IsUnit (2 : PowerSeries ℚ) := by
  rw [PowerSeries.isUnit_iff_constantCoeff, map_ofNat]
  exact isUnit_iff_ne_zero.mpr (by norm_num)

private lemma unit_one_sub {f : PowerSeries ℚ} (hf : constantCoeff f = 0) :
    IsUnit (1 - f) := by
  rw [PowerSeries.isUnit_iff_constantCoeff, map_sub, map_one, hf, sub_zero]
  exact isUnit_one

private lemma proj_zero_doubled_of_X {B : PowerSeries (Polynomial ℚ)} (hB0 : proj 0 B = X) :
    proj 0 (doubled B) = X ^ 2 := by
  ext n
  rw [coeff_proj, doubled, PowerSeries.coeff_mk, PowerSeries.coeff_X_pow]
  by_cases hn : Even n
  · simp only [if_pos hn, Polynomial.coeff_expand (by decide : 0 < 2) _ 0, Nat.dvd_zero,
      if_true, Nat.zero_div]
    rw [← coeff_proj 0 (n / 2) B, hB0, PowerSeries.coeff_X]
    obtain ⟨k, rfl⟩ := hn
    by_cases hk : k = 1
    · subst hk; simp
    · have hk2 : k + k ≠ 2 := by omega
      have hdiv : (k + k) / 2 ≠ 1 := by omega
      simp [hk2, hdiv]
  · simp only [if_neg hn, Polynomial.coeff_zero]
    have hne : n ≠ 2 := fun h => hn (h ▸ (by decide : Even 2))
    simp [hne]

private lemma proj_one_doubled (B : PowerSeries (Polynomial ℚ)) :
    proj 1 (doubled B) = 0 := by
  ext n
  rw [coeff_proj, doubled, PowerSeries.coeff_mk, map_zero]
  split_ifs with hn
  · rw [Polynomial.coeff_expand (by decide : 0 < 2)]
    simp [show ¬ 2 ∣ 1 by decide]
  · simp

private lemma coeff_X_pow_mul_series (k n : ℕ) (F : PowerSeries ℚ) :
    coeff n (X ^ k * F) = if k ≤ n then coeff (n - k) F else 0 := by
  rw [PowerSeries.coeff_mul]
  split_ifs with hkn
  · rw [Finset.sum_eq_single (k, n - k)]
    · simp [PowerSeries.coeff_X_pow]
    · intro p hp hne
      have hp' : p.1 + p.2 = n := by simpa using hp
      rw [PowerSeries.coeff_X_pow]
      split_ifs with h1
      · exfalso; apply hne; ext <;> omega
      · simp
    · intro hnot
      have hnot' : ¬ k + (n - k) = n := fun h => hnot (by simpa using h)
      exfalso; apply hnot'; omega
  · apply Finset.sum_eq_zero
    intro p hp
    have hp' : p.1 + p.2 = n := by simpa using hp
    have hne : p.1 ≠ k := by omega
    simp [PowerSeries.coeff_X_pow, hne]

private noncomputable def targetSeries : PowerSeries ℚ :=
  PowerSeries.mk fun n => if 2 ≤ n then ((n ^ 2 / 4 - 1 : ℕ) : ℚ) else 0

private lemma targetSeries_recurrence (n : ℕ) (hn : 6 ≤ n) :
    ((n ^ 2 / 4 - 1 : ℕ) : ℚ) - 2 * (((n - 1) ^ 2 / 4 - 1 : ℕ) : ℚ) +
      2 * (((n - 3) ^ 2 / 4 - 1 : ℕ) : ℚ) - (((n - 4) ^ 2 / 4 - 1 : ℕ) : ℚ) = 0 := by
  have h1 : 4 ≤ n ^ 2 := by nlinarith
  have h2 : 4 ≤ (n - 1) ^ 2 := by
    have h5 : 5 ≤ n - 1 := by omega
    nlinarith
  have h3 : 4 ≤ (n - 3) ^ 2 := by
    have h3' : 3 ≤ n - 3 := by omega
    nlinarith
  have h4 : 4 ≤ (n - 4) ^ 2 := by
    have h2' : 2 ≤ n - 4 := by omega
    nlinarith
  rw [Nat.cast_sub (Nat.div_pos h1 (by decide)),
      Nat.cast_sub (Nat.div_pos h2 (by decide)),
      Nat.cast_sub (Nat.div_pos h3 (by decide)),
      Nat.cast_sub (Nat.div_pos h4 (by decide))]
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · obtain ⟨t, rfl⟩ : ∃ t, k = t + 3 := ⟨k - 3, by omega⟩
    rw [show t + 3 + (t + 3) = 2 * t + 6 by omega,
        show 2 * t + 6 - 1 = 2 * t + 5 by omega,
        show 2 * t + 6 - 3 = 2 * t + 3 by omega,
        show 2 * t + 6 - 4 = 2 * (t + 1) by omega]
    have e0 : (2 * t + 6) ^ 2 / 4 = (t + 3) ^ 2 := by
      rw [show (2 * t + 6) ^ 2 = 4 * (t + 3) ^ 2 by ring, Nat.mul_div_right _ (by decide)]
    have e1 : (2 * t + 5) ^ 2 / 4 = t ^ 2 + 5 * t + 6 := by
      rw [show (2 * t + 5) ^ 2 = 4 * (t ^ 2 + 5 * t + 6) + 1 by ring, Nat.mul_add_div (by decide)]
    have e3 : (2 * t + 3) ^ 2 / 4 = t ^ 2 + 3 * t + 2 := by
      rw [show (2 * t + 3) ^ 2 = 4 * (t ^ 2 + 3 * t + 2) + 1 by ring, Nat.mul_add_div (by decide)]
    have e4 : (2 * (t + 1)) ^ 2 / 4 = (t + 1) ^ 2 := by
      rw [show (2 * (t + 1)) ^ 2 = 4 * (t + 1) ^ 2 by ring, Nat.mul_div_right _ (by decide)]
    rw [e0, e1, e3, e4]
    push_cast
    ring
  · obtain ⟨t, rfl⟩ : ∃ t, k = t + 3 := ⟨k - 3, by omega⟩
    rw [show 2 * (t + 3) + 1 = 2 * t + 7 by omega,
        show 2 * t + 7 - 1 = 2 * (t + 3) by omega,
        show 2 * t + 7 - 3 = 2 * (t + 2) by omega,
        show 2 * t + 7 - 4 = 2 * t + 3 by omega]
    have e0 : (2 * t + 7) ^ 2 / 4 = t ^ 2 + 7 * t + 12 := by
      rw [show (2 * t + 7) ^ 2 = 4 * (t ^ 2 + 7 * t + 12) + 1 by ring, Nat.mul_add_div (by decide)]
    have e1 : (2 * (t + 3)) ^ 2 / 4 = (t + 3) ^ 2 := by
      rw [show (2 * (t + 3)) ^ 2 = 4 * (t + 3) ^ 2 by ring, Nat.mul_div_right _ (by decide)]
    have e3 : (2 * (t + 2)) ^ 2 / 4 = (t + 2) ^ 2 := by
      rw [show (2 * (t + 2)) ^ 2 = 4 * (t + 2) ^ 2 by ring, Nat.mul_div_right _ (by decide)]
    have e4 : (2 * t + 3) ^ 2 / 4 = t ^ 2 + 3 * t + 2 := by
      rw [show (2 * t + 3) ^ 2 = 4 * (t ^ 2 + 3 * t + 2) + 1 by ring, Nat.mul_add_div (by decide)]
    rw [e0, e1, e3, e4]
    push_cast
    ring

private lemma targetSeries_eq :
    targetSeries * (1 - X) ^ 2 * (1 - X ^ 2) = X ^ 3 * (1 + X - X ^ 2) := by
  have hl : targetSeries * (1 - X) ^ 2 * (1 - X ^ 2) =
      targetSeries - (X ^ 1 * targetSeries + X ^ 1 * targetSeries) +
        (X ^ 3 * targetSeries + X ^ 3 * targetSeries) - X ^ 4 * targetSeries := by
    ring
  have hr : X ^ 3 * (1 + X - X ^ 2) = (X ^ 3 + X ^ 4 - X ^ 5 : PowerSeries ℚ) := by ring
  rw [hl, hr]
  ext n
  simp only [map_sub, map_add, coeff_X_pow_mul_series]
  by_cases hn : n < 6
  · interval_cases n <;> simp [targetSeries, PowerSeries.coeff_X_pow] <;> ring
  · have hn6 : 6 ≤ n := by omega
    have hcoeff_r :
        coeff n (X ^ 3 : PowerSeries ℚ) + coeff n (X ^ 4 : PowerSeries ℚ) -
          coeff n (X ^ 5 : PowerSeries ℚ) = 0 := by
      simp [PowerSeries.coeff_X_pow, show n ≠ 3 by omega, show n ≠ 4 by omega,
        show n ≠ 5 by omega]
    rw [hcoeff_r]
    simp only [targetSeries, PowerSeries.coeff_mk, show 2 ≤ n by omega,
      show 1 ≤ n by omega, show 2 ≤ n - 1 by omega, show 3 ≤ n by omega,
      show 2 ≤ n - 3 by omega, show 4 ≤ n by omega, show 2 ≤ n - 4 by omega, if_true]
    have hrec := targetSeries_recurrence n hn6
    linarith

end OMA.P_oeis_a032132

open OMA.S_oeis_a032132 OMA.P_oeis_a032132 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a032132.main := by
  intro B hB n hn
  rcases hB with ⟨hconst, heq⟩
  set B0 := proj 0 B
  set B1 := proj 1 B
  set B2 := proj 2 B
  set D0 := proj 0 (doubled B)
  have hB0_const : constantCoeff B0 = 0 := constantCoeff_proj_zero hconst
  have hD0_const : constantCoeff D0 = 0 := constantCoeff_proj_zero (constantCoeff_doubled hconst)
  have heq0 := congrArg (proj 0) heq
  simp only [proj_two_mul, proj_zero_mul, proj_sub, proj_add, proj_zero_one,
    proj_zero_X, proj_zero_C_X, proj_zero_pow_two, zero_mul] at heq0
  have heq0' : 2 * (B0 - X) * (1 - B0) * (1 - D0) = 0 := by
    simpa only [mul_assoc] using heq0
  have h2u : IsUnit (2 : PowerSeries ℚ) := unit_two
  have hB0u : IsUnit (1 - B0) := unit_one_sub hB0_const
  have hD0u : IsUnit (1 - D0) := unit_one_sub hD0_const
  have hB0_sub : B0 - X = 0 := by
    rcases mul_eq_zero.mp heq0' with h | h
    · rcases mul_eq_zero.mp h with h | h
      · rcases mul_eq_zero.mp h with h | h
        · exact absurd h h2u.ne_zero
        · exact h
      · exact absurd h hB0u.ne_zero
    · exact absurd h hD0u.ne_zero
  have hB0 : B0 = X := sub_eq_zero.mp hB0_sub
  have hD0 : D0 = X ^ 2 := proj_zero_doubled_of_X hB0
  have hD1 : proj 1 (doubled B) = 0 := proj_one_doubled B
  have heq1 := congrArg (proj 1) heq
  simp only [proj_two_mul, proj_one_mul, proj_sub, proj_add, proj_zero_one, proj_one_one,
    proj_zero_X, proj_one_X, proj_zero_C_X, proj_one_C_X, proj_zero_mul, proj_zero_pow_two,
    zero_mul, zero_add, one_mul] at heq1
  change 2 * (B0 - X) * (1 - B0) * (0 - proj 1 (doubled B)) +
      (2 * (B0 - X) * (0 - B1) + 2 * (B1 - 0) * (1 - B0)) * (1 - D0) =
      B0 ^ 2 * (1 - D0) + (1 + B0) * D0 * (1 - B0) at heq1
  rw [hB0, hD0, hD1] at heq1
  have heq1' : 2 * B1 * (1 - X) * (1 - X ^ 2) = 2 * X ^ 2 * (1 - X ^ 2) := by
    calc 2 * B1 * (1 - X) * (1 - X ^ 2)
        = 2 * (X - X) * (1 - X) * (0 - 0) +
            (2 * (X - X) * (0 - B1) + 2 * (B1 - 0) * (1 - X)) * (1 - X ^ 2) := by ring
      _ = X ^ 2 * (1 - X ^ 2) + (1 + X) * X ^ 2 * (1 - X) := heq1
      _ = 2 * X ^ 2 * (1 - X ^ 2) := by ring
  have hX_const : constantCoeff (X : PowerSeries ℚ) = 0 := PowerSeries.constantCoeff_X
  have hX2_const : constantCoeff (X ^ 2 : PowerSeries ℚ) = 0 := by
    rw [map_pow, hX_const, zero_pow (by decide)]
  have h1Xu : IsUnit (1 - X : PowerSeries ℚ) := unit_one_sub hX_const
  have h1X2u : IsUnit (1 - X ^ 2 : PowerSeries ℚ) := unit_one_sub hX2_const
  have hB1 : B1 * (1 - X) = X ^ 2 := by
    apply h1X2u.mul_right_cancel
    apply h2u.mul_left_cancel
    calc 2 * (B1 * (1 - X) * (1 - X ^ 2))
        = 2 * B1 * (1 - X) * (1 - X ^ 2) := by ring
      _ = 2 * X ^ 2 * (1 - X ^ 2) := heq1'
      _ = 2 * (X ^ 2 * (1 - X ^ 2)) := by ring
  have heq2 := congrArg (proj 2) heq
  simp only [proj_two_mul, proj_two_mul_series, proj_one_mul, proj_zero_mul,
    proj_sub, proj_add, proj_zero_one, proj_one_one, proj_two_one,
    proj_zero_X, proj_one_X, proj_two_X, proj_zero_C_X, proj_one_C_X, proj_two_C_X,
    proj_zero_pow_two, proj_one_pow_two, zero_mul, zero_add, add_zero, one_mul] at heq2
  change 2 * (B0 - X) * (1 - B0) * (0 - proj 2 (doubled B)) +
      (2 * (B0 - X) * (0 - B1) + 2 * (B1 - 0) * (1 - B0)) * (0 - proj 1 (doubled B)) +
      (2 * (B0 - X) * (0 - B2) + 2 * (B1 - 0) * (0 - B1) + 2 * (B2 - 0) * (1 - B0)) *
        (1 - D0) =
      B0 ^ 2 * (0 - proj 1 (doubled B)) + 2 * B0 * B1 * (1 - D0) +
        ((1 + B0) * D0 * (0 - B1) +
          ((1 + B0) * proj 1 (doubled B) + B1 * D0) * (1 - B0)) at heq2
  rw [hB0, hD0, hD1] at heq2
  have heq2_simp : 2 * (B2 * (1 - X) * (1 - X ^ 2) - B1 ^ 2 * (1 - X ^ 2)) =
      2 * X * B1 * (1 - 2 * X ^ 2) := by
    calc 2 * (B2 * (1 - X) * (1 - X ^ 2) - B1 ^ 2 * (1 - X ^ 2))
        = 2 * (X - X) * (1 - X) * (0 - proj 2 (doubled B)) +
            (2 * (X - X) * (0 - B1) + 2 * (B1 - 0) * (1 - X)) * (0 - 0) +
            (2 * (X - X) * (0 - B2) + 2 * (B1 - 0) * (0 - B1) +
              2 * (B2 - 0) * (1 - X)) * (1 - X ^ 2) := by ring
      _ = X ^ 2 * (0 - 0) + 2 * X * B1 * (1 - X ^ 2) +
            ((1 + X) * X ^ 2 * (0 - B1) +
              ((1 + X) * 0 + B1 * X ^ 2) * (1 - X)) := heq2
      _ = 2 * X * B1 * (1 - 2 * X ^ 2) := by ring
  have hB2_eq1 : B2 * (1 - X) * (1 - X ^ 2) = B1 ^ 2 * (1 - X ^ 2) + X * B1 * (1 - 2 * X ^ 2) := by
    apply h2u.mul_left_cancel
    linear_combination heq2_simp
  have hB2_eq2 : B2 * (1 - X) ^ 3 * (1 - X ^ 2) = (1 - X) * (X ^ 3 * (1 + X - X ^ 2)) := by
    calc B2 * (1 - X) ^ 3 * (1 - X ^ 2)
        = (B2 * (1 - X) * (1 - X ^ 2)) * (1 - X) ^ 2 := by ring
      _ = (B1 ^ 2 * (1 - X ^ 2) + X * B1 * (1 - 2 * X ^ 2)) * (1 - X) ^ 2 := by rw [hB2_eq1]
      _ = (B1 * (1 - X)) ^ 2 * (1 - X ^ 2) + X * (B1 * (1 - X)) * (1 - X) * (1 - 2 * X ^ 2) := by ring
      _ = (X ^ 2) ^ 2 * (1 - X ^ 2) + X * (X ^ 2) * (1 - X) * (1 - 2 * X ^ 2) := by rw [hB1]
      _ = (1 - X) * (X ^ 3 * (1 + X - X ^ 2)) := by ring
  have hB2_eq3 : B2 * (1 - X) ^ 2 * (1 - X ^ 2) = X ^ 3 * (1 + X - X ^ 2) := by
    apply h1Xu.mul_left_cancel
    calc (1 - X) * (B2 * (1 - X) ^ 2 * (1 - X ^ 2))
        = B2 * (1 - X) ^ 3 * (1 - X ^ 2) := by ring
      _ = (1 - X) * (X ^ 3 * (1 + X - X ^ 2)) := hB2_eq2
  have hB2 : B2 = targetSeries := by
    apply h1X2u.mul_right_cancel
    apply (h1Xu.pow 2).mul_right_cancel
    calc B2 * (1 - X ^ 2) * (1 - X) ^ 2
        = B2 * (1 - X) ^ 2 * (1 - X ^ 2) := by ring
      _ = targetSeries * (1 - X) ^ 2 * (1 - X ^ 2) := hB2_eq3.trans targetSeries_eq.symm
      _ = targetSeries * (1 - X ^ 2) * (1 - X) ^ 2 := by ring
  have hcoeff := congrArg (coeff n) hB2
  simpa [B2, targetSeries, hn] using hcoeff
