import OMAStatements.S_oeis_a279212
import Mathlib

/-!
# Odd entries in the visible-cell array

The column argument follows Alec Jones. The row and diagonal assertions use
the bivariate parity kernel. The diagonal proof isolates one power-series
root of the transformed kernel, then distinguishes its rational field from
the image of substitution by parity of Laurent order.
-/

namespace VisibleParity

open OMA.S_oeis_a279212 Finset

private def place (i j : ℕ) : ℕ := (i + j) * (i + j + 1) / 2 + j

private theorem tri_succ (n : ℕ) :
    (n + 1) * (n + 1 + 1) / 2 = n * (n + 1) / 2 + n + 1 := by
  have he : (n + 1) * (n + 1 + 1) = n * (n + 1) + 2 * (n + 1) := by ring
  omega

private theorem place_lt_of_sum_lt {i j k l : ℕ} (h : i + j < k + l) :
    place i j < place k l := by
  have hm : (i + j + 1) * (i + j + 1 + 1) ≤ (k + l) * (k + l + 1) := by
    exact Nat.mul_le_mul (by omega) (by omega)
  have hd := Nat.div_le_div_right (c := 2) hm
  rw [tri_succ] at hd
  unfold place
  omega

private theorem place_col {i j k : ℕ} (h : k < i) : place k j < place i j :=
  place_lt_of_sum_lt (by omega)

private theorem place_row {i j k : ℕ} (h : k < j) : place i k < place i j :=
  place_lt_of_sum_lt (by omega)

private theorem place_anti {i j k : ℕ} (h : k < j) : place (i + j - k) k < place i j := by
  have he : i + j - k + k = i + j := by omega
  unfold place
  rw [he]
  omega

private theorem place_diag {i j k : ℕ} (h : k < min i j) :
    place (i - k - 1) (j - k - 1) < place i j :=
  place_lt_of_sum_lt (by omega)

private theorem fuel_stable {f g i j : ℕ} (hf : place i j < f) (hg : place i j < g) :
    Tf f i j = Tf g i j := by
  induction f generalizing g i j with
  | zero => omega
  | succ f ih =>
    cases g with
    | zero => omega
    | succ g =>
      rw [Tf, Tf]
      split_ifs
      · rfl
      · congr 1
        · congr 1
          · congr 1
            · apply Finset.sum_congr rfl
              intro k hk
              have h := place_col (j := j) (mem_range.mp hk)
              exact ih (by omega) (by omega)
            · apply Finset.sum_congr rfl
              intro k hk
              have h := place_row (i := i) (mem_range.mp hk)
              exact ih (by omega) (by omega)
          · apply Finset.sum_congr rfl
            intro k hk
            have h := place_anti (i := i) (mem_range.mp hk)
            exact ih (by omega) (by omega)
        · apply Finset.sum_congr rfl
          intro k hk
          have h := place_diag (mem_range.mp hk)
          exact ih (by omega) (by omega)

private theorem exact_recurrence (i j : ℕ) :
    T i j = if i = 0 ∧ j = 0 then 1 else
      (∑ k ∈ range i, T k j) + (∑ k ∈ range j, T i k) +
      (∑ k ∈ range j, T (i + j - k) k) +
      (∑ k ∈ range (min i j), T (i - k - 1) (j - k - 1)) := by
  change Tf (place i j + 1) i j = _
  rw [Tf]
  split_ifs
  · rfl
  · congr 1
    · congr 1
      · congr 1
        · apply Finset.sum_congr rfl
          intro k hk
          exact fuel_stable (place_col (mem_range.mp hk)) (Nat.lt_succ_self _)
        · apply Finset.sum_congr rfl
          intro k hk
          exact fuel_stable (place_row (mem_range.mp hk)) (Nat.lt_succ_self _)
      · apply Finset.sum_congr rfl
        intro k hk
        exact fuel_stable (place_anti (mem_range.mp hk)) (Nat.lt_succ_self _)
    · apply Finset.sum_congr rfl
      intro k hk
      exact fuel_stable (place_diag (mem_range.mp hk)) (Nat.lt_succ_self _)

end VisibleParity

namespace VisibleParity

open OMA.S_oeis_a279212 Finset

noncomputable section

private abbrev F := ZMod 2
private abbrev S := PowerSeries F
private abbrev B := PowerSeries S
open PowerSeries (C coeff)

private def x : B := PowerSeries.X
private def y : B := C PowerSeries.X
private def grid (f : ℕ → ℕ → F) : B := PowerSeries.mk fun i => PowerSeries.mk (f i)

private theorem grid_ext {a b : B} (h : ∀ i j, coeff j (coeff i a) = coeff j (coeff i b)) :
    a = b := PowerSeries.ext fun i => PowerSeries.ext (h i)

@[simp] private theorem coeff_grid (f : ℕ → ℕ → F) (i j : ℕ) :
    coeff j (coeff i (grid f)) = f i j := by simp [grid]

@[simp] private theorem coeff_x_zero (a : B) (j : ℕ) : coeff j (coeff 0 (x * a)) = 0 := by
  simp [x]

@[simp] private theorem coeff_x_succ (a : B) (i j : ℕ) :
    coeff j (coeff (i + 1) (x * a)) = coeff j (coeff i a) := by simp [x]

@[simp] private theorem coeff_y_zero (a : B) (i : ℕ) : coeff 0 (coeff i (y * a)) = 0 := by
  simp [y]

@[simp] private theorem coeff_y_succ (a : B) (i j : ℕ) :
    coeff (j + 1) (coeff i (y * a)) = coeff j (coeff i a) := by simp [y]

private theorem coeff_C_succ (a : S) (i j : ℕ) :
    coeff j (coeff (i + 1) (C a : B)) = 0 := by
  rw [PowerSeries.coeff_C, if_neg (by omega), map_zero]

@[simp] private theorem double_zero (a : F) : a + a = 0 := by
  rw [← two_mul, show (2 : F) = 0 by decide, zero_mul]

private def parity (i j : ℕ) : F := T i j
private def P : B := grid parity
private def v : B := grid fun i j => ∑ k ∈ range i, parity k j
private def h : B := grid fun i j => ∑ k ∈ range j, parity i k
private def d : B := grid fun i j => ∑ k ∈ range (min i j), parity (i - k - 1) (j - k - 1)
private def a : B := grid fun i j => ∑ k ∈ range j, parity (i + j - k) k
private def A : S := PowerSeries.mk fun j => ∑ k ∈ range (j + 1), parity (j - k) k

private theorem parity_equation : P = 1 + v + h + a + d := by
  apply grid_ext
  intro i j
  have hr := congrArg (fun n : ℕ => (n : F)) (exact_recurrence i j)
  by_cases hn : i = 0 ∧ j = 0
  · obtain ⟨rfl, rfl⟩ := hn
    simpa only [P, parity, v, h, d, a, map_add, coeff_grid, sum_range_zero, Nat.min_self,
      add_zero, PowerSeries.coeff_one, if_true, and_self, Nat.cast_one] using hr
  · have he : coeff j (coeff i (1 : B)) = 0 := by
      by_cases hi : i = 0
      · subst i
        have hj : j ≠ 0 := fun hj => hn ⟨rfl, hj⟩
        simp [PowerSeries.coeff_one, hj]
      · simp [PowerSeries.coeff_one, hi]
    simp only [if_neg hn, Nat.cast_add, Nat.cast_sum] at hr
    simpa only [P, v, h, a, d, map_add, coeff_grid, he, zero_add, parity] using hr

private theorem v_eq : (1 + x) * v = x * P := by
  apply grid_ext
  intro i j
  cases i with
  | zero => simp only [add_mul, one_mul, map_add, coeff_x_zero, v, coeff_grid, sum_range_zero, add_zero]
  | succ i =>
      simp only [add_mul, one_mul, map_add, v, P, coeff_grid, coeff_x_succ, sum_range_succ]
      rw [add_comm (∑ k ∈ range i, parity k j), add_assoc, double_zero, add_zero]

private theorem h_eq : (1 + y) * h = y * P := by
  apply grid_ext
  intro i j
  cases j with
  | zero => simp only [add_mul, one_mul, map_add, coeff_y_zero, h, coeff_grid, sum_range_zero, add_zero]
  | succ j =>
      simp only [add_mul, one_mul, map_add, h, P, coeff_grid, coeff_y_succ, sum_range_succ]
      rw [add_comm (∑ k ∈ range j, parity i k), add_assoc, double_zero, add_zero]

private theorem d_eq : (1 + x * y) * d = x * y * P := by
  apply grid_ext
  intro i j
  rw [add_mul, one_mul, mul_assoc x y d, mul_assoc x y P]
  cases i with
  | zero => simp only [map_add, coeff_x_zero, d, coeff_grid, Nat.zero_min, sum_range_zero, add_zero]
  | succ i =>
    cases j with
    | zero => simp only [map_add, coeff_x_succ, coeff_y_zero, d, coeff_grid, Nat.min_zero,
        sum_range_zero, add_zero]
    | succ j =>
      simp only [map_add, d, P, coeff_grid, coeff_x_succ, coeff_y_succ, Nat.succ_min_succ]
      rw [Finset.sum_range_succ']
      simp only [Nat.sub_zero, Nat.add_sub_add_right, Nat.add_sub_cancel]
      rw [add_comm (∑ k ∈ range (min i j), parity (i - k - 1) (j - k - 1)),
        add_assoc, double_zero, add_zero]

private theorem a_eq : (x + y) * a = y * P + y * C A := by
  apply grid_ext
  intro i j
  rw [add_mul]
  cases i with
  | zero =>
    cases j with
    | zero => simp only [map_add, coeff_x_zero, coeff_y_zero, add_zero]
    | succ j =>
      simp only [map_add, coeff_x_zero, zero_add, coeff_y_succ, a, P, coeff_grid,
        PowerSeries.coeff_zero_C, A, PowerSeries.coeff_mk, sum_range_succ, zero_add,
        Nat.sub_self]
      rw [← add_assoc, add_comm (parity 0 j) (∑ k ∈ range j, parity (j - k) k),
        add_assoc, double_zero, add_zero]
  | succ i =>
    cases j with
    | zero => simp only [map_add, coeff_x_succ, coeff_y_zero, a, coeff_grid, sum_range_zero, add_zero]
    | succ j =>
      simp only [map_add, coeff_x_succ, coeff_y_succ, a, P, coeff_grid,
        coeff_C_succ, add_zero, sum_range_succ]
      rw [show i + (j + 1) = (i + 1) + j by omega]
      rw [show i + 1 + j - j = i + 1 by omega]
      rw [add_comm (∑ k ∈ range j, parity (i + 1 + j - k) k), add_assoc, double_zero, add_zero]

private def D : B := (1 + x) * (1 + y) * (1 + x * y)
private def U : S := PowerSeries.X * (1 + A)
private def K : B := y * x^3 + (y + y^2 + y^3) * x^2 + (1 + y + y^2) * x + y^2
private def H : B := (1 + y) * (1 + x * y) * x + (1 + x) * (1 + x * y) * y +
  (1 + x) * (1 + y) * (x * y)

private theorem kernel_equation : K * P = D * (x + C U) := by
  have h2 : (2 : B) = 0 := by
    apply grid_ext
    intro i j
    have ht : (2 : B) = 1 + 1 := one_add_one_eq_two.symm
    calc
      _ = coeff j (coeff i ((1 : B) + 1)) := congrArg (fun t : B => coeff j (coeff i t)) ht
      _ = _ := by simp only [map_add, double_zero, map_zero]
  have hc : C U = y * (1 + C A) := by simp [U, y]
  rw [hc]
  have hv : D * v = ((1 + y) * (1 + x * y) * x) * P := by
    unfold D
    calc
      _ = ((1 + y) * (1 + x * y)) * ((1 + x) * v) := by ring
      _ = _ := by rw [v_eq]; ring
  have hh : D * h = ((1 + x) * (1 + x * y) * y) * P := by
    unfold D
    calc
      _ = ((1 + x) * (1 + x * y)) * ((1 + y) * h) := by ring
      _ = _ := by rw [h_eq]; ring
  have hd : D * d = ((1 + x) * (1 + y) * (x * y)) * P := by
    unfold D
    calc
      _ = ((1 + x) * (1 + y)) * ((1 + x * y) * d) := by ring
      _ = _ := by rw [d_eq]; ring
  have ht := congrArg (fun t : B => D * ((x + y) * t)) parity_equation
  simp only [mul_add, mul_one] at ht
  simp only [show ∀ t : B, D * ((x + y) * t) = (x + y) * (D * t) by intro t; ring] at ht
  have ha : (x + y) * (D * a) = D * (y * P + y * C A) := by
    rw [show (x+y) * (D*a) = D * ((x+y)*a) by ring, a_eq]
  rw [hv, hh, hd, ha] at ht
  have hp : (x + y) * (D + H) + D * y = K := by
    unfold D H K
    linear_combination (y + y^2 + 2*x*y + 3*x*y^2 + 2*x*y^3 + x^2 + 2*x^2*y +
      3*x^2*y^2 + 2*x^2*y^3 + x^3*y + 2*x^3*y^2) * h2
  rw [← hp]
  have hz : (((x + y) * H + D * y) * P) * 2 = 0 := by rw [h2, mul_zero]
  unfold H at hz ⊢
  linear_combination ht + hz

end

end VisibleParity

namespace VisibleParity

open OMA.S_oeis_a279212 Finset

private theorem column_bound (j : ℕ) : ∀ i, 2*j+1 < i → parity i j = 0 := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    have htail (i : ℕ) (hi : 2*j+1 ≤ i) : parity i j = ∑ k ∈ range i, parity k j := by
      have hi0 : ¬ (i = 0 ∧ j = 0) := by omega
      have hr := congrArg (fun n : ℕ => (n : F)) (exact_recurrence i j)
      simp only [if_neg hi0, Nat.cast_add, Nat.cast_sum] at hr
      change parity i j = (∑ k ∈ range i, parity k j) + (∑ k ∈ range j, parity i k) +
        (∑ k ∈ range j, parity (i + j - k) k) +
        (∑ k ∈ range (min i j), parity (i - k - 1) (j - k - 1)) at hr
      rw [hr]
      have hrow : (∑ k ∈ range j, parity i k) = 0 := by
        apply Finset.sum_eq_zero
        intro k hk
        have hk' := mem_range.mp hk
        exact ih k hk' i (by omega)
      have hanti : (∑ k ∈ range j, parity (i + j - k) k) = 0 := by
        apply Finset.sum_eq_zero
        intro k hk
        have hk' := mem_range.mp hk
        exact ih k hk' (i + j - k) (by omega)
      have hdiag : (∑ k ∈ range (min i j), parity (i - k - 1) (j - k - 1)) = 0 := by
        apply Finset.sum_eq_zero
        intro k hk
        have hk' := mem_range.mp hk
        exact ih (j - k - 1) (by omega) (i - k - 1) (by omega)
      rw [hrow, hanti, hdiag, add_zero, add_zero, add_zero]
    intro i hi
    cases i with
    | zero => omega
    | succ i =>
        rw [htail (i+1) (by omega), sum_range_succ, ← htail i (by omega), double_zero]

private theorem columns_finite (j : ℕ) : Set.Finite {i : ℕ | Odd (T i j)} := by
  apply (Set.finite_Iio (2*j+2)).subset
  intro i hi
  simp only [Set.mem_Iio]
  by_contra! h
  have hz : ((T i j : ℕ) : ZMod 2) = 0 := column_bound j i (by omega)
  have hd := (ZMod.natCast_eq_zero_iff (T i j) 2).mp hz
  exact (Nat.not_even_iff_odd.mpr hi) (even_iff_two_dvd.mpr hd)

end VisibleParity

namespace VisibleParity

open OMA.S_oeis_a279212 Finset
open PowerSeries (C coeff)
open scoped PowerSeries.WithPiTopology MvPowerSeries.WithPiTopology

noncomputable section

private def t : S := PowerSeries.X
private theorem p00 : parity 0 0 = 1 := by
  norm_num [parity, T, Tf]

private theorem p10 : parity 1 0 = 1 := by
  norm_num [parity, T, Tf, Finset.sum_range_succ]

private theorem p01 : parity 0 1 = 0 := by
  norm_num [parity, T, Tf, Finset.sum_range_succ] <;> decide

private theorem U_zero : U.constantCoeff = 0 := by simp [U]

private theorem U_one : coeff 1 U = 0 := by
  change coeff (0 + 1) (PowerSeries.X * _) = 0
  rw [PowerSeries.coeff_succ_X_mul]
  simp only [map_add, PowerSeries.coeff_one, if_true, A, PowerSeries.coeff_mk,
    sum_range_succ, sum_range_zero, Nat.sub_zero, zero_add, p00, double_zero]

private theorem U_two : coeff 2 U = 1 := by
  change coeff (1 + 1) (PowerSeries.X * _) = 1
  rw [PowerSeries.coeff_succ_X_mul]
  simp only [map_add, PowerSeries.coeff_one, if_neg (by decide : (1 : ℕ) ≠ 0), A,
    PowerSeries.coeff_mk, sum_range_succ, sum_range_zero, Nat.sub_zero, zero_add,
    Nat.sub_self, p10, p01, add_zero]

private theorem U_root : t * U^3 + (t + t^2 + t^3) * U^2 + (1 + t + t^2) * U + t^2 = 0 := by
  letI : UniformSpace F := ⊥
  have ha : PowerSeries.HasEval U :=
    (PowerSeries.HasSubst.of_constantCoeff_zero' U_zero).hasEval
  let ev := PowerSeries.aeval (R := S) ha
  have hx : ev x = U := by
    change PowerSeries.aeval ha PowerSeries.X = U
    rw [← Polynomial.coe_X, PowerSeries.aeval_coe, Polynomial.aeval_X]
  have hC (q : S) : ev (C q) = q := by
    change PowerSeries.aeval (R := S) ha (C q) = q
    rw [← Polynomial.coe_C, PowerSeries.aeval_coe, Polynomial.aeval_C]
    rfl
  have hy : ev y = t := hC t
  have hU : ev (C U) = U := hC U
  have hplus : U + U = 0 := by
    apply PowerSeries.ext
    intro n
    simp only [map_add, map_zero, double_zero]
  have hconst_e : (ev P).constantCoeff = 1 := by
    have hs := (PowerSeries.hasSum_aeval ha P).map (PowerSeries.constantCoeff (R := F)).toAddMonoidHom
      (PowerSeries.WithPiTopology.continuous_constantCoeff F)
    change HasSum (fun n => PowerSeries.constantCoeff (coeff n P • U^n)) (ev P).constantCoeff at hs
    have hn (n : ℕ) (hn : n ≠ 0) : PowerSeries.constantCoeff (coeff n P • U^n) = 0 := by
      rw [smul_eq_mul, map_mul, map_pow, U_zero, zero_pow hn, mul_zero]
    have hzero : PowerSeries.constantCoeff (coeff 0 P • U^0) = 1 := by
      simp only [pow_zero, smul_eq_mul, mul_one, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
        P, coeff_grid, p00]
    exact (hs.unique (hasSum_single 0 hn)).trans hzero
  have hnon : ev P ≠ 0 := by
    intro hP
    simpa [hP] using hconst_e
  have he := congrArg ev kernel_equation
  simp only [map_mul, map_add, hx, hU, hplus, mul_zero] at he
  have hK : ev K = 0 := (mul_eq_zero.mp he).resolve_right hnon
  simpa only [K, map_mul, map_pow, map_add, map_one, hy, hx] using hK

end

end VisibleParity

namespace VisibleParity

open Polynomial

noncomputable section

private abbrev R := Polynomial F
private abbrev QF := RatFunc F
private def Y : R := Polynomial.X
private def cubic : Polynomial R := monomial 3 Y + monomial 2 (Y+Y^2+Y^3) +
  monomial 1 (1+Y+Y^2) + monomial 0 (Y^2)

private theorem cubic_coeff_three : cubic.coeff 3 = Y := by
  simp only [cubic, Polynomial.coeff_add, Polynomial.coeff_monomial]
  norm_num

private theorem cubic_degree : cubic.natDegree = 3 := by
  apply Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
  · unfold cubic
    compute_degree
  · rw [cubic_coeff_three]
    exact Polynomial.X_ne_zero

private theorem cubic_const : cubic.coeff 0 = Y^2 := by
  simp only [cubic, Polynomial.coeff_add, Polynomial.coeff_monomial]
  norm_num

private theorem polynomial_unit_eq_one {r : R} (hr : IsUnit r) : r = 1 := by
  obtain ⟨b, hb, rfl⟩ := Polynomial.isUnit_iff.mp hr
  have h0 := hb.ne_zero
  have h1 : b = 1 := by
    rcases (show ∀ a : F, a = 0 ∨ a = 1 by decide) b with h | h
    · contradiction
    · exact h
  simp [h1]

private theorem Y_dvd_power_eq {r : R} {n : ℕ} (hr : r ∣ Y^n) : ∃ k ≤ n, r = Y^k := by
  obtain ⟨k, hk, u, hu⟩ := (dvd_prime_pow (show Prime Y from Polynomial.prime_X) _).mp hr
  have hu' : (u : R) = 1 := polynomial_unit_eq_one u.isUnit
  rw [hu', mul_one] at hu
  exact ⟨k, hk, hu⟩

private def cleared (n d : ℕ) : R :=
  Y*(Y^n)^3 + (Y+Y^2+Y^3)*(Y^n)^2*Y^d + (1+Y+Y^2)*Y^n*(Y^d)^2 + Y^2*(Y^d)^3

private theorem cleared_nonzero {n d : ℕ} (hn : n ≤ 2) (hd : d ≤ 1) : cleared n d ≠ 0 := by
  intro hz
  interval_cases n <;> interval_cases d
  · have h := congrArg (Polynomial.coeff · 0) hz
    simp [cleared, Y, add_mul, mul_add] at h
  · have h := congrArg (Polynomial.coeff · 1) hz
    simp [cleared, Y, add_mul, mul_add, ← pow_add, ← pow_mul] at h
  · have h := congrArg (Polynomial.coeff · 1) hz
    simp [cleared, Y, add_mul, mul_add, ← pow_add, ← pow_mul] at h
  · have h := congrArg (Polynomial.coeff · 3) hz
    simp [cleared, Y, add_mul, mul_add, ← pow_add, ← pow_mul] at h
    have e₁ : (X : R)*X*X^2 = X^4 := by ring
    have e₂ : (X : R)^2*X*X^2 = X^5 := by ring
    simp [e₁, e₂] at h
  · have h := congrArg (Polynomial.coeff · 3) hz
    simp [cleared, Y, add_mul, mul_add, ← pow_add, ← pow_mul] at h
  · have h := congrArg (Polynomial.coeff · 4) hz
    simp [cleared, Y, add_mul, mul_add, ← pow_add, ← pow_mul] at h
    have e : (X : R)*X^2*X^2 = X^5 := by ring
    simp [e] at h

private theorem cubic_no_rat_root (r : QF) : Polynomial.aeval r cubic ≠ 0 := by
  intro hr
  have hn : IsFractionRing.num R r ∣ Y^2 := cubic_const ▸ num_dvd_of_is_root hr
  have hd : (IsFractionRing.den R r : R) ∣ Y := by
    simpa only [Polynomial.leadingCoeff, cubic_degree, cubic_coeff_three] using
      den_dvd_of_is_root hr
  obtain ⟨n, hnle, hn⟩ := Y_dvd_power_eq hn
  obtain ⟨d, hdle, hd⟩ := Y_dvd_power_eq (by simpa only [pow_one] using hd : _ ∣ Y^1)
  let f := algebraMap R QF
  have hy : f Y ≠ 0 := by
    simpa [f, Y] using (IsFractionRing.injective R QF).ne (Polynomial.X_ne_zero (R := F))
  have hr' : r = f Y^n / f Y^d := by
    rw [← IsFractionRing.mk'_num_den R r, IsFractionRing.mk'_eq_div]
    simp only [hn, hd, f, map_pow]
  have hclear : f (cleared n d) = 0 := by
    simp only [cubic, map_add, map_mul, map_pow, map_one, aeval_monomial, pow_zero, one_pow,
      pow_one, mul_one] at hr
    rw [hr'] at hr
    simp only [cleared, map_add, map_mul, map_pow, map_one]
    have hh := congrArg (· * (f Y ^ d)^3) hr
    field_simp [f, hy] at hh ⊢
    linear_combination hh
  exact cleared_nonzero hnle hdle ((IsFractionRing.injective R QF) (hclear.trans (map_zero f).symm))

end

end VisibleParity

namespace VisibleParity

open PowerSeries (C coeff)

noncomputable section

private abbrev RB := PowerSeries R
private def rz : RB := PowerSeries.X
private def ry : RB := C Y
private def J : RB := 1 + (1+ry+ry^2)*rz + ry^2*(ry+ry^2+ry^3)*rz^2 + ry^5*rz^3
private def E : RB := (1+ry^2*rz)*(1+ry)*(1+ry^3*rz)
private def G : RB := PowerSeries.invOfUnit J 1 * E

private theorem J_zero : J.constantCoeff = (1 : R) := by
  simp [J, rz, ry]

private theorem JG : J * G = E := by
  unfold G
  rw [← mul_assoc, PowerSeries.mul_invOfUnit J 1 J_zero, one_mul]

private def pmap : R →+* S := Polynomial.coeToPowerSeries.ringHom
private def bmap : RB →+* B := PowerSeries.map pmap
private def eval0 : R →+* F := Polynomial.evalRingHom 0

private theorem G_nonzero (i : ℕ) : coeff i G ≠ 0 := by
  let f : RB →+* PowerSeries F := PowerSeries.map eval0
  have hJ : f J = 1 + PowerSeries.X := by simp [f, J, rz, ry, eval0, Y]
  have hE : f E = 1 := by simp [f, E, rz, ry, eval0, Y]
  have hm : (1 + PowerSeries.X) * f G = 1 := by
    simpa only [map_mul, hJ, hE] using congrArg f JG
  have hG (j : ℕ) : coeff j (f G) = 1 := by
    induction j with
    | zero =>
      have h := congrArg (coeff 0) hm
      simpa only [add_mul, one_mul, map_add, PowerSeries.coeff_zero_X_mul, add_zero,
        PowerSeries.coeff_zero_one] using h
    | succ j ih =>
      have h := congrArg (coeff (j + 1)) hm
      simp only [add_mul, one_mul, map_add, PowerSeries.coeff_succ_X_mul, ih,
        PowerSeries.coeff_one, if_neg (by omega : j + 1 ≠ 0)] at h
      exact (eq_neg_of_add_eq_zero_left h).trans (by decide)
  intro hz
  have h := hG i
  change coeff i (PowerSeries.map eval0 G) = 1 at h
  rw [PowerSeries.coeff_map, hz, map_zero] at h
  exact zero_ne_one h

private theorem rescale_const (q c : S) : PowerSeries.rescale q (C c) = C c := by
  apply PowerSeries.ext
  intro n
  by_cases h : n = 0 <;> simp [PowerSeries.coeff_rescale, PowerSeries.coeff_C, h]

private theorem scaled_K : PowerSeries.rescale (t^2) K = C (t^2) * bmap J := by
  simp [K, J, x, y, rz, ry, bmap, pmap, t, Y, rescale_const]
  ring

private theorem scaled_D : PowerSeries.rescale (t^2) D = bmap E := by
  simp [D, E, x, y, rz, ry, bmap, pmap, t, Y, rescale_const]
  ring_nf
  simp

private theorem scaled_P : C (t^2) * PowerSeries.rescale (t^2) P = bmap G * (C (t^2)*x + C U) := by
  have he := congrArg (PowerSeries.rescale (t^2)) kernel_equation
  simp only [map_mul, map_add, scaled_K, scaled_D, rescale_const] at he
  have hx : PowerSeries.rescale (t^2) x = C (t^2) * x := PowerSeries.rescale_X _
  rw [hx] at he
  have hg : bmap J * bmap G = bmap E := by simpa only [map_mul] using congrArg bmap JG
  have hJ0 : coeff 0 (bmap J) = 1 := by
    change coeff 0 (PowerSeries.map pmap J) = 1
    rw [PowerSeries.coeff_map, PowerSeries.coeff_zero_eq_constantCoeff_apply, J_zero, map_one]
  have hn : bmap J ≠ 0 := by
    intro hz
    rw [hz, map_zero] at hJ0
    exact zero_ne_one hJ0
  apply mul_left_cancel₀ hn
  linear_combination he - (C (t^2)*x + C U)*hg

private theorem row_formula (i : ℕ) :
    ∃ p q : R, q ≠ 0 ∧ (t^2)^(i+1) * coeff i P = pmap p + pmap q * U := by
  let prev : R := if i = 0 then 0 else coeff (i-1) G
  refine ⟨Y^2 * prev, coeff i G, G_nonzero i, ?_⟩
  have h := congrArg (coeff i) scaled_P
  have hx : coeff i (bmap G * x) = pmap prev := by
    cases i with
    | zero => simp [prev, x]
    | succ i => simp [prev, x, bmap, PowerSeries.coeff_map]
  have hY : pmap Y = t := by simp [pmap, Y, t]
  rw [mul_add, show bmap G * (C (t^2) * x) = (bmap G*x) * C (t^2) by ring] at h
  simp only [map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_mul_C, PowerSeries.coeff_rescale,
    hx] at h
  have hq : coeff i (bmap G) = pmap (coeff i G) := PowerSeries.coeff_map _ _ _
  rw [hq] at h
  simp only [map_mul, map_pow, hY, pow_succ]
  linear_combination h

end

end VisibleParity

namespace VisibleParity

open OMA.S_oeis_a279212 Finset
open PowerSeries (coeff)
open scoped LaurentSeries

noncomputable section

private abbrev L := LaurentSeries F
private def intoL : S →+* L := algebraMap S L
private def polyQ : R →+* QF := algebraMap R QF

private theorem polyS_injective : Function.Injective pmap := by
  intro a b hab
  apply Polynomial.ext
  intro j
  have h := congrArg (coeff j) hab
  simpa only [pmap, Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coeff_coe] using h

private theorem intoL_injective : Function.Injective intoL := HahnSeries.ofPowerSeries_injective

private def ratL : QF →+* L :=
  IsFractionRing.lift (g := intoL.comp pmap) (intoL_injective.comp polyS_injective)

set_option maxHeartbeats 500000 in
private theorem polyL (p : R) : ratL (polyQ p) = intoL (pmap p) :=
  IsFractionRing.lift_algebraMap (A := R) (K := QF) (g := intoL.comp pmap)
    (intoL_injective.comp polyS_injective) p

private theorem U_no_denominator {p q : R} (hq : q ≠ 0) : pmap p ≠ pmap q * U := by
  intro he
  let r := polyQ p / polyQ q
  have hqL : ratL (polyQ q) ≠ 0 := by
    rw [polyL]
    simpa only [map_zero] using intoL_injective.ne (polyS_injective.ne hq)
  have hR : ratL r = intoL U := by
    dsimp [r]
    rw [map_div₀, div_eq_iff hqL, polyL, polyL]
    rw [he, map_mul, mul_comm]
  have hY : pmap Y = t := by simp [pmap, Y, t]
  have hr : ratL (Polynomial.aeval r cubic) = 0 := by
    simp only [cubic, map_add, Polynomial.aeval_monomial, map_mul, map_pow,
      pow_one, pow_zero, mul_one]
    rw [show algebraMap R QF = polyQ from rfl]
    simp only [polyL, map_add, map_mul, map_pow, map_one, hY, hR]
    have he' := congrArg intoL U_root
    simp only [map_add, map_mul, map_pow, map_one, map_zero] at he'
    linear_combination he'
  exact cubic_no_rat_root r (ratL.injective (hr.trans (map_zero ratL).symm))

private theorem row_finite_to_polynomial (i : ℕ) (hf : Set.Finite {j : ℕ | Odd (T i j)}) :
    ∃ p : R, coeff i P = pmap p := by
  obtain ⟨N, hN⟩ := hf.bddAbove
  refine ⟨∑ j ∈ range (N + 1), Polynomial.monomial j (parity i j), ?_⟩
  apply PowerSeries.ext
  intro j
  simp only [P, coeff_grid, pmap, Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coeff_coe,
    Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with hj
  · rfl
  · have hn : ¬ Odd (T i j) := by
      intro h
      exact hj (mem_range.mpr (by have hh := hN h; omega))
    exact (ZMod.natCast_eq_zero_iff (T i j) 2).mpr (even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp hn))

private theorem rows_infinite (i : ℕ) : Set.Infinite {j : ℕ | Odd (T i j)} := by
  intro hf
  obtain ⟨p, hp⟩ := row_finite_to_polynomial i hf
  obtain ⟨b, q, hq, he⟩ := row_formula i
  rw [hp] at he
  have hY : pmap Y = t := by simp [pmap, Y, t]
  apply U_no_denominator (p := (Y^2)^(i+1)*p-b) hq
  simp only [map_sub, map_mul, map_pow, hY]
  linear_combination he

end

end VisibleParity

namespace VisibleParity

open PowerSeries (C coeff)

noncomputable section

private def atInt (p : S) (d : ℤ) : F := if 0 ≤ d then coeff d.toNat p else 0
private def project (p : B) (d : ℤ) : S := PowerSeries.mk fun i => atInt (coeff i p) ((i : ℤ) + d)

private theorem project_add (p q : B) (d : ℤ) : project (p+q) d = project p d + project q d := by
  apply PowerSeries.ext
  intro i
  simp only [project, PowerSeries.coeff_mk, map_add, atInt]
  split_ifs <;> simp only [map_add, add_zero]

private theorem project_x (p : B) (d : ℤ) : project (x*p) d = t * project p (d+1) := by
  apply PowerSeries.ext
  intro i
  cases i with
  | zero =>
    simp only [project, PowerSeries.coeff_mk, x, t, PowerSeries.coeff_zero_X_mul, atInt, map_zero,
      ite_self]
  | succ i =>
    simp only [project, PowerSeries.coeff_mk, x, t, PowerSeries.coeff_succ_X_mul]
    rw [show ((i+1 : ℕ) : ℤ)+d = (i : ℤ)+(d+1) by omega]

private theorem project_y (p : B) (d : ℤ) : project (y*p) d = project p (d-1) := by
  apply PowerSeries.ext
  intro i
  simp only [project, PowerSeries.coeff_mk, atInt]
  by_cases h : (i : ℤ)+d ≤ 0
  · by_cases he : (i : ℤ)+d = 0
    · rw [he, if_pos (by omega), Int.toNat_zero, coeff_y_zero, if_neg (by omega)]
    · rw [if_neg (by omega), if_neg (by omega)]
  · have hp : ((i : ℤ)+d).toNat = ((i : ℤ)+(d-1)).toNat+1 := by omega
    rw [if_pos (by omega), if_pos (by omega), hp, coeff_y_succ]

private theorem project_C (p : S) (d : ℤ) : project (C p) d = C (atInt p d) := by
  apply PowerSeries.ext
  intro i
  cases i with
  | zero => simp only [project, atInt, PowerSeries.coeff_mk, PowerSeries.coeff_zero_C,
      Nat.cast_zero, zero_add]
  | succ i =>
    rw [PowerSeries.coeff_C_of_ne_zero (by omega)]
    simp only [project, PowerSeries.coeff_mk, atInt, PowerSeries.coeff_C,
      if_neg (by omega : i+1 ≠ 0), map_zero, ite_self]

private theorem project_monomial (p : B) (i j : ℕ) (d : ℤ) :
    project (x^i * y^j * p) d = t^i * project p (d+i-j) := by
  induction i generalizing d with
  | zero =>
    simp only [pow_zero, one_mul, Nat.cast_zero, add_zero]
    induction j generalizing d with
    | zero => simp
    | succ j ih =>
      rw [pow_succ', mul_assoc, project_y, ih]
      congr 1
      omega
  | succ i ih =>
    rw [pow_succ', mul_assoc, mul_assoc, project_x, ← mul_assoc (x^i) (y^j) p,
      ih, pow_succ', mul_assoc]
    rw [show d+1+(i : ℤ)-(j : ℤ) = d+((i+1 : ℕ) : ℤ)-(j : ℤ) by omega]

private def mp (i j : ℕ) (p : B) : B := x^i * y^j * p
private def gd (d : ℤ) : S := project P d

private def rhsCoeff (d : ℤ) : S :=
  (t^2+t^3)*C (atInt 1 d) + (t+t^3)*C (atInt 1 (d-1)) + (t+t^2)*C (atInt 1 (d-2)) +
  (t+t^2)*C (atInt U (d-1)) + (1+t^2)*C (atInt U (d-2)) + (1+t)*C (atInt U (d-3))

private theorem b_two : (2 : B) = 0 := by
  apply grid_ext
  intro i j
  have he : (2 : B) = 1+1 := one_add_one_eq_two.symm
  calc
    _ = coeff j (coeff i ((1 : B)+1)) := congrArg (fun p : B => coeff j (coeff i p)) he
    _ = _ := by simp only [map_add, double_zero, map_zero]

private theorem projected_kernel (d : ℤ) :
    gd (d-4) + (t+t^2)*(gd (d-3)+gd (d-2)+gd (d-1)) + t^3*gd d = rhsCoeff d := by
  have hleft : y^2*(K*P) = mp 3 3 P + mp 2 3 P + mp 2 4 P + mp 2 5 P +
      mp 1 2 P + mp 1 3 P + mp 1 4 P + mp 0 4 P := by
    unfold K mp
    ring
  have hd : D = 1+x+y+x^2*y+x*y^2+x^2*y^2 := by
    unfold D
    linear_combination (x*y) * b_two
  have hright : y^2*(D*(x+C U)) =
      mp 1 2 1 + mp 2 2 1 + mp 1 3 1 + mp 3 3 1 + mp 2 4 1 + mp 3 4 1 +
      mp 0 2 (C U) + mp 1 2 (C U) + mp 0 3 (C U) + mp 2 3 (C U) +
      mp 1 4 (C U) + mp 2 4 (C U) := by
    rw [hd]
    unfold mp
    ring
  have hh := congrArg (fun s => project (y^2*s) d) kernel_equation
  change project (y^2*(K*P)) d = project (y^2*(D*(x+C U))) d at hh
  rw [hleft, hright] at hh
  simp only [mp, project_add, project_monomial] at hh
  simp only [show (1 : B) = C (1 : S) from (map_one C).symm, project_C] at hh
  norm_num only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one] at hh
  simp only [show ∀ q : ℤ, q+3-3=q by omega, show ∀ q : ℤ, q+2-3=q-1 by omega,
    show ∀ q : ℤ, q+2-4=q-2 by omega, show ∀ q : ℤ, q+2-5=q-3 by omega,
    show ∀ q : ℤ, q+1-2=q-1 by omega, show ∀ q : ℤ, q+1-3=q-2 by omega,
    show ∀ q : ℤ, q+1-4=q-3 by omega, show ∀ q : ℤ, q+2-2=q by omega,
    show ∀ q : ℤ, q+3-4=q-1 by omega, add_zero, pow_zero, pow_one, one_mul] at hh
  unfold gd rhsCoeff
  linear_combination hh

private theorem gd_negative_coeff (m i : ℕ) (hm : 1 ≤ m) (hi : i < 2*m-1) :
    coeff i (gd (-(m : ℤ))) = 0 := by
  simp only [gd, project, atInt, PowerSeries.coeff_mk, P, coeff_grid]
  split_ifs with h
  · have hj : i > 2*((i : ℤ)+-(m : ℤ)).toNat+1 := by omega
    exact column_bound _ i hj
  · rfl

end

end VisibleParity

namespace VisibleParity

open PowerSeries (coeff)

noncomputable section

private def contraction (v : S) : S := 1 + t*(v+t^4*v^4+(1+t)*(t^3*v^3+t*v^2))

private theorem contraction_congr (n : ℕ) {a b : S} (h : t^n ∣ a-b) :
    t^(n+1) ∣ contraction a-contraction b := by
  have h₂ := h.trans (sub_dvd_pow_sub_pow a b 2)
  have h₃ := h.trans (sub_dvd_pow_sub_pow a b 3)
  have h₄ := h.trans (sub_dvd_pow_sub_pow a b 4)
  have he : contraction a-contraction b =
      t*((a-b)+t^4*(a^4-b^4)+(1+t)*(t^3*(a^3-b^3)+t*(a^2-b^2))) := by
    unfold contraction
    ring
  rw [he, pow_succ']
  apply mul_dvd_mul_left
  exact dvd_add (dvd_add h (dvd_mul_of_dvd_right h₄ _))
    (dvd_mul_of_dvd_right (dvd_add (dvd_mul_of_dvd_right h₃ _) (dvd_mul_of_dvd_right h₂ _)) _)

private def approx : ℕ → S
  | 0 => 0
  | n+1 => contraction (approx n)

private theorem approx_adjacent (n : ℕ) : t^n ∣ approx (n+1)-approx n := by
  induction n with
  | zero => simp
  | succ n ih => exact contraction_congr n ih

private theorem coeff_approx_adjacent (i n : ℕ) (h : i < n) :
    coeff i (approx (n+1)) = coeff i (approx n) := by
  have hh := (PowerSeries.X_pow_dvd_iff.mp (approx_adjacent n)) i h
  exact sub_eq_zero.mp (by simpa only [map_sub] using hh)

private def V : S := PowerSeries.mk fun i => coeff i (approx (i+1))

private theorem approx_V (n : ℕ) : t^n ∣ V-approx n := by
  apply PowerSeries.X_pow_dvd_iff.mpr
  intro i hi
  simp only [map_sub, V, PowerSeries.coeff_mk, sub_eq_zero]
  induction n, (show i+1 ≤ n by omega) using Nat.le_induction with
  | base => rfl
  | succ n hn ih => rw [coeff_approx_adjacent i n (by omega), ih (by omega)]

private theorem V_fixed : contraction V = V := by
  apply PowerSeries.ext
  intro n
  have h₁ := (PowerSeries.X_pow_dvd_iff.mp (contraction_congr n (approx_V n))) n (Nat.lt_succ_self _)
  have h₂ := (PowerSeries.X_pow_dvd_iff.mp (approx_V (n+1))) n (Nat.lt_succ_self _)
  change coeff n (contraction V-contraction (approx n)) = 0 at h₁
  change coeff n (V-contraction (approx n)) = 0 at h₂
  simp only [map_sub, sub_eq_zero] at h₁ h₂
  exact h₁.trans h₂.symm

private theorem V_constant : V.constantCoeff = 1 := by
  have h := congrArg PowerSeries.constantCoeff V_fixed
  simpa [contraction, t] using h.symm

private def yr : S := t^2 * V
private def quarticEval (v : S) : S := v^4 + (t+t^2)*(v^3+v^2+v) + t^3

private theorem yr_root : quarticEval yr = 0 := by
  have he : quarticEval yr = t^3*(contraction V+V) := by
    unfold quarticEval yr contraction
    ring
  have hV : V+V = 0 := by
    apply PowerSeries.ext
    intro n
    simp only [map_add, double_zero, map_zero]
  rw [he, V_fixed, hV, mul_zero]

private theorem yr_low : t^2 ∣ yr := dvd_mul_right _ _

private theorem yr_ne : yr ≠ 0 := by
  have hV : V ≠ 0 := by intro he; have h := V_constant; simp [he] at h
  exact mul_ne_zero (pow_ne_zero _ PowerSeries.X_ne_zero) hV

private theorem yr_constant : yr.constantCoeff = 0 := by simp [yr, t]

end

end VisibleParity

namespace VisibleParity

open PowerSeries (C coeff)

noncomputable section

private theorem s_double (a : S) : a+a=0 := by
  apply PowerSeries.ext
  intro n
  simp only [map_add, map_zero, double_zero]

private def bcoef : S := t+t^2
private def r2 : S := bcoef+yr
private def r1 : S := bcoef+yr*r2
private def r0 : S := bcoef+yr*r1
private def hh (d : ℤ) : S := gd (d-1)+yr*gd d

private theorem factor_r0 : yr*r0=t^3 := by
  have he : yr*r0+t^3 = quarticEval yr := by
    unfold r0 r1 r2 bcoef quarticEval
    ring
  rw [yr_root] at he
  have hzero := s_double (t^3)
  linear_combination he - hzero

private theorem hh_eq (d : ℤ) :
    hh (d-3)+r2*hh (d-2)+r1*hh (d-1)+r0*hh d = rhsCoeff d := by
  have h2 : r2+yr=bcoef := by rw [r2,add_assoc,s_double,add_zero]
  have h1 : r1+yr*r2=bcoef := by rw [r1,add_assoc,s_double,add_zero]
  have h0 : r0+yr*r1=bcoef := by rw [r0,add_assoc,s_double,add_zero]
  calc
    _ = gd (d-4)+(r2+yr)*gd (d-3)+(r1+yr*r2)*gd (d-2)+(r0+yr*r1)*gd (d-1)+ (yr*r0)*gd d := by
      unfold hh
      simp only [show ∀ k : ℤ, k-3-1=k-4 by omega, show ∀ k : ℤ, k-2-1=k-3 by omega,
        show ∀ k : ℤ, k-1-1=k-2 by omega]
      ring
    _ = _ := by
      rw [h2,h1,h0,factor_r0]
      unfold bcoef
      linear_combination projected_kernel d

private theorem r0_unitpart : ∃ u : S, IsUnit u ∧ r0=t*u := by
  refine ⟨1+t+t*V*r1, ?_, ?_⟩
  · apply PowerSeries.isUnit_iff_constantCoeff.mpr
    simp [t]
  · unfold r0 bcoef yr
    ring

private theorem gd_pow (m : ℕ) (hm : 1 ≤ m) : t^(2*m-1) ∣ gd (-(m : ℤ)) :=
  PowerSeries.X_pow_dvd_iff.mpr fun i hi => gd_negative_coeff m i hm hi

private theorem rhsCoeff_neg (d : ℤ) (hd : d<0) : rhsCoeff d=0 := by
  unfold rhsCoeff atInt
  simp only [if_neg (by omega : ¬ 0 ≤ d), if_neg (by omega : ¬ 0 ≤ d-1),
    if_neg (by omega : ¬ 0 ≤ d-2), if_neg (by omega : ¬ 0 ≤ d-3), map_zero, mul_zero, add_zero]

private theorem hh_pow (k : ℕ) : ∀ m : ℕ, 1 ≤ m → t^(2*m+1+k) ∣ hh (-(m : ℤ)) := by
  induction k with
  | zero =>
    intro m hm
    unfold hh
    rw [show -(m : ℤ)-1 = -((m+1 : ℕ) : ℤ) by omega]
    have hnext := gd_pow (m+1) (by omega)
    have hmultiply := mul_dvd_mul yr_low (gd_pow m hm)
    rw [← pow_add] at hmultiply
    rw [show 2*(m+1)-1 = 2*m+1+0 by omega] at hnext
    rw [show 2+(2*m-1)=2*m+1+0 by omega] at hmultiply
    exact dvd_add hnext hmultiply
  | succ k ih =>
    intro m hm
    have hmore (j : ℕ) (hj : 1 ≤ j) : t^(2*m+1+k+2) ∣ hh (-(m : ℤ)-(j : ℤ)) := by
      rw [show -(m : ℤ)-(j : ℤ) = -((m+j : ℕ) : ℤ) by omega]
      exact (pow_dvd_pow t (show 2*m+1+k+2 ≤ 2*(m+j)+1+k by omega)).trans (ih (m+j) (by omega))
    have he := hh_eq (-(m : ℤ))
    rw [rhsCoeff_neg _ (by omega)] at he
    have hsplit := eq_neg_of_add_eq_zero_right he
    have hdiv : t^(2*m+1+k+2) ∣ r0*hh (-(m : ℤ)) := by
      rw [hsplit, dvd_neg]
      exact dvd_add (dvd_add (hmore 3 (by omega)) (dvd_mul_of_dvd_right (hmore 2 (by omega)) _))
        (dvd_mul_of_dvd_right (hmore 1 (by omega)) _)
    obtain ⟨u, hu, heq⟩ := r0_unitpart
    rw [heq, mul_assoc, show 2*m+1+k+2=2*m+1+(k+1)+1 by omega, pow_succ',
      mul_dvd_mul_iff_left PowerSeries.X_ne_zero, hu.dvd_mul_left] at hdiv
    exact hdiv

private theorem hh_negative (d : ℤ) (hd : d<0) : hh d=0 := by
  let m := (-d).toNat
  have hm : 1 ≤ m := by omega
  have he : d=-(m : ℤ) := by omega
  rw [he]
  apply PowerSeries.ext
  intro i
  exact ((PowerSeries.X_pow_dvd_iff.mp (hh_pow (i+1) m hm)) i (by omega)).trans (map_zero _).symm

end

end VisibleParity

namespace VisibleParity

open PowerSeries (C coeff)
open scoped PowerSeries.WithPiTopology MvPowerSeries.WithPiTopology

noncomputable section

private def embed : S →+* B := PowerSeries.map (PowerSeries.C (R := F))
private def Hser : B := PowerSeries.mk fun n => hh n
private def Gser : B := PowerSeries.mk fun n => gd n
private def Rser : B := x^3 + C r2*x^2 + C r1*x^1 + C r0
private def Nser : B := C (t^2+t^3) + C (t+t^3)*x^1 + C (t+t^2)*x^2 +
  (C (t+t^2)*x^1 + C (1+t^2)*x^2 + C (1+t)*x^3) * embed U

private theorem Hser_formula : Hser = C (gd (-1)) + (x+C yr)*Gser := by
  apply PowerSeries.ext
  intro n
  cases n with
  | zero =>
    simp only [Hser, Gser, hh, PowerSeries.coeff_mk, Nat.cast_zero, zero_sub, map_add,
      add_mul, x, PowerSeries.coeff_zero_X_mul, PowerSeries.coeff_zero_C,
      PowerSeries.coeff_C_mul, zero_add]
  | succ n =>
    simp only [Hser, Gser, hh, PowerSeries.coeff_mk, Nat.cast_succ, map_add, add_mul, x,
      PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C_of_ne_zero (by omega : n+1≠0),
      PowerSeries.coeff_C_mul, zero_add]
    rw [show (n : ℤ)+1-1 = (n : ℤ) by omega]

private theorem coeff_Hshift (n k : ℕ) : coeff n (x^k * Hser) = hh ((n : ℤ)-k) := by
  rw [x, PowerSeries.coeff_X_pow_mul']
  by_cases h : k≤n
  · rw [if_pos h, Hser, PowerSeries.coeff_mk, Nat.cast_sub h]
  · rw [if_neg h, hh_negative _ (by omega)]

private theorem coeff_Nshift (f : S) (n k : ℕ) :
    coeff n (x^k * embed f) = C (atInt f ((n : ℤ)-k)) := by
  rw [x, PowerSeries.coeff_X_pow_mul']
  unfold atInt
  by_cases h : k≤n
  · simp only [if_pos h, if_pos (show 0≤(n : ℤ)-k by omega), embed, PowerSeries.coeff_map,
      show ((n : ℤ)-k).toNat = n-k by omega]
  · simp only [if_neg h, if_neg (show ¬0≤(n : ℤ)-k by omega), map_zero]

private theorem coeff_Nser (n : ℕ) : coeff n Nser = rhsCoeff n := by
  have hn : C (t^2+t^3)+C (t+t^3)*x^1+C (t+t^2)*x^2 =
      (C (t^2+t^3)*x^0 + C (t+t^3)*x^1 + C (t+t^2)*x^2) * embed (1:S) := by
    simp [embed]
  unfold Nser
  rw [hn]
  simp only [add_mul, mul_assoc, map_add, PowerSeries.coeff_C_mul,
    coeff_Nshift, rhsCoeff, Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero, sub_zero]
  ring

private theorem Hser_eq : Rser*Hser=Nser := by
  apply PowerSeries.ext
  intro n
  rw [coeff_Nser]
  unfold Rser
  simp only [add_mul, mul_assoc, map_add, PowerSeries.coeff_C_mul, coeff_Hshift,
    Nat.cast_ofNat, Nat.cast_one]
  rw [show coeff n Hser = hh n from PowerSeries.coeff_mk n _]
  simpa only [mul_comm, mul_left_comm, mul_assoc] using hh_eq n

local instance : UniformSpace F := ⊥
private theorem hasYr : PowerSeries.HasEval yr :=
  (PowerSeries.HasSubst.of_constantCoeff_zero' yr_constant).hasEval

private def ev := PowerSeries.aeval (R := S) hasYr
private theorem ev_x : ev x = yr := by
  change PowerSeries.aeval hasYr PowerSeries.X = yr
  rw [← Polynomial.coe_X, PowerSeries.aeval_coe, Polynomial.aeval_X]

private theorem ev_C (q : S) : ev (C q) = q := by
  change PowerSeries.aeval (R := S) hasYr (C q) = q
  rw [← Polynomial.coe_C, PowerSeries.aeval_coe, Polynomial.aeval_C]
  rfl

private def sy : S →+* S where
  toFun f := ev (embed f)
  map_one' := by simp only [map_one]
  map_mul' a b := by simp only [map_mul]
  map_zero' := by simp only [map_zero]
  map_add' a b := by simp only [map_add]
private theorem sy_t : sy t=yr := by
  change ev (PowerSeries.map (PowerSeries.C (R := F)) PowerSeries.X) = yr
  rw [PowerSeries.map_X, ← x, ev_x]

private theorem sy_formula :
    (yr^3+r2*yr^2+r1*yr+r0)*gd (-1) =
      (t^2+t^3)+(t+t^3)*yr+(t+t^2)*yr^2+
        ((t+t^2)*yr+(1+t^2)*yr^2+(1+t)*yr^3)*sy U := by
  have he := congrArg ev Hser_eq
  rw [map_mul, Hser_formula] at he
  simp only [Rser, Nser, map_add, map_mul, map_pow, ev_x, ev_C, s_double, zero_mul, add_zero,
    pow_one] at he
  exact he

end

end VisibleParity

namespace VisibleParity

open scoped LaurentSeries

noncomputable section

private theorem intoL_ne {f : S} (hf : f ≠ 0) : intoL f ≠ 0 := by
  simpa only [map_zero] using intoL_injective.ne hf

private theorem L_t_order : (intoL t).order = 1 := by
  change (((PowerSeries.X : S) : L)).order = 1
  rw [PowerSeries.coe_X, HahnSeries.order_single one_ne_zero]

private theorem L_unit_order {f : S} (hf : IsUnit f) : (intoL f).order = 0 := by
  have hnc := (PowerSeries.isUnit_iff_constantCoeff.mp hf).ne_zero
  have h0 : (intoL f).coeff 0 ≠ 0 := by
    change ((f : L)).coeff 0 ≠ 0
    simpa [PowerSeries.coeff_coe, PowerSeries.coeff_zero_eq_constantCoeff_apply] using hnc
  have hle := HahnSeries.order_le_of_coeff_ne_zero h0
  apply le_antisymm hle
  by_contra! hlt
  have h := (HahnSeries.coeff_order_eq_zero (x := intoL f)).not.mpr (intoL_ne hf.ne_zero)
  apply h
  change ((f : L)).coeff (intoL f).order = 0
  rw [PowerSeries.coeff_coe, if_pos hlt]

private theorem L_yr_order : (intoL yr).order = 2 := by
  have hV : IsUnit V := PowerSeries.isUnit_iff_constantCoeff.mpr (V_constant.symm ▸ isUnit_one)
  have h1 : (intoL t)^2 ≠ 0 := pow_ne_zero _ (intoL_ne (PowerSeries.X_ne_zero : t ≠ 0))
  have h2 : intoL V ≠ 0 := (hV.map intoL).ne_zero
  rw [yr, map_mul, map_pow, HahnSeries.order_mul h1 h2, HahnSeries.order_pow, L_t_order,
    L_unit_order hV]
  norm_num

private theorem sy_factor {f : S} (hf : f ≠ 0) : ∃ n : ℕ, ∃ u : S, IsUnit u ∧ sy f = yr^n*u := by
  let z := PowerSeries.divXPowOrder f
  have hu : IsUnit z := by
    apply PowerSeries.isUnit_iff_constantCoeff.mpr
    exact isUnit_iff_ne_zero.mpr (PowerSeries.constantCoeff_divXPowOrder_eq_zero_iff.not.mpr hf)
  refine ⟨f.order.toNat, sy z, hu.map sy, ?_⟩
  have he : t^f.order.toNat*z = f := PowerSeries.X_pow_order_mul_divXPowOrder
  conv_lhs => rw [← he]
  rw [map_mul, map_pow, sy_t]

private theorem sy_inj : Function.Injective sy := by
  intro a b hab
  by_contra h
  obtain ⟨n,u,hu,he⟩ := sy_factor (sub_ne_zero.mpr h)
  rw [map_sub, sub_eq_zero.mpr hab] at he
  exact (mul_ne_zero (pow_ne_zero _ yr_ne) hu.ne_zero) he.symm

private theorem sy_order_even (f : S) : Even (intoL (sy f)).order := by
  by_cases hf : f=0
  · simp [hf]
  obtain ⟨n,u,hu,he⟩ := sy_factor hf
  have h1 : (intoL yr)^n ≠ 0 := pow_ne_zero _ (by simpa only [map_zero] using intoL_injective.ne yr_ne)
  have h2 : intoL u ≠ 0 := (hu.map intoL).ne_zero
  rw [he, map_mul, map_pow, HahnSeries.order_mul h1 h2, HahnSeries.order_pow, L_yr_order,
    L_unit_order hu]
  refine ⟨n, ?_⟩
  simp only [nsmul_eq_mul, add_zero]
  ring

private def evalL : L →+* L :=
  IsFractionRing.lift (g := intoL.comp sy) (intoL_injective.comp sy_inj)

private theorem evalL_series (f : S) : evalL (intoL f) = intoL (sy f) := by
  exact IsFractionRing.lift_algebraMap (A := S) (K := L) (g := intoL.comp sy)
    (intoL_injective.comp sy_inj) f

private theorem L_div_order {a b : L} (ha : a ≠ 0) (hb : b ≠ 0) :
    (a/b).order=a.order-b.order := by
  have h := HahnSeries.order_mul (div_ne_zero ha hb) hb
  rw [div_mul_cancel₀ _ hb] at h
  omega

private theorem evalL_even (f : L) : Even (evalL f).order := by
  by_cases hf : f=0
  · simp [hf]
  obtain ⟨p,q,hq,he⟩ := IsFractionRing.div_surjective S f
  change intoL p / intoL q = f at he
  have hp : p ≠ 0 := by intro hz; simp [hz] at he; exact hf he.symm
  have ha : intoL (sy p) ≠ 0 := intoL_ne (by simpa only [map_zero] using sy_inj.ne hp)
  have hq0 : q ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hq
  have hb : intoL (sy q) ≠ 0 := intoL_ne (by simpa only [map_zero] using (sy_inj.ne hq0))
  rw [← he, map_div₀, evalL_series, evalL_series, L_div_order ha hb]
  exact (sy_order_even p).sub (sy_order_even q)

private def Xdiag : L := intoL t / intoL yr
private theorem Xdiag_order : Xdiag.order = -1 := by
  have ht : intoL t ≠ 0 := intoL_ne (PowerSeries.X_ne_zero : t ≠ 0)
  have hy : intoL yr ≠ 0 := intoL_ne yr_ne
  rw [Xdiag, L_div_order ht hy, L_t_order, L_yr_order]
  norm_num

private def cubicQ : Polynomial QF := cubic.map polyQ
private theorem cubicQ_degree : cubicQ.natDegree = 3 := by
  unfold cubicQ polyQ
  rw [Polynomial.natDegree_map_eq_of_injective (IsFractionRing.injective R QF), cubic_degree]

private theorem cubicQ_irred : Irreducible cubicQ := by
  apply Polynomial.irreducible_of_degree_le_three_of_not_isRoot (by simp [cubicQ_degree])
  intro q hq
  apply cubic_no_rat_root q
  simpa [cubicQ, Polynomial.IsRoot, Polynomial.eval_map, Polynomial.aeval_def, polyQ] using hq

end

end VisibleParity

namespace VisibleParity

open scoped LaurentSeries
open IntermediateField

noncomputable section

private def baseEmbedding : QF →+* L := evalL.comp ratL
local instance : Algebra QF L := baseEmbedding.toAlgebra

private theorem base_Y : algebraMap QF L (polyQ Y) = intoL yr := by
  change evalL (ratL (polyQ Y)) = intoL yr
  rw [polyL, evalL_series, show pmap Y=t by simp [pmap,Y,t], sy_t]

private theorem cubic_eval (u : L) : Polynomial.aeval u cubicQ =
    intoL yr*u^3 + (intoL yr+(intoL yr)^2+(intoL yr)^3)*u^2 +
      (1+intoL yr+(intoL yr)^2)*u+(intoL yr)^2 := by
  unfold cubicQ
  rw [Polynomial.aeval_def, Polynomial.eval₂_map]
  unfold cubic
  have hy : algebraMap QF L ((algebraMap R QF) Y) = intoL yr := base_Y
  simp only [Polynomial.eval₂_add, Polynomial.eval₂_monomial, RingHom.comp_apply, map_add,
    map_pow, map_one, pow_one, pow_zero, mul_one, polyQ, hy]
  ring

private theorem u_root : Polynomial.aeval (intoL (sy U)) cubicQ = 0 := by
  rw [cubic_eval]
  have h := congrArg (intoL.comp sy) U_root
  simpa only [RingHom.comp_apply, map_add, map_mul, map_pow, map_one, map_zero, sy_t] using h

private theorem x_root : Polynomial.aeval Xdiag cubicQ = 0 := by
  rw [cubic_eval]
  have hy : intoL yr ≠ 0 := by simpa only [map_zero] using intoL_injective.ne yr_ne
  have ht := congrArg intoL yr_root
  simp only [quarticEval, map_add, map_mul, map_pow, map_zero] at ht
  unfold Xdiag
  field_simp [hy]
  linear_combination ht

private def curve : IntermediateField QF L := IntermediateField.adjoin QF ({Xdiag} : Set L)

private theorem curve_X : Xdiag ∈ curve := by
  exact IntermediateField.subset_adjoin QF _ (Set.mem_singleton _)

private theorem curve_Y : intoL yr ∈ curve := by
  rw [← base_Y]
  exact curve.algebraMap_mem _

private theorem curve_t : intoL t ∈ curve := by
  have hy : intoL yr ≠ 0 := by simpa only [map_zero] using intoL_injective.ne yr_ne
  have h := curve.mul_mem curve_X curve_Y
  change ((intoL t)/(intoL yr)) * (intoL yr) ∈ curve at h
  rwa [div_mul_cancel₀ _ hy] at h

private theorem root_integral {a : L} (h : Polynomial.aeval a cubicQ = 0) : IsIntegral QF a := by
  have hm := minpoly.eq_of_irreducible cubicQ_irred h
  apply minpoly.ne_zero_iff.mp
  rw [← hm]
  exact mul_ne_zero cubicQ_irred.ne_zero (Polynomial.C_ne_zero.mpr
    (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr cubicQ_irred.ne_zero)))

private theorem syU_outside : intoL (sy U) ∉ curve := by
  intro hU
  let Vfield := IntermediateField.adjoin QF ({intoL (sy U)} : Set L)
  have hle : Vfield ≤ curve := IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr hU)
  haveI : FiniteDimensional QF curve := IntermediateField.adjoin.finiteDimensional (root_integral x_root)
  have hm := minpoly.eq_of_irreducible cubicQ_irred u_root
  have hmx := minpoly.eq_of_irreducible cubicQ_irred x_root
  have hdeg : Module.finrank QF Vfield = Module.finrank QF curve := by
    unfold Vfield curve
    rw [IntermediateField.adjoin.finrank (root_integral u_root),
      IntermediateField.adjoin.finrank (root_integral x_root), ← hm, ← hmx]
  have hEq := IntermediateField.eq_of_le_of_finrank_eq hle hdeg
  let image := evalL.fieldRange.toIntermediateField (K := QF) fun r => ⟨ratL r, rfl⟩
  have himage : Vfield ≤ image := IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr
    (show intoL (sy U) ∈ image from ⟨intoL U, evalL_series U⟩))
  have hx : Xdiag ∈ image := himage (hEq.symm ▸ curve_X)
  rcases hx with ⟨f,hf⟩
  have he := evalL_even f
  rw [hf, Xdiag_order] at he
  exact (by decide : ¬ Even (-1 : ℤ)) he

end

end VisibleParity

namespace VisibleParity

open PowerSeries (coeff C)
open OMA.S_oeis_a279212 Finset

noncomputable section

local instance : Algebra QF L := baseEmbedding.toAlgebra
private def curveSeries : Subring S := curve.toSubfield.toSubring.comap intoL
private theorem t_inside : t ∈ curveSeries := curve_t
private theorem y_inside : yr ∈ curveSeries := curve_Y

private theorem const_inside (c : F) : C c ∈ curveSeries := by
  rcases (show ∀ a : F, a=0 ∨ a=1 by decide) c with rfl | rfl
  · rw [map_zero]; exact zero_mem _
  · rw [map_one]; exact one_mem _

private theorem inside_of_mul {a b : S} (ha : a ∈ curveSeries) (hn : a ≠ 0)
    (hab : a*b ∈ curveSeries) : b ∈ curveSeries := by
  change intoL a ∈ curve at ha
  change intoL (a*b) ∈ curve at hab
  change intoL b ∈ curve
  have h := curve.div_mem hab ha
  rw [map_mul, mul_comm, mul_div_cancel_right₀ _ (intoL_ne hn)] at h
  exact h

private theorem r2_inside : r2 ∈ curveSeries :=
  add_mem (add_mem t_inside (pow_mem t_inside _)) y_inside
private theorem r1_inside : r1 ∈ curveSeries :=
  add_mem (add_mem t_inside (pow_mem t_inside _)) (mul_mem y_inside r2_inside)
private theorem r0_inside : r0 ∈ curveSeries :=
  add_mem (add_mem t_inside (pow_mem t_inside _)) (mul_mem y_inside r1_inside)
private theorem r0_ne : r0 ≠ 0 := by
  obtain ⟨u,hu,he⟩ := r0_unitpart
  rw [he]
  exact mul_ne_zero PowerSeries.X_ne_zero hu.ne_zero

private def Avalue : S := (t^2+t^3)+(t+t^3)*yr+(t+t^2)*yr^2
private def Bvalue : S := (t+t^2)*yr+(1+t^2)*yr^2+(1+t)*yr^3
private def Rvalue : S := yr^3+r2*yr^2+r1*yr+r0

private theorem A_inside : Avalue ∈ curveSeries :=
  add_mem (add_mem (add_mem (pow_mem t_inside 2) (pow_mem t_inside 3))
    (mul_mem (add_mem t_inside (pow_mem t_inside 3)) y_inside))
    (mul_mem (add_mem t_inside (pow_mem t_inside 2)) (pow_mem y_inside 2))

private theorem B_inside : Bvalue ∈ curveSeries :=
  add_mem (add_mem (mul_mem (add_mem t_inside (pow_mem t_inside 2)) y_inside)
    (mul_mem (add_mem (one_mem _) (pow_mem t_inside 2)) (pow_mem y_inside 2)))
    (mul_mem (add_mem (one_mem _) t_inside) (pow_mem y_inside 3))

private theorem B_ne : Bvalue ≠ 0 := by
  have h2 : (2 : S) = 0 := one_add_one_eq_two.symm.trans (s_double 1)
  have hb : Bvalue = (1+t)*(1+yr)*(yr+t)*yr := by
    unfold Bvalue
    linear_combination -(t*yr^2)*h2
  have ht : IsUnit (1+t) := by
    apply PowerSeries.isUnit_iff_constantCoeff.mpr
    simp [t]
  have hy : IsUnit (1+yr) := by
    apply PowerSeries.isUnit_iff_constantCoeff.mpr
    simp [yr_constant]
  have hsum : yr+t ≠ 0 := by
    intro hz
    have hc := congrArg (coeff 1) hz
    have hy1 := PowerSeries.X_pow_dvd_iff.mp yr_low 1 (by decide)
    simp only [map_add, hy1, t, PowerSeries.coeff_one_X, zero_add, map_zero] at hc
    exact one_ne_zero hc
  rw [hb]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero ht.ne_zero hy.ne_zero) hsum) yr_ne

private theorem gd_base_out : gd (-1) ∉ curveSeries := by
  intro h
  have hr : Rvalue ∈ curveSeries := add_mem (add_mem (add_mem (pow_mem y_inside 3)
    (mul_mem r2_inside (pow_mem y_inside 2))) (mul_mem r1_inside y_inside)) r0_inside
  have he : Rvalue*gd (-1) = Avalue+Bvalue*sy U := sy_formula
  have hB : Bvalue*sy U ∈ curveSeries := by
    have hh : Rvalue*gd (-1)-Avalue ∈ curveSeries := sub_mem (mul_mem hr h) A_inside
    rw [he, add_sub_cancel_left] at hh
    exact hh
  exact syU_outside (inside_of_mul B_inside B_ne hB)

private theorem rhs_inside (d : ℤ) : rhsCoeff d ∈ curveSeries := by
  have h1 := mul_mem (add_mem (pow_mem t_inside 2) (pow_mem t_inside 3)) (const_inside (atInt 1 d))
  have h2 := mul_mem (add_mem t_inside (pow_mem t_inside 3)) (const_inside (atInt 1 (d-1)))
  have h3 := mul_mem (add_mem t_inside (pow_mem t_inside 2)) (const_inside (atInt 1 (d-2)))
  have h4 := mul_mem (add_mem t_inside (pow_mem t_inside 2)) (const_inside (atInt U (d-1)))
  have h5 := mul_mem (add_mem (one_mem _) (pow_mem t_inside 2)) (const_inside (atInt U (d-2)))
  have h6 := mul_mem (add_mem (one_mem _) t_inside) (const_inside (atInt U (d-3)))
  exact add_mem (add_mem (add_mem (add_mem (add_mem h1 h2) h3) h4) h5) h6

private theorem hh_inside_nat (n : ℕ) : hh (n : ℤ) ∈ curveSeries := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hs (k : ℤ) (hk : k < (n : ℤ)) : hh k ∈ curveSeries := by
      by_cases hneg : k<0
      · rw [hh_negative _ hneg]; exact zero_mem _
      · have he : (k.toNat : ℤ)=k := Int.toNat_of_nonneg (by omega)
        rw [← he]
        exact ih k.toNat (by omega)
    have hsum := add_mem (add_mem (hs ((n : ℤ)-3) (by omega))
      (mul_mem r2_inside (hs ((n : ℤ)-2) (by omega))))
      (mul_mem r1_inside (hs ((n : ℤ)-1) (by omega)))
    have he := hh_eq (n : ℤ)
    have hmain : r0*hh (n : ℤ) = rhsCoeff n-
        (hh ((n : ℤ)-3)+r2*hh ((n : ℤ)-2)+r1*hh ((n : ℤ)-1)) := by linear_combination he
    apply inside_of_mul r0_inside r0_ne
    rw [hmain]
    exact sub_mem (rhs_inside n) hsum

private theorem gd_nonneg_out (n : ℕ) : gd (n : ℤ) ∉ curveSeries := by
  induction n with
  | zero =>
    intro h
    have hh' := sub_mem (hh_inside_nat 0) (mul_mem y_inside h)
    simp only [hh, Nat.cast_zero, zero_sub, add_sub_cancel_right] at hh'
    exact gd_base_out hh'
  | succ n ih =>
    intro h
    have hh' := sub_mem (hh_inside_nat (n+1)) (mul_mem y_inside h)
    simp only [hh, add_sub_cancel_right] at hh'
    exact ih (by simpa only [Nat.cast_succ, add_sub_cancel_right] using hh')

private theorem gd_neg_out (m : ℕ) : gd (-((m+1 : ℕ) : ℤ)) ∉ curveSeries := by
  induction m with
  | zero => exact gd_base_out
  | succ m ih =>
    intro h
    have hh' := hh_negative (-((m+1 : ℕ) : ℤ)) (by omega)
    unfold hh at hh'
    have he : -((m+1 : ℕ) : ℤ)-1 = -((m+1+1 : ℕ) : ℤ) := by omega
    rw [he] at hh'
    apply ih
    apply inside_of_mul y_inside yr_ne
    rw [eq_neg_of_add_eq_zero_right hh']
    exact neg_mem h

private theorem finite_support_inside (s : S) (hf : Set.Finite {n : ℕ | coeff n s ≠ 0}) :
    s ∈ curveSeries := by
  obtain ⟨N,hN⟩ := hf.bddAbove
  let f : R := ∑ n ∈ range (N+1), Polynomial.monomial n (coeff n s)
  have he : s=pmap f := by
    apply PowerSeries.ext
    intro n
    simp only [f,pmap,Polynomial.coeToPowerSeries.ringHom_apply,Polynomial.coeff_coe,
      Polynomial.finsetSum_coeff,Polynomial.coeff_monomial]
    rw [Finset.sum_ite_eq']
    split_ifs with hn
    · rfl
    · by_contra hz
      exact hn (mem_range.mpr (by have hh := hN hz; omega))
  rw [he]
  unfold f
  rw [map_sum]
  apply Subring.sum_mem
  intro n _
  rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow]
  simpa [pmap, t] using (mul_mem (const_inside (coeff n s)) (pow_mem t_inside n))

private theorem odd_of_parity_ne {i j : ℕ} (h : parity i j ≠ 0) : Odd (T i j) := by
  apply Nat.not_even_iff_odd.mp
  intro he
  exact h ((ZMod.natCast_eq_zero_iff (T i j) 2).mpr (even_iff_two_dvd.mp he))

private theorem upper_infinite (d : ℕ) : Set.Infinite {k : ℕ | Odd (T k (k+d))} := by
  intro h
  apply gd_nonneg_out d
  apply finite_support_inside
  apply h.subset
  intro i hi
  change coeff i (gd (d : ℤ)) ≠ 0 at hi
  simp only [gd,project,atInt,PowerSeries.coeff_mk,if_pos (by omega : 0≤(i : ℤ)+d),
    show ((i : ℤ)+d).toNat=i+d by omega,P,coeff_grid] at hi
  exact odd_of_parity_ne hi

private theorem lower_infinite (d : ℕ) (hd : 0<d) : Set.Infinite {k : ℕ | Odd (T (k+d) k)} := by
  intro h
  have he : -((d-1+1 : ℕ) : ℤ) = -(d : ℤ) := by omega
  have hnot := gd_neg_out (d-1)
  rw [he] at hnot
  apply hnot
  apply finite_support_inside
  apply (h.image (fun k => k+d)).subset
  intro i hi
  change coeff i (gd (-(d : ℤ))) ≠ 0 at hi
  simp only [gd,project,atInt,PowerSeries.coeff_mk,P,coeff_grid] at hi
  split_ifs at hi with hk
  · have hdi : d ≤ i := by omega
    refine ⟨i-d, ?_, Nat.sub_add_cancel hdi⟩
    have he : ((i : ℤ)+-(d : ℤ)).toNat=i-d := by omega
    rw [he] at hi
    have hodd := odd_of_parity_ne hi
    change Odd (T (i-d+d) (i-d))
    rwa [Nat.sub_add_cancel hdi]
  · exact (hi rfl).elim

end

end VisibleParity

theorem OMA.solution : type_of% @OMA.S_oeis_a279212.main := by
  refine ⟨VisibleParity.columns_finite, VisibleParity.rows_infinite,
    fun d => ⟨VisibleParity.upper_infinite d, ?_⟩⟩
  cases d with
  | zero => simpa using VisibleParity.upper_infinite 0
  | succ d => exact VisibleParity.lower_infinite (d + 1) (Nat.succ_pos d)
