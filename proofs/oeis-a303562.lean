import OMAStatements.S_oeis_a303562
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Tactic

namespace OMA.P_oeis_a303562

open PowerSeries Finset
open scoped Classical

private lemma coeff_pow_congr {R : Type*} [CommSemiring R] {F G : PowerSeries R} :
    ∀ k m : ℕ, (∀ i ≤ m, coeff i F = coeff i G) → coeff m (F ^ k) = coeff m (G ^ k)
  | 0, _, _ => rfl
  | k + 1, m, h => by
      rw [pow_succ, pow_succ, coeff_mul, coeff_mul]
      refine sum_congr rfl fun x hx => ?_
      have hsum : x.1 + x.2 = m := mem_antidiagonal.mp hx
      rw [coeff_pow_congr k x.1 (fun i hi => h i (by omega)), h x.2 (by omega)]

private noncomputable def tCoeff : ℕ → ℤ
  | 0 => 1
  | n + 1 => coeff n ((PowerSeries.mk fun k => if k ≤ n then tCoeff k else 0) ^ 4)

private noncomputable def T_Z : PowerSeries ℤ := PowerSeries.mk tCoeff

private lemma T_Z_eq : T_Z = 1 + X * T_Z ^ 4 := by
  ext n
  cases n with
  | zero => simp [T_Z, tCoeff]
  | succ n =>
      simp only [T_Z, coeff_mk, map_add, coeff_one, Nat.succ_ne_zero, if_false, zero_add,
        coeff_succ_X_mul, tCoeff]
      exact coeff_pow_congr 4 n fun i hi => by simp [hi]

private lemma T_Z_const : constantCoeff T_Z = 1 := by simp [T_Z, tCoeff]

private noncomputable def B_Z : PowerSeries ℤ := Ring.inverse T_Z

private lemma T_Z_mul_B_Z : T_Z * B_Z = 1 :=
  Ring.mul_inverse_cancel _ (PowerSeries.isUnit_iff_constantCoeff.mpr (by rw [T_Z_const]; exact isUnit_one))

private lemma B_Z_eq : B_Z ^ 3 - B_Z ^ 4 = X := by
  have h := congr_arg (fun F => B_Z ^ 4 * F) T_Z_eq
  have h1 : B_Z ^ 4 * T_Z = B_Z ^ 3 := by
    calc B_Z ^ 4 * T_Z = B_Z ^ 3 * (T_Z * B_Z) := by ring
      _ = B_Z ^ 3 := by rw [T_Z_mul_B_Z, mul_one]
  have h2 : B_Z ^ 4 * (X * T_Z ^ 4) = X := by
    calc B_Z ^ 4 * (X * T_Z ^ 4) = X * (T_Z * B_Z) ^ 4 := by ring
      _ = X := by rw [T_Z_mul_B_Z, one_pow, mul_one]
  rw [mul_add, mul_one, h1, h2] at h
  linear_combination h

private lemma coeff_X_mul_deriv (F : PowerSeries ℚ) (r : ℕ) :
    coeff r (X * derivative ℚ F) = (r : ℚ) * coeff r F := by
  cases r with
  | zero => simp
  | succ r => rw [coeff_succ_X_mul, coeff_derivative]; push_cast; ring

private lemma mul_coeff_pow_mul_X_deriv (F : PowerSeries ℚ) (k r : ℕ) :
    (k : ℚ) * coeff r (F ^ (k - 1) * (X * derivative ℚ F)) = (r : ℚ) * coeff r (F ^ k) := by
  have h1 : (k : PowerSeries ℚ) * (F ^ (k - 1) * (X * derivative ℚ F)) = X * derivative ℚ (F ^ k) := by
    rw [derivative_pow]; ring
  have h2 := congr_arg (coeff r) h1
  rw [show (k : PowerSeries ℚ) = C (k : ℚ) by simp, coeff_C_mul, coeff_X_mul_deriv] at h2
  exact h2

private lemma two_dvd_coeff_B_Z_pow (k : ℕ) (hk : 2 ≤ k) :
    (2 : ℤ) ∣ coeff k (B_Z ^ (k ^ 2 + 3 * k + 1)) := by
  let B : PowerSeries ℚ := B_Z.map (Int.castRingHom ℚ)
  let T : PowerSeries ℚ := T_Z.map (Int.castRingHom ℚ)
  have hTB : T * B = 1 := by
    have h := congr_arg (PowerSeries.map (Int.castRingHom ℚ)) T_Z_mul_B_Z
    simpa [T, B] using h
  have hB0 : coeff 0 B = 1 := by
    have h := congr_arg constantCoeff hTB
    have hT0 : constantCoeff T = 1 := by
      rw [← coeff_zero_eq_constantCoeff, coeff_map, coeff_zero_eq_constantCoeff, T_Z_const, map_one]
    rw [map_mul, map_one, hT0, one_mul] at h
    rw [coeff_zero_eq_constantCoeff, h]
  have hBeq : B ^ 3 - B ^ 4 = X := by
    have h := congr_arg (PowerSeries.map (Int.castRingHom ℚ)) B_Z_eq
    simpa [B, PowerSeries.map_X] using h
  have hderiv : ((3 : PowerSeries ℚ) - 4 * B) * (X * derivative ℚ B) = B - B ^ 2 := by
    have hd := congr_arg (derivative ℚ) hBeq
    simp only [map_sub, derivative_pow, derivative_X,
      show (3 : ℕ) - 1 = 2 by rfl, show (4 : ℕ) - 1 = 3 by rfl, Nat.cast_ofNat] at hd
    have hmul := congr_arg (fun F => X * T ^ 2 * F) hd
    have hX : X * T ^ 2 = B - B ^ 2 := by
      have hTB2 : T ^ 2 * B ^ 2 = 1 := by rw [← mul_pow, hTB, one_pow]
      calc X * T ^ 2 = (B ^ 3 - B ^ 4) * T ^ 2 := by rw [hBeq]
        _ = (B - B ^ 2) * (T ^ 2 * B ^ 2) := by ring
        _ = B - B ^ 2 := by rw [hTB2, mul_one]
    have hTB2 : T ^ 2 * B ^ 2 = 1 := by rw [← mul_pow, hTB, one_pow]
    linear_combination hmul + hX - ((3 - 4 * B) * (X * derivative ℚ B)) * hTB2
  have hrel1 : ∀ m r : ℕ, 1 ≤ m →
      ((m : ℚ) + 1) * ((m : ℚ) - 3 * r) * coeff r (B ^ m) =
        (m : ℚ) * ((m : ℚ) + 1 - 4 * r) * coeff r (B ^ (m + 1)) := by
    intro m r hm
    have hmul := congr_arg (fun F => coeff r (B ^ (m - 1) * F)) hderiv
    have h1 : B ^ (m - 1) * (((3 : PowerSeries ℚ) - 4 * B) * (X * derivative ℚ B)) =
        C (3 : ℚ) * (B ^ (m - 1) * (X * derivative ℚ B)) -
          C (4 : ℚ) * (B ^ m * (X * derivative ℚ B)) := by
      have hpow : B ^ (m - 1) * B = B ^ m := by rw [← pow_succ, Nat.sub_add_cancel hm]
      rw [show (3 : PowerSeries ℚ) = C (3 : ℚ) from (map_ofNat C 3).symm,
        show (4 : PowerSeries ℚ) = C (4 : ℚ) from (map_ofNat C 4).symm]
      linear_combination -C (4 : ℚ) * (X * derivative ℚ B) * hpow
    have h2 : B ^ (m - 1) * (B - B ^ 2) = B ^ m - B ^ (m + 1) := by
      rw [mul_sub, ← pow_succ, ← pow_add, Nat.sub_add_cancel hm, show m - 1 + 2 = m + 1 by omega]
    rw [h1, h2, map_sub, coeff_C_mul, coeff_C_mul, map_sub] at hmul
    have hc1 := mul_coeff_pow_mul_X_deriv B m r
    have hc2 := mul_coeff_pow_mul_X_deriv B (m + 1) r
    rw [Nat.add_sub_cancel] at hc2
    push_cast at hmul hc1 hc2 ⊢
    linear_combination -(m : ℚ) * ((m : ℚ) + 1) * hmul + 3 * ((m : ℚ) + 1) * hc1 - 4 * (m : ℚ) * hc2
  have hrel2 : ∀ m r : ℕ, 3 ≤ m →
      coeff (r + 1) (B ^ m) - coeff (r + 1) (B ^ (m + 1)) = coeff r (B ^ (m - 3)) := by
    intro m r hm
    have h := congr_arg (fun F => coeff (r + 1) (B ^ (m - 3) * F)) hBeq
    have hL : B ^ (m - 3) * (B ^ 3 - B ^ 4) = B ^ m - B ^ (m + 1) := by
      rw [mul_sub, ← pow_add, ← pow_add, Nat.sub_add_cancel hm, show m - 3 + 4 = m + 1 by omega]
    rw [hL, map_sub, mul_comm (B ^ (m - 3)) X, coeff_succ_X_mul] at h
    exact h
  have hrec : ∀ m r : ℕ, 3 ≤ m →
      ((r : ℚ) + 1) * ((m : ℚ) - 3) * coeff (r + 1) (B ^ m) =
        -(m : ℚ) * ((m : ℚ) - 4 * r - 3) * coeff r (B ^ (m - 3)) := by
    intro m r hm
    have h1 := hrel1 m (r + 1) (by omega)
    have h2 := hrel2 m r hm
    push_cast at h1 h2 ⊢
    linear_combination h1 - (m : ℚ) * ((m : ℚ) - 4 * r - 3) * h2
  have hclosed : ∀ r m : ℕ, 4 * r + 1 ≤ m →
      ((m - 3 * r : ℕ) : ℚ) * coeff r (B ^ m) =
        (-1 : ℚ) ^ r * (m : ℚ) * ((m - 3 * r).choose r : ℚ) := by
    intro r
    induction r with
    | zero =>
      intro m _
      have hc0 : coeff 0 (B ^ m) = 1 := by
        rw [coeff_zero_eq_constantCoeff, map_pow, ← coeff_zero_eq_constantCoeff, hB0, one_pow]
      simp [hc0]
    | succ r ih =>
      intro m hm
      have hih := ih (m - 3) (by omega)
      have hstep := hrec m r (by omega)
      set N := m - 3 * (r + 1)
      have hN_eq : m - 3 - 3 * r = N := by omega
      rw [hN_eq] at hih
      have hch : (N.choose (r + 1) : ℚ) * ((r : ℚ) + 1) =
          (N.choose r : ℚ) * ((m : ℚ) - 4 * r - 3) := by
        have h := Nat.choose_succ_right_eq N r
        have hsub : ((N - r : ℕ) : ℚ) = (m : ℚ) - 4 * r - 3 := by
          have : m = (N - r) + 4 * r + 3 := by omega
          zify [this]; ring
        have hq : (N.choose (r + 1) : ℚ) * ((r + 1 : ℕ) : ℚ) =
            (N.choose r : ℚ) * ((N - r : ℕ) : ℚ) := by exact_mod_cast h
        rw [hsub] at hq; push_cast at hq; exact hq
      have hrm : ((r : ℚ) + 1) * ((m : ℚ) - 3) ≠ 0 := by
        have hm4 : (4 : ℚ) ≤ m := by exact_mod_cast (show 4 ≤ m by omega)
        have hr1 : (1 : ℚ) ≤ (r : ℚ) + 1 := by linarith [Nat.cast_nonneg (α := ℚ) r]
        nlinarith
      apply mul_left_cancel₀ hrm
      have hm3 : ((m - 3 : ℕ) : ℚ) = (m : ℚ) - 3 := by
        rw [Nat.cast_sub (by omega : 3 ≤ m)]; norm_num
      rw [hm3] at hih
      rw [pow_succ]
      linear_combination (N : ℚ) * hstep - (m : ℚ) * ((m : ℚ) - 4 * r - 3) * hih
        + (-1 : ℚ) ^ r * (m : ℚ) * ((m : ℚ) - 3) * hch
  have hq := hclosed k (k ^ 2 + 3 * k + 1) (by nlinarith)
  rw [show k ^ 2 + 3 * k + 1 - 3 * k = k ^ 2 + 1 by omega] at hq
  have hch_rel : (k ^ 2 - k + 1) * (k ^ 2 + 1).choose k = (k ^ 2 + 1) * (k ^ 2).choose k := by
    have h1 := Nat.add_one_mul_choose_eq (k ^ 2) (k - 1)
    have h2 := Nat.choose_succ_right_eq (k ^ 2) (k - 1)
    rw [show k - 1 + 1 = k by omega] at h1 h2
    have hsub : k ^ 2 - (k - 1) = k ^ 2 - k + 1 := by
      have : k ≤ k ^ 2 := by nlinarith
      omega
    rw [hsub] at h2
    have h3 : k * ((k ^ 2 - k + 1) * (k ^ 2 + 1).choose k) =
        k * ((k ^ 2 + 1) * (k ^ 2).choose k) := by
      calc k * ((k ^ 2 - k + 1) * (k ^ 2 + 1).choose k)
          = (k ^ 2 - k + 1) * ((k ^ 2 + 1).choose k * k) := by ring
        _ = (k ^ 2 - k + 1) * ((k ^ 2 + 1) * (k ^ 2).choose (k - 1)) := by rw [← h1]
        _ = (k ^ 2 + 1) * ((k ^ 2).choose (k - 1) * (k ^ 2 - k + 1)) := by ring
        _ = (k ^ 2 + 1) * ((k ^ 2).choose k * k) := by rw [← h2]
        _ = k * ((k ^ 2 + 1) * (k ^ 2).choose k) := by ring
    exact mul_left_cancel₀ (by omega : k ≠ 0) h3
  have hq_rel : (((k ^ 2 - k + 1 : ℕ) : ℚ)) * ((k ^ 2 + 1).choose k : ℚ) =
      ((k ^ 2 + 1 : ℕ) : ℚ) * ((k ^ 2).choose k : ℚ) := by exact_mod_cast hch_rel
  have hq2 : ((k ^ 2 - k + 1 : ℕ) : ℚ) * coeff k (B ^ (k ^ 2 + 3 * k + 1)) =
      (-1 : ℚ) ^ k * ((k ^ 2 + 3 * k + 1 : ℕ) : ℚ) * ((k ^ 2).choose k : ℚ) := by
    have hk21 : ((k ^ 2 + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    apply mul_left_cancel₀ hk21
    linear_combination ((k ^ 2 - k + 1 : ℕ) : ℚ) * hq
      + (-1 : ℚ) ^ k * ((k ^ 2 + 3 * k + 1 : ℕ) : ℚ) * hq_rel
  have hmap : coeff k (B ^ (k ^ 2 + 3 * k + 1)) = ((coeff k (B_Z ^ (k ^ 2 + 3 * k + 1)) : ℤ) : ℚ) := by
    rw [show B ^ (k ^ 2 + 3 * k + 1) = (B_Z ^ (k ^ 2 + 3 * k + 1)).map (Int.castRingHom ℚ) by
      rw [map_pow], coeff_map]; rfl
  rw [hmap] at hq2
  have hint : ((k ^ 2 - k + 1 : ℕ) : ℤ) * coeff k (B_Z ^ (k ^ 2 + 3 * k + 1)) =
      (-1 : ℤ) ^ k * ((k ^ 2 + 3 * k + 1 : ℕ) : ℤ) * ((k ^ 2).choose k : ℤ) := by
    exact_mod_cast hq2
  have hch_even : 2 ∣ (k ^ 2).choose k := by
    have h1 := Nat.add_one_mul_choose_eq (k ^ 2 - 1) (k - 1)
    have h2 := Nat.add_one_mul_choose_eq (k ^ 2 - 2) (k - 2)
    have hk2 : 2 ≤ k ^ 2 := by nlinarith
    rw [show k ^ 2 - 1 + 1 = k ^ 2 by omega, show k - 1 + 1 = k by omega] at h1
    rw [show k ^ 2 - 2 + 1 = k ^ 2 - 1 by omega, show k - 2 + 1 = k - 1 by omega] at h2
    have heq1 : (k ^ 2).choose k = k * (k ^ 2 - 1).choose (k - 1) :=
      mul_left_cancel₀ (by omega : k ≠ 0) (by nlinarith)
    have heq2 : (k ^ 2 - 1).choose (k - 1) = (k + 1) * (k ^ 2 - 2).choose (k - 2) := by
      have hfac : k ^ 2 - 1 = (k - 1) * (k + 1) := by zify [show 1 ≤ k by omega, show 1 ≤ k ^ 2 by omega]; ring
      have h2' : ((k - 1) * (k + 1)) * (k ^ 2 - 2).choose (k - 2) =
          (k ^ 2 - 1).choose (k - 1) * (k - 1) := by rw [← hfac]; exact h2
      exact mul_left_cancel₀ (by omega : k - 1 ≠ 0) (by linarith)
    rw [heq1, heq2, ← mul_assoc]
    have h2kk : 2 ∣ k * (k + 1) := by
      rcases Nat.even_or_odd k with ⟨t, rfl⟩ | ⟨t, rfl⟩
      · exact ⟨t * (t + t + 1), by ring⟩
      · exact ⟨(2 * t + 1) * (t + 1), by ring⟩
    exact dvd_mul_of_dvd_left h2kk _
  have hodd : ¬ (2 : ℤ) ∣ ((k ^ 2 - k + 1 : ℕ) : ℤ) := by
    have hle : k ≤ k ^ 2 := by nlinarith
    rcases Nat.even_or_odd k with ⟨t, rfl⟩ | ⟨t, rfl⟩
    · intro ⟨m, hm⟩
      have : (t + t) ^ 2 - (t + t) + 1 = 2 * (2 * t ^ 2 - t) + 1 := by
        zify [hle, show t ≤ 2 * t ^ 2 by nlinarith]; ring
      omega
    · intro ⟨m, hm⟩
      have : (2 * t + 1) ^ 2 - (2 * t + 1) + 1 = 2 * (2 * t ^ 2 + t) + 1 := by
        zify [hle]; ring
      omega
  have h2prod : (2 : ℤ) ∣ ((k ^ 2 - k + 1 : ℕ) : ℤ) * coeff k (B_Z ^ (k ^ 2 + 3 * k + 1)) := by
    rw [hint]; exact dvd_mul_of_dvd_right (Int.ofNat_dvd.mpr hch_even) _
  exact (Int.prime_two.dvd_or_dvd h2prod).resolve_left hodd

private lemma coeff_sq_zmod2 (F : PowerSeries (ZMod 2)) (n : ℕ) :
    coeff n (F ^ 2) = if 2 ∣ n then coeff (n / 2) F else 0 := by
  have hadd2 : ∀ x : ZMod 2, x + x = 0 := by decide
  have hsq2 : ∀ x : ZMod 2, x * x = x := by decide
  rw [sq, coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ (f := fun i j => coeff i F * coeff j F),
    Nat.succ_eq_add_one]
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · rw [if_pos ⟨k, by ring⟩, show (k + k) / 2 = k by omega]
    rw [show k + k + 1 = k + (1 + k) by omega, sum_range_add, sum_range_add, sum_range_one]
    have hsym : ∑ x ∈ range k, coeff (k + (1 + x)) F * coeff (k + k - (k + (1 + x))) F =
        ∑ x ∈ range k, coeff x F * coeff (k + k - x) F := by
      rw [← sum_range_reflect (fun x => coeff x F * coeff (k + k - x) F) k]
      refine sum_congr rfl fun x hx => ?_
      have hxlt : x < k := mem_range.mp hx
      rw [show k + k - (k + (1 + x)) = k - 1 - x by omega,
        show k + (1 + x) = k + k - (k - 1 - x) by omega, mul_comm]
    rw [hsym, show k + k - (k + 0) = k by omega, add_zero, hsq2]
    linear_combination hadd2 (∑ x ∈ range k, coeff x F * coeff (k + k - x) F)
  · rw [if_neg (by omega)]
    rw [show 2 * k + 1 + 1 = (k + 1) + (k + 1) by omega, sum_range_add]
    have hsym : ∑ x ∈ range (k + 1), coeff (k + 1 + x) F * coeff (2 * k + 1 - (k + 1 + x)) F =
        ∑ x ∈ range (k + 1), coeff x F * coeff (2 * k + 1 - x) F := by
      rw [← sum_range_reflect (fun x => coeff x F * coeff (2 * k + 1 - x) F) (k + 1)]
      refine sum_congr rfl fun x hx => ?_
      have hxlt : x < k + 1 := mem_range.mp hx
      rw [show 2 * k + 1 - (k + 1 + x) = k + 1 - 1 - x by omega,
        show k + 1 + x = 2 * k + 1 - (k + 1 - 1 - x) by omega, mul_comm]
    rw [hsym, hadd2]

private lemma coeff_pow4_zmod2 (F : PowerSeries (ZMod 2)) (n : ℕ) :
    coeff n (F ^ 4) = if 4 ∣ n then coeff (n / 4) F else 0 := by
  rw [show F ^ 4 = (F ^ 2) ^ 2 by ring, coeff_sq_zmod2]
  split_ifs with h2 h4 h4
  · rw [coeff_sq_zmod2, if_pos (by obtain ⟨q, rfl⟩ := h4; exact ⟨q, by omega⟩), Nat.div_div_eq_div_mul]
  · rw [coeff_sq_zmod2, if_neg (by intro ⟨q, hq⟩; exact h4 ⟨q, by omega⟩)]
  · exfalso; obtain ⟨q, rfl⟩ := h4; exact h2 ⟨2 * q, by ring⟩
  · rfl

private lemma coeff_pow_sub_of_agree {F G : PowerSeries (ZMod 2)} (k : ℕ)
    (hF0 : constantCoeff F = 1) (hG0 : constantCoeff G = 1)
    (hagree : ∀ i < k, coeff i F = coeff i G) :
    ∀ m : ℕ, coeff k (F ^ m) - coeff k (G ^ m) = (m : ZMod 2) * (coeff k F - coeff k G)
  | 0 => by simp
  | m + 1 => by
      have hpow : ∀ i < k, coeff i (F ^ m) = coeff i (G ^ m) := fun i hi =>
        coeff_pow_congr m i fun j hj => hagree j (by omega)
      have hFm0 : coeff 0 (F ^ m) = 1 := by
        rw [coeff_zero_eq_constantCoeff, map_pow, hF0, one_pow]
      have hGm0 : coeff 0 (G ^ m) = 1 := by
        rw [coeff_zero_eq_constantCoeff, map_pow, hG0, one_pow]
      have hF0' : coeff 0 F = 1 := by rw [coeff_zero_eq_constantCoeff, hF0]
      have hG0' : coeff 0 G = 1 := by rw [coeff_zero_eq_constantCoeff, hG0]
      have hdiff : coeff k (F ^ (m + 1)) - coeff k (G ^ (m + 1)) =
          (coeff k (F ^ m) - coeff k (G ^ m)) + (coeff k F - coeff k G) := by
        rw [pow_succ, pow_succ, coeff_mul, coeff_mul, ← sum_sub_distrib]
        cases k with
        | zero => simp [hFm0, hGm0, hF0', hG0']
        | succ k =>
          rw [Nat.sum_antidiagonal_eq_sum_range_succ (f := fun i j =>
            coeff i (F ^ m) * coeff j F - coeff i (G ^ m) * coeff j G)]
          rw [sum_range_succ, sum_range_succ']
          have hmid : ∑ i ∈ range k, (coeff (i + 1) (F ^ m) * coeff (k + 1 - (i + 1)) F -
              coeff (i + 1) (G ^ m) * coeff (k + 1 - (i + 1)) G) = 0 :=
            sum_eq_zero fun i hi => by
              have hilt : i < k := mem_range.mp hi
              rw [hpow (i + 1) (by omega), hagree (k + 1 - (i + 1)) (by omega), sub_self]
          rw [hmid, zero_add, Nat.sub_zero, Nat.sub_self, hFm0, hGm0, hF0', hG0']
          ring
      rw [hdiff, coeff_pow_sub_of_agree k hF0 hG0 hagree m, Nat.cast_succ]
      ring

private theorem solution : type_of% @OMA.S_oeis_a303562.main := by
  intro A hA0 hA1 hvan
  let φ : ℤ →+* ZMod 2 := Int.castRingHom (ZMod 2)
  let B : PowerSeries ℤ := Ring.inverse A
  have hAB : A * B = 1 :=
    Ring.mul_inverse_cancel _ (PowerSeries.isUnit_iff_constantCoeff.mpr (by rw [hA0]; exact isUnit_one))
  let Abar : PowerSeries (ZMod 2) := A.map φ
  let Bbar : PowerSeries (ZMod 2) := B.map φ
  let Tbar : PowerSeries (ZMod 2) := T_Z.map φ
  let B0 : PowerSeries (ZMod 2) := B_Z.map φ
  have hABbar : Abar * Bbar = 1 := by
    simpa [Abar, Bbar] using congr_arg (PowerSeries.map φ) hAB
  have hTB0 : Tbar * B0 = 1 := by
    simpa [Tbar, B0] using congr_arg (PowerSeries.map φ) T_Z_mul_B_Z
  have hTbar_eq : Tbar = 1 + X * Tbar ^ 4 := by
    simpa [Tbar, PowerSeries.map_X] using congr_arg (PowerSeries.map φ) T_Z_eq
  let C0 : PowerSeries (ZMod 2) :=
    PowerSeries.mk fun n => if ∃ k : ℕ, n = (4 ^ k - 1) / 3 then 1 else 0
  have h3div : ∀ k : ℕ, 3 ∣ 4 ^ k - 1 := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      obtain ⟨q, hq⟩ := ih
      have h1 : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by omega)
      exact ⟨4 * q + 1, by rw [pow_succ]; omega⟩
  have hC0_eq : C0 = 1 + X * C0 ^ 4 := by
    ext n
    cases n with
    | zero => simp [C0]; exact ⟨0, by norm_num⟩
    | succ n =>
      simp only [C0, coeff_mk, map_add, coeff_one, Nat.succ_ne_zero, if_false, zero_add,
        coeff_succ_X_mul, coeff_pow4_zmod2]
      have hiff : (∃ k, n + 1 = (4 ^ k - 1) / 3) ↔ (4 ∣ n ∧ ∃ j, n / 4 = (4 ^ j - 1) / 3) := by
        constructor
        · rintro ⟨k, hk⟩
          rcases k with _ | j
          · simp at hk
          · obtain ⟨q, hq⟩ := h3div j
            have h1 : 1 ≤ 4 ^ j := Nat.one_le_pow j 4 (by omega)
            have h4j : (4 ^ (j + 1) - 1) / 3 = 4 * ((4 ^ j - 1) / 3) + 1 := by
              rw [pow_succ]; omega
            rw [h4j] at hk
            exact ⟨⟨(4 ^ j - 1) / 3, by omega⟩, ⟨j, by omega⟩⟩
        · rintro ⟨⟨q, rfl⟩, ⟨j, hj⟩⟩
          obtain ⟨r, hr⟩ := h3div j
          have h1 : 1 ≤ 4 ^ j := Nat.one_le_pow j 4 (by omega)
          have hq : q = (4 ^ j - 1) / 3 := by omega
          exact ⟨j + 1, by rw [pow_succ]; omega⟩
      by_cases h : ∃ k, n + 1 = (4 ^ k - 1) / 3
      · obtain ⟨h4, hj⟩ := hiff.mp h
        simp [h, h4, hj]
      · simp only [if_neg h]
        split_ifs with h4 hj
        · exact absurd (hiff.mpr ⟨h4, hj⟩) h
        · rfl
        · rfl
  have hTbar_C0 : Tbar = C0 := by
    ext n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      cases n with
      | zero =>
        have h1 := congr_arg constantCoeff hTbar_eq
        have h2 := congr_arg constantCoeff hC0_eq
        simp at h1 h2; rw [coeff_zero_eq_constantCoeff, h1, h2]
      | succ n =>
        have h1 := congr_arg (coeff (n + 1)) hTbar_eq
        have h2 := congr_arg (coeff (n + 1)) hC0_eq
        simp only [map_add, coeff_one, Nat.succ_ne_zero, if_false, zero_add,
          coeff_succ_X_mul] at h1 h2
        rw [h1, h2]
        exact coeff_pow_congr 4 n fun i hi => ih i (by omega)
  have hAbar0 : constantCoeff Abar = 1 := by
    rw [← coeff_zero_eq_constantCoeff, coeff_map, coeff_zero_eq_constantCoeff, hA0, map_one]
  have hTbar0 : constantCoeff Tbar = 1 := by
    rw [← coeff_zero_eq_constantCoeff, coeff_map, coeff_zero_eq_constantCoeff, T_Z_const, map_one]
  have hBbar0 : constantCoeff Bbar = 1 := by
    have h := congr_arg constantCoeff hABbar
    rw [map_mul, map_one, hAbar0, one_mul] at h; exact h
  have hB00 : constantCoeff B0 = 1 := by
    have h := congr_arg constantCoeff hTB0
    rw [map_mul, map_one, hTbar0, one_mul] at h; exact h
  have hBbar_eq : Bbar = B0 := by
    ext k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      rcases k with _ | _ | k'
      · rw [coeff_zero_eq_constantCoeff, hBbar0, hB00]
      · have h1 := congr_arg (coeff 1) hABbar
        have h2 := congr_arg (coeff 1) hTB0
        rw [coeff_mul, coeff_one, Nat.sum_antidiagonal_eq_sum_range_succ (f := fun i j => coeff i _ * coeff j _),
          sum_range_succ, sum_range_one] at h1 h2
        simp only [Nat.sub_zero, Nat.sub_self, coeff_zero_eq_constantCoeff, hAbar0, hTbar0,
          hBbar0, hB00, one_mul, mul_one, show (1 : ℕ) ≠ 0 by omega, if_false] at h1 h2
        have hA1' : coeff 1 Abar = 1 := by simp [Abar, φ, hA1]
        have hT1' : coeff 1 Tbar = 1 := by
          rw [hTbar_C0]; simp [C0]; exact ⟨1, by norm_num⟩
        rw [hA1'] at h1; rw [hT1'] at h2
        linear_combination h1 - h2
      · set k := k' + 2
        set m := k ^ 2 + 3 * k + 1
        have hm_eq : (k + 1) ^ 2 + (k + 1) - 1 = m := by
          have : (k + 1) ^ 2 = k ^ 2 + 2 * k + 1 := by ring
          omega
        have hvan1 : coeff k (Bbar ^ m) = 0 := by
          have hv := hvan (k + 1) (by omega)
          rw [Nat.add_sub_cancel, hm_eq] at hv
          rw [show Bbar ^ m = (B ^ m).map φ by rw [map_pow], coeff_map, hv, map_zero]
        have hvan2 : coeff k (B0 ^ m) = 0 := by
          rw [show B0 ^ m = (B_Z ^ m).map φ by rw [map_pow], coeff_map]
          exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr (by exact_mod_cast two_dvd_coeff_B_Z_pow k (by omega))
        have hdiff := coeff_pow_sub_of_agree k hBbar0 hB00 ih m
        have hm_odd : (m : ZMod 2) = 1 := by
          have hev : 2 ∣ k ^ 2 + 3 * k := by
            rcases Nat.even_or_odd k with ⟨t, ht⟩ | ⟨t, ht⟩
            · exact ⟨2 * t ^ 2 + 3 * t, by rw [ht]; ring⟩
            · exact ⟨2 * t ^ 2 + 5 * t + 2, by rw [ht]; ring⟩
          obtain ⟨q, hq⟩ := hev
          rw [show m = 2 * q + 1 by omega, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one,
            show (2 : ZMod 2) = 0 by decide, zero_mul, zero_add]
        rw [hvan1, hvan2, sub_self, hm_odd, one_mul] at hdiff
        exact sub_eq_zero.mp hdiff.symm
  have hAbar_C0 : Abar = C0 := by
    rw [← hTbar_C0]
    calc Abar = Abar * (B0 * Tbar) := by rw [mul_comm B0, hTB0, mul_one]
      _ = (Abar * Bbar) * Tbar := by rw [hBbar_eq]; ring
      _ = Tbar := by rw [hABbar, one_mul]
  intro n
  have hodd : Odd (coeff n A) ↔ coeff n Abar = 1 := by
    have hcast : coeff n Abar = ((coeff n A : ℤ) : ZMod 2) := by simp [Abar, φ]
    rw [hcast]
    constructor
    · rintro ⟨t, ht⟩
      rw [ht, Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_one,
        show (2 : ZMod 2) = 0 by decide, zero_mul, zero_add]
    · intro h
      have hd : (2 : ℤ) ∣ coeff n A - 1 := by
        have h0 : ((coeff n A - 1 : ℤ) : ZMod 2) = 0 := by rw [Int.cast_sub, Int.cast_one, h, sub_self]
        exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp h0
      obtain ⟨t, ht⟩ := hd
      exact ⟨t, by omega⟩
  rw [hodd, hAbar_C0]
  simp only [C0, coeff_mk]
  split_ifs with h
  · simp [h]
  · simp [h]

end OMA.P_oeis_a303562

theorem OMA.solution : type_of% @OMA.S_oeis_a303562.main :=
  OMA.P_oeis_a303562.solution
