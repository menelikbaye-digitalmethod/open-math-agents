import OMAStatements.S_oeis_a397592
import Mathlib

/-!
# OEIS A397592: for n > 3, a(n) is odd iff n = 2^k - 1 or 2^k + 1 with k > 1

Credit: @Squee451. The proof was found with Claude (claude-fable-5-2) and Codex; the Lean text was
written by Codex.

Outline. (1) Multiplying by n^(n-1), the property for n = m+1 reads [x^m] A^n/(1 - n x) = (2n)^m; the unknown
a_m enters as n*a_m, and a cyclic-rotation count shows n divides the rest, so the coefficients
exist, are unique and are integers. (2) Reduce modulo 2: B = E(x^2) + x O(x^2). A triangularity
remark: for V with constant term 1, the values [z^r] C V^r (r >= 0) determine C. (3) For odd m, the
equation times m/n, modulo 2, gives [x^(m-1)] (B' + B) B^m = 0; taking even parts with z = x^2 and
using B(x)^2 = B(x^2), this is [z^r] C B^r = 0 with C = E^2 + E O + z O^2, hence C = 0. (4) For even
m = 2r the equation gives [z^r] D B^r = 0 for r >= 1 with D = (E + zO)/(1 + z), D(0) = 1; the unique
such series is J = 1 - z B'/B, so D = J. (5) From C = 0, B = E O and B' = O^2, so J = (E + zO)/E and
E = 1 + z; T = O/E satisfies T = 1 + z T^2, so T = sum_j z^(2^j - 1) and B = (1 + z^2) sum_j z^(2^j
- 1). (6) The exponents 2^j - 1 and 2^j + 1 collide only at 3, where they cancel; this is the
claimed parity pattern.
-/

open OMA.S_oeis_a397592

namespace OMA.A397592Proof

open PowerSeries
open scoped Classical

instance series_char_two : CharP (PowerSeries (ZMod 2)) 2 := by
  apply CharTwo.of_one_ne_zero_of_two_eq_zero one_ne_zero
  rw [← (one_add_one_eq_two : (1 : PowerSeries (ZMod 2)) + 1 = 2)]
  ext n
  simp only [map_add, map_zero]
  exact CharTwo.add_self_eq_zero _

@[simp] lemma cast_apply {R : Type*} [Ring R] (z : ℤ) : Int.castRingHom R z = (z : R) := rfl

abbrev Defines (A : PowerSeries ℚ) : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    ∑ k ∈ Finset.range n, coeff k ((rescale (1 / (n : ℚ)) A) ^ n) = 2 ^ (n - 1)

lemma constant_one (A : PowerSeries ℚ) (h : Defines A) : constantCoeff A = 1 := by
  simpa using h 1 (by omega)

lemma cleared (A : PowerSeries ℚ) (h : Defines A) (m : ℕ) :
    ∑ k ∈ Finset.range (m + 1), coeff k (A ^ (m + 1)) * (m + 1 : ℚ) ^ (m - k) =
      (2 * (m + 1 : ℚ)) ^ m := by
  have hn : (m + 1 : ℚ) ≠ 0 := by positivity
  have hh := congrArg (fun q : ℚ => q * (m + 1 : ℚ) ^ m) (h (m + 1) (by omega))
  simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, ← map_pow,
    coeff_rescale, Finset.sum_mul] at hh
  rw [mul_pow]
  refine (Finset.sum_congr rfl fun k hk => ?_).trans hh
  have hk' : k ≤ m := by simpa using Finset.mem_range.mp hk
  have hp : (m + 1 : ℚ) ^ m = (m + 1 : ℚ) ^ k * (m + 1 : ℚ) ^ (m - k) := by
    rw [← pow_add, Nat.add_sub_of_le hk']
  rw [hp]
  have hi : (1 / (m + 1 : ℚ)) ^ k * (m + 1 : ℚ) ^ k = 1 := by
    rw [← mul_pow, one_div, inv_mul_cancel₀ hn, one_pow]
  linear_combination -(coeff k (A ^ (m + 1)) * (m + 1 : ℚ) ^ (m - k)) * hi

lemma coeff_pow_congr {R : Type*} [CommSemiring R] {f g : PowerSeries R} {m : ℕ}
    (h : ∀ i ≤ m, coeff i f = coeff i g) (n : ℕ) : coeff m (f ^ n) = coeff m (g ^ n) := by
  have he : trunc (m+1) f = trunc (m+1) g := by
    ext i
    simp only [coeff_trunc]
    split_ifs with hi
    · exact h i (by omega)
    · rfl
  have hp := congrArg (fun p : Polynomial R => trunc (m+1) ((p : PowerSeries R)^n)) he
  simp only [trunc_trunc_pow] at hp
  simpa [coeff_trunc] using congrArg (fun p : Polynomial R => p.coeff m) hp

lemma coeff_mul_leading {R : Type*} [Semiring R] (f g : PowerSeries R) (m : ℕ)
    (h : ∀ i < m, coeff i f = 0) : coeff m (f * g) = coeff m f * constantCoeff g := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ]
  simp only [Nat.sub_self, coeff_zero_eq_constantCoeff]
  rw [Finset.sum_eq_zero fun i hi => by rw [h i (Finset.mem_range.mp hi), zero_mul], zero_add]

lemma triangular {R : Type*} [Semiring R] (C V : PowerSeries R)
    (hV : constantCoeff V = 1) (h : ∀ r, coeff r (C * V ^ r) = 0) : C = 0 := by
  ext r
  simp only [map_zero]
  induction r using Nat.strong_induction_on with
  | h r ih =>
    have hh := h r
    rw [coeff_mul_leading C (V ^ r) r ih, map_pow, hV, one_pow, mul_one] at hh
    exact hh

lemma coeff_pow_difference {R : Type*} [CommRing R] {f g : PowerSeries R} {m : ℕ}
    (h : ∀ i < m, coeff i f = coeff i g)
    (hf : constantCoeff f = 1) (hg : constantCoeff g = 1) (n : ℕ) :
    coeff m (f ^ n) - coeff m (g ^ n) = n * (coeff m f - coeff m g) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have he : f ^ (n + 1) - g ^ (n + 1) =
        (f ^ n - g ^ n) * f + (f - g) * g ^ n := by ring
    have hp : ∀ i < m, coeff i (f ^ n - g ^ n) = 0 := by
      intro i hi
      simp only [map_sub, sub_eq_zero]
      exact coeff_pow_congr (fun j hj => h j (hj.trans_lt hi)) n
    have hd : ∀ i < m, coeff i (f - g) = 0 := by
      intro i hi
      simp [h i hi]
    rw [← map_sub, he, map_add, coeff_mul_leading _ _ _ hp,
      coeff_mul_leading _ _ _ hd]
    simp only [map_sub, map_pow, hf, hg, one_pow, mul_one, ih, Nat.cast_add, Nat.cast_one]
    ring

lemma derivative_coeff_pow {R : Type*} [CommSemiring R] (f : PowerSeries R) (m n : ℕ) :
    coeff (m + 1) (f ^ n) * (m + 1 : R) =
      (n : R) * coeff m (f ^ (n - 1) * derivative R f) := by
  rw [← coeff_derivative, derivative_pow]
  rw [show (n : PowerSeries R) = C (n : R) by simp, mul_assoc, coeff_C_mul]

lemma next_divides (H : PowerSeries ℤ) (m : ℕ) (hm : 0 < m) :
    (m + 1 : ℤ) ∣ coeff m (H ^ (m + 1)) := by
  have hcast : ((m - 1 : ℕ) : ℤ) + 1 = (m : ℤ) := by omega
  have hh : coeff m (H ^ (m + 1)) * (m : ℤ) =
      (m + 1 : ℤ) * coeff (m - 1) (H ^ m * derivative ℤ H) := by
    simpa [Nat.sub_add_cancel hm, hcast] using derivative_coeff_pow H (m - 1) (m + 1)
  refine ⟨coeff m (H ^ (m + 1)) - coeff (m - 1) (H ^ m * derivative ℤ H), ?_⟩
  nlinarith [hh]

lemma sum_divides (H : PowerSeries ℤ) (m : ℕ) (hm : 0 < m) :
    (m + 1 : ℤ) ∣
      ∑ k ∈ Finset.range (m + 1), coeff k (H ^ (m + 1)) * (m + 1 : ℤ) ^ (m - k) := by
  apply Finset.dvd_sum
  intro k hk
  by_cases hkm : k = m
  · subst k
    simpa using next_divides H m hm
  · have hp : 0 < m - k := by have := Finset.mem_range.mp hk; omega
    exact dvd_mul_of_dvd_right (dvd_pow_self _ (Nat.ne_of_gt hp)) _

lemma integral (A : PowerSeries ℚ) (hA : Defines A) (m : ℕ) :
    ∃ z : ℤ, coeff m A = (z : ℚ) := by
  classical
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases hm : m = 0
    · subst m
      exact ⟨1, by simpa using constant_one A hA⟩
    have hmpos : 0 < m := Nat.pos_of_ne_zero hm
    let b : ℕ → ℤ := fun i => if hi : i < m then (ih i hi).choose else 0
    let H : PowerSeries ℤ := PowerSeries.mk b
    let G : PowerSeries ℚ := PowerSeries.map (Int.castRingHom ℚ) H
    have hlow : ∀ i < m, coeff i A = coeff i G := by
      intro i hi
      simpa [G, H, b, hi] using (ih i hi).choose_spec
    have hGm : coeff m G = 0 := by simp [G, H, b]
    have hGc : constantCoeff G = 1 := by
      rw [← coeff_zero_eq_constantCoeff, ← hlow 0 hmpos]
      simpa using constant_one A hA
    have hp := coeff_pow_difference hlow (constant_one A hA) hGc (m + 1)
    rw [hGm, sub_zero] at hp
    let S : ℤ := ∑ k ∈ Finset.range (m + 1),
      coeff k (H ^ (m + 1)) * (m + 1 : ℤ) ^ (m - k)
    have hS : (S : ℚ) = ∑ k ∈ Finset.range (m + 1),
        coeff k (G ^ (m + 1)) * (m + 1 : ℚ) ^ (m - k) := by
      simp [S, G, ← map_pow, coeff_map]
    have hs : ∑ k ∈ Finset.range (m + 1),
        coeff k (A ^ (m + 1)) * (m + 1 : ℚ) ^ (m - k) =
        (m + 1 : ℚ) * coeff m A + S := by
      rw [hS, Finset.sum_range_succ, Finset.sum_range_succ]
      simp only [Nat.sub_self, pow_zero, mul_one]
      push_cast at hp
      rw [add_left_comm, ← sub_eq_iff_eq_add.mp hp]
      congr 1
      exact Finset.sum_congr rfl fun k hk => by
        rw [coeff_pow_congr (fun i hi => hlow i (hi.trans_lt (Finset.mem_range.mp hk)))]
    have hdS : (m + 1 : ℤ) ∣ S := sum_divides H m hmpos
    have hdR : (m + 1 : ℤ) ∣ (2 * (m + 1 : ℤ)) ^ m :=
      dvd_pow (dvd_mul_left _ _) (Nat.ne_of_gt hmpos)
    obtain ⟨z, hz⟩ := dvd_sub hdR hdS
    refine ⟨z, ?_⟩
    have hzq : (2 * (m + 1 : ℚ)) ^ m - (S : ℚ) = (m + 1 : ℚ) * z := by
      exact_mod_cast hz
    have hc := cleared A hA m
    rw [hs] at hc
    exact mul_left_cancel₀ (by positivity : (m + 1 : ℚ) ≠ 0) (by linarith)

lemma integer_series (A : PowerSeries ℚ) (hA : Defines A) :
    ∃ H : PowerSeries ℤ, PowerSeries.map (Int.castRingHom ℚ) H = A := by
  classical
  let H := PowerSeries.mk (fun m => (integral A hA m).choose)
  refine ⟨H, ?_⟩
  ext m
  simpa [H] using (integral A hA m).choose_spec.symm

lemma integer_cleared (H : PowerSeries ℤ)
    (h : Defines (PowerSeries.map (Int.castRingHom ℚ) H)) (m : ℕ) :
    ∑ k ∈ Finset.range (m + 1), coeff k (H ^ (m + 1)) * (m + 1 : ℤ) ^ (m - k) =
      (2 * (m + 1 : ℤ)) ^ m := by
  have hh := cleared _ h m
  simp only [← map_pow, coeff_map, cast_apply] at hh
  exact_mod_cast hh

lemma coeff_X_succ {R : Type*} [Semiring R] (f : PowerSeries R) (n : ℕ) :
    coeff (n + 1) (X * f) = coeff n f := by
  simpa only [pow_one] using coeff_X_pow_mul f 1 n

lemma square_expand (f : PowerSeries (ZMod 2)) : f ^ 2 = expand 2 (by decide) f := by
  have hh := MvPowerSeries.map_frobenius_expand (R := ZMod 2) 2 (by decide) (f := f)
  have hf : frobenius (ZMod 2) 2 = RingHom.id _ := by
    ext x
    exact ZMod.pow_card x
  rw [hf, MvPowerSeries.map_id] at hh
  exact hh.symm

lemma square_even (f : PowerSeries (ZMod 2)) (r : ℕ) :
    coeff (2 * r) (f ^ 2) = coeff r f := by
  rw [square_expand, coeff_expand_mul]

lemma square_odd (f : PowerSeries (ZMod 2)) (r : ℕ) :
    coeff (2 * r + 1) (f ^ 2) = 0 := by
  rw [square_expand, coeff_expand_of_not_dvd]
  omega

lemma even_X_square (f : PowerSeries (ZMod 2)) (r : ℕ) :
    coeff (2 * r) (X * f ^ 2) = 0 := by
  cases r with
  | zero => simp
  | succ r =>
    rw [show 2 * (r + 1) = (2 * r + 1) + 1 by omega, coeff_X_succ, square_odd]

lemma split_even (E O W : PowerSeries (ZMod 2)) (r : ℕ) :
    coeff (2 * r) ((E ^ 2 + X * O ^ 2) * W ^ 2) = coeff r (E * W) := by
  rw [add_mul, mul_assoc, ← mul_pow, ← mul_pow, map_add, square_even, even_X_square, add_zero]

lemma split_odd (E O W : PowerSeries (ZMod 2)) (r : ℕ) :
    coeff (2 * r + 1) ((E ^ 2 + X * O ^ 2) * W ^ 2) = coeff r (O * W) := by
  rw [add_mul, mul_assoc, ← mul_pow, ← mul_pow, map_add, square_odd, coeff_X_succ,
    square_even, zero_add]

lemma splitting (B : PowerSeries (ZMod 2)) :
    ∃ E O : PowerSeries (ZMod 2),
      B = E ^ 2 + X * O ^ 2 ∧ derivative (ZMod 2) B = O ^ 2 ∧
      constantCoeff E = constantCoeff B := by
  let E : PowerSeries (ZMod 2) := PowerSeries.mk (fun n => coeff (2 * n) B)
  let O : PowerSeries (ZMod 2) := PowerSeries.mk (fun n => coeff (2 * n + 1) B)
  refine ⟨E, O, ?_, ?_, ?_⟩
  · ext n
    rcases Nat.mod_two_eq_zero_or_one n with hn | hn
    · have he : n = 2 * (n / 2) := by omega
      rw [he, map_add, square_even, even_X_square, add_zero]
      simp [E]
    · have he : n = 2 * (n / 2) + 1 := by omega
      rw [he, map_add, square_odd, coeff_X_succ, square_even, zero_add]
      simp [O]
  · ext n
    rcases Nat.mod_two_eq_zero_or_one n with hn | hn
    · have he : n = 2 * (n / 2) := by omega
      rw [he, coeff_derivative, square_even]
      simp [O, CharTwo.two_eq_zero]
    · have he : n = 2 * (n / 2) + 1 := by omega
      rw [he, coeff_derivative, square_odd]
      simp [CharTwo.two_eq_zero, CharTwo.add_self_eq_zero]
  · simp [E, ← coeff_zero_eq_constantCoeff]

lemma integer_divided (H : PowerSeries ℤ)
    (h : Defines (PowerSeries.map (Int.castRingHom ℚ) H)) (m : ℕ) (hm : 0 < m) :
    coeff (m - 1) (H ^ m * derivative ℤ H) +
      (m : ℤ) * ∑ k ∈ Finset.range m,
        coeff k (H ^ (m + 1)) * (m + 1 : ℤ) ^ (m - 1 - k) =
      (m : ℤ) * 2 ^ m * (m + 1 : ℤ) ^ (m - 1) := by
  have hc := integer_cleared H h m
  rw [Finset.sum_range_succ] at hc
  simp only [Nat.sub_self, pow_zero, mul_one] at hc
  have hs : ∑ k ∈ Finset.range m, coeff k (H ^ (m + 1)) * (m + 1 : ℤ) ^ (m - k) =
      (m + 1 : ℤ) * ∑ k ∈ Finset.range m,
        coeff k (H ^ (m + 1)) * (m + 1 : ℤ) ^ (m - 1 - k) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    have hk' : m - k = (m - 1 - k) + 1 := by have := Finset.mem_range.mp hk; omega
    rw [hk', pow_succ]
    ring
  rw [hs] at hc
  have hcast : ((m - 1 : ℕ) : ℤ) + 1 = (m : ℤ) := by omega
  have hd : coeff m (H ^ (m + 1)) * (m : ℤ) =
      (m + 1 : ℤ) * coeff (m - 1) (H ^ m * derivative ℤ H) := by
    simpa [Nat.sub_add_cancel hm, hcast] using derivative_coeff_pow H (m - 1) (m + 1)
  have hp : (m + 1 : ℤ) ^ m = (m + 1 : ℤ) * (m + 1 : ℤ) ^ (m - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel hm]
  apply mul_left_cancel₀ (show (m + 1 : ℤ) ≠ 0 by omega)
  rw [mul_pow, hp] at hc
  linear_combination (m : ℤ) * hc - hd

lemma derivative_map {R S : Type*} [CommSemiring R] [CommSemiring S]
    (f : R →+* S) (H : PowerSeries R) :
    derivative S (PowerSeries.map f H) = PowerSeries.map f (derivative R H) := by
  ext n
  simp [coeff_derivative]

lemma sum_zero_pow {R : Type*} [Semiring R] (f : ℕ → R) (m : ℕ) :
    ∑ k ∈ Finset.range (m + 1), f k * (0 : R) ^ (m - k) = f m := by
  rw [Finset.sum_eq_single m]
  · simp
  · intro k hk hkm
    have hp : m - k ≠ 0 := by have := Finset.mem_range.mp hk; omega
    simp [hp]
  · simp

lemma odd_equations (H : PowerSeries ℤ)
    (h : Defines (PowerSeries.map (Int.castRingHom ℚ) H))
    (B : PowerSeries (ZMod 2)) (hB : B = PowerSeries.map (Int.castRingHom (ZMod 2)) H)
    (r : ℕ) : coeff (2 * r) ((derivative (ZMod 2) B + B) * B ^ (2 * r + 1)) = 0 := by
  have hh := integer_divided H h (2 * r + 1) (by omega)
  have hc := congrArg (fun z : ℤ => (z : ZMod 2)) hh
  push_cast at hc
  have hc' : ((coeff (2 * r) (H ^ (2 * r + 1) * derivative ℤ H) : ℤ) : ZMod 2) +
      ((coeff (2 * r) (H ^ (2 * r + 1 + 1)) : ℤ) : ZMod 2) = 0 := by
    simpa [sum_zero_pow, CharTwo.two_eq_zero, CharTwo.add_self_eq_zero,
      zero_pow (by omega : 2 * r + 1 ≠ 0)] using hc
  simp only [hB, derivative_map, ← map_pow, ← map_add, ← map_mul, coeff_map,
    cast_apply]
  simpa [add_mul, mul_add, mul_comm, pow_succ, map_add] using hc'

lemma diagonal (H : PowerSeries ℤ) (r : ℕ) :
    coeff (r + 1) (H ^ (r + 1)) = coeff r (H ^ r * derivative ℤ H) := by
  have hh := derivative_coeff_pow H r (r + 1)
  simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one] at hh
  have hn : (r + 1 : ℤ) ≠ 0 := by omega
  apply mul_left_cancel₀ hn
  simpa [mul_comm] using hh

lemma diagonal_mod (H : PowerSeries ℤ) (r : ℕ) :
    let B := PowerSeries.map (Int.castRingHom (ZMod 2)) H
    coeff (r + 1) (B ^ (r + 1)) = coeff r (B ^ r * derivative (ZMod 2) B) := by
  dsimp
  rw [derivative_map, ← map_pow, ← map_pow, ← map_mul]
  simpa only [coeff_map, cast_apply] using
    congrArg (fun z : ℤ => (z : ZMod 2)) (diagonal H r)

lemma geometric (F : PowerSeries (ZMod 2)) (hF : ∀ n, coeff n F = 1) :
    (1 + X) * F = 1 := by
  ext n
  rw [add_mul, one_mul, map_add]
  cases n with
  | zero => simp [hF]
  | succ n => rw [coeff_X_succ, hF, hF, CharTwo.add_self_eq_zero]; simp

lemma even_equations (H : PowerSeries ℤ)
    (h : Defines (PowerSeries.map (Int.castRingHom ℚ) H))
    (B F : PowerSeries (ZMod 2)) (hB : B = PowerSeries.map (Int.castRingHom (ZMod 2)) H)
    (hF : ∀ n, coeff n F = 1) (r : ℕ) (hr : 0 < r) :
    coeff (2 * r) (B ^ (2 * r + 1) * F) = 0 := by
  have hh := integer_cleared H h (2 * r)
  have hc := congrArg (fun z : ℤ => (z : ZMod 2)) hh
  push_cast at hc
  simpa [hB, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, hF, ← map_pow, coeff_map,
    CharTwo.two_eq_zero, zero_pow (by omega : 2 * r ≠ 0)] using hc

lemma odd_power (B : PowerSeries (ZMod 2)) (r : ℕ) :
    B ^ (2 * r + 1) = B * (B ^ r) ^ 2 := by
  rw [Nat.mul_comm 2 r, pow_succ', pow_mul]

lemma mod_constant (H : PowerSeries ℤ)
    (h : Defines (PowerSeries.map (Int.castRingHom ℚ) H)) :
    constantCoeff (PowerSeries.map (Int.castRingHom (ZMod 2)) H) = 1 := by
  have hc := constant_one _ h
  have hi : constantCoeff H = 1 := by
    have hh : ((constantCoeff H : ℤ) : ℚ) = 1 := hc
    exact_mod_cast hh
  change ((constantCoeff H : ℤ) : ZMod 2) = 1
  rw [hi, Int.cast_one]

lemma characterization (H : PowerSeries ℤ)
    (h : Defines (PowerSeries.map (Int.castRingHom ℚ) H)) :
    ∃ T : PowerSeries (ZMod 2), T = 1 + X * T ^ 2 ∧
      PowerSeries.map (Int.castRingHom (ZMod 2)) H = (1 + X ^ 2) * T := by
  let B := PowerSeries.map (Int.castRingHom (ZMod 2)) H
  have hBc : constantCoeff B = 1 := mod_constant H h
  obtain ⟨E, O, hBE, hder, hEc⟩ := splitting B
  rw [hBc] at hEc
  let C := E ^ 2 + E * O + X * O ^ 2
  have hid : (derivative (ZMod 2) B + B) * B = C ^ 2 + X * (O ^ 2) ^ 2 := by
    dsimp [C]
    rw [hder, hBE]
    simp only [CharTwo.add_sq, mul_pow]
    ring_nf
    simp [CharTwo.two_eq_zero]
  have hC : C = 0 := by
    apply triangular C B hBc
    intro r
    have ho := odd_equations H h B rfl r
    rw [odd_power, ← mul_assoc, hid, split_even] at ho
    exact ho
  dsimp only [C] at hC
  have hEO : B = E * O := by
    rw [← sub_eq_zero, CharTwo.sub_eq_add, hBE]
    linear_combination hC
  let F : PowerSeries (ZMod 2) := PowerSeries.mk (fun _ => 1)
  have hF : ∀ n, coeff n F = 1 := by simp [F]
  have hFg := geometric F hF
  have hFs : F = (1 + X) * F ^ 2 := by
    linear_combination -F * hFg
  let D := (E + X * O) * F
  have hBF : B * F = D ^ 2 + X * ((E + O) * F) ^ 2 := by
    calc
      B * F = B * ((1 + X) * F ^ 2) := by rw [← hFs]
      _ = _ := by dsimp [D]; rw [hBE]; simp only [CharTwo.add_sq, mul_pow]; ring
  have hDc : constantCoeff D = 1 := by simp [D, hEc, F]
  have hD (r : ℕ) (hr : 0 < r) : coeff r (D * B ^ r) = 0 := by
    have he := even_equations H h B F rfl hF r hr
    have hp : B ^ (2 * r + 1) * F = (B * F) * (B ^ r) ^ 2 := by
      rw [odd_power]; ring
    rw [hp, hBF, split_even] at he
    exact he
  let J := 1 - X * derivative (ZMod 2) B * B⁻¹
  have hJc : constantCoeff J = 1 := by simp [J]
  have hJB : J * B = B - X * derivative (ZMod 2) B := by
    dsimp only [J]
    rw [sub_mul, one_mul, mul_assoc (X * derivative (ZMod 2) B),
      PowerSeries.inv_mul_cancel B (by simp [hBc]), mul_one]
  have hDJ : D = J := by
    apply sub_eq_zero.mp
    apply triangular (D - J) B hBc
    intro r
    cases r with
    | zero => simp [hDc, hJc]
    | succ r =>
      have hp : J * B ^ (r + 1) = B ^ (r + 1) - X * (B ^ r * derivative (ZMod 2) B) := by
        rw [pow_succ' B r, ← mul_assoc, hJB]
        ring
      rw [sub_mul, map_sub, hD _ (by omega), hp, map_sub, coeff_X_succ, diagonal_mod H r, sub_self, sub_self]
  have hDB : D * B = E ^ 2 := by
    rw [hDJ, hJB, hder, hBE, CharTwo.sub_eq_add]
    simp [add_assoc, CharTwo.add_self_eq_zero]
  have hDO : D * (1 + X) = E + X * O := by
    dsimp only [D]
    rw [mul_assoc, mul_comm F, hFg, mul_one]
  have hEOO : (E + X * O) * O = E ^ 2 := by
    rw [← sub_eq_zero, CharTwo.sub_eq_add]
    linear_combination hC
  have hEn : E ≠ 0 := fun he => by simp [he] at hEc
  have hEe : E = 1 + X := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hEn)
    calc
      E ^ 2 * E = (E + X * O) * (E * O) := by rw [← hEOO]; ring
      _ = (D * (1 + X)) * B := by rw [hDO, hEO]
      _ = (D * B) * (1 + X) := by ring
      _ = _ := by rw [hDB]
  have hEi : E * E⁻¹ = 1 := PowerSeries.mul_inv_cancel E (by simp [hEc])
  let T := O * E⁻¹
  have hOT : O = E * T := by
    dsimp only [T]
    rw [mul_left_comm E, hEi, mul_one]
  have hTe : T = 1 + X * T ^ 2 := by
    have ht : E ^ 2 * (T + (1 + X * T ^ 2)) = 0 := by
      calc
        _ = E ^ 2 + E * O + X * O ^ 2 := by rw [hOT]; ring
        _ = 0 := hC
    have ht' := (mul_eq_zero.mp ht).resolve_left (pow_ne_zero 2 hEn)
    simpa [CharTwo.neg_eq] using eq_neg_of_add_eq_zero_left ht'
  refine ⟨T, hTe, ?_⟩
  change B = _
  rw [hEO, hOT, hEe, ← mul_assoc, ← sq, CharTwo.add_sq, one_pow]

lemma coeff_T (T : PowerSeries (ZMod 2)) (hT : T = 1 + X * T ^ 2) (n : ℕ) :
    coeff n T = if ∃ k : ℕ, n + 1 = 2 ^ k then 1 else 0 := by
  classical
  have hs (m : ℕ) : coeff (m + 1) T = coeff m (T ^ 2) := by
    conv_lhs => rw [hT]
    rw [map_add, coeff_X_succ]
    simp
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero =>
      have hc := congrArg constantCoeff hT
      simp only [map_add, map_one, map_mul, constantCoeff_X, zero_mul, add_zero] at hc
      have he : ∃ k : ℕ, 0 + 1 = 2 ^ k := ⟨0, rfl⟩
      simpa [he] using hc
    | succ n =>
      rw [hs]
      rcases Nat.mod_two_eq_zero_or_one n with hn | hn
      · let r := n / 2
        have he : n = 2 * r := by dsimp [r]; omega
        rw [he, square_even, ih r (by omega)]
        have hp : (∃ k : ℕ, 2 * r + 1 + 1 = 2 ^ k) ↔ ∃ k : ℕ, r + 1 = 2 ^ k := by
          constructor
          · rintro ⟨k, hk⟩
            cases k with
            | zero => norm_num at hk
            | succ k =>
              refine ⟨k, ?_⟩
              rw [pow_succ] at hk
              omega
          · rintro ⟨k, hk⟩
            refine ⟨k + 1, ?_⟩
            rw [pow_succ]
            omega
        simp only [hp]
      · let r := n / 2
        have he : n = 2 * r + 1 := by dsimp [r]; omega
        rw [he, square_odd]
        have hp : ¬ ∃ k : ℕ, (2 * r + 1) + 1 + 1 = 2 ^ k := by
          rintro ⟨k, hk⟩
          cases k with
          | zero => norm_num at hk
          | succ k => rw [pow_succ] at hk; omega
        simp only [hp, if_false]

lemma exponent_large {n k : ℕ} (hn : 3 < n)
    (h : n + 1 = 2 ^ k ∨ n - 1 = 2 ^ k) : 1 < k := by
  by_contra hk
  have hk' : k = 0 ∨ k = 1 := by omega
  rcases hk' with rfl | rfl <;> norm_num at h <;> omega

lemma four_dvd_power (k : ℕ) (hk : 1 < k) : 4 ∣ 2 ^ k := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (show 2 ≤ k by omega)
  rw [pow_add]
  exact ⟨2 ^ j, rfl⟩

lemma support_disjoint (n : ℕ) (hn : 3 < n) :
    ¬ ((∃ k : ℕ, n + 1 = 2 ^ k) ∧ ∃ k : ℕ, n - 1 = 2 ^ k) := by
  rintro ⟨⟨k, hk⟩, ⟨j, hj⟩⟩
  have hk4 := four_dvd_power k (exponent_large hn (Or.inl hk))
  have hj4 := four_dvd_power j (exponent_large hn (Or.inr hj))
  rw [← hk] at hk4
  rw [← hj] at hj4
  omega

lemma support_pattern (n : ℕ) (hn : 3 < n) :
    ((∃ k : ℕ, n + 1 = 2 ^ k) ∨ ∃ k : ℕ, n - 1 = 2 ^ k) ↔
      ∃ k : ℕ, 1 < k ∧ (n = 2 ^ k - 1 ∨ n = 2 ^ k + 1) := by
  constructor
  · rintro (⟨k, hk⟩ | ⟨k, hk⟩)
    · exact ⟨k, exponent_large hn (Or.inl hk), Or.inl (by omega)⟩
    · exact ⟨k, exponent_large hn (Or.inr hk), Or.inr (by omega)⟩
  · rintro ⟨k, hk, he | he⟩
    · exact Or.inl ⟨k, by have := Nat.two_pow_pos k; omega⟩
    · exact Or.inr ⟨k, by omega⟩

lemma support_coeff (T : PowerSeries (ZMod 2)) (hT : T = 1 + X * T ^ 2)
    (n : ℕ) (hn : 3 < n) :
    coeff n ((1 + X ^ 2) * T) = 1 ↔
      ∃ k : ℕ, 1 < k ∧ (n = 2 ^ k - 1 ∨ n = 2 ^ k + 1) := by
  classical
  rw [add_mul, one_mul, map_add, coeff_X_pow_mul', if_pos (by omega : 2 ≤ n),
    coeff_T T hT n, coeff_T T hT (n - 2)]
  rw [show n - 2 + 1 = n - 1 by omega]
  rw [← support_pattern n hn]
  have hd := support_disjoint n hn
  by_cases hp : ∃ k : ℕ, n + 1 = 2 ^ k <;>
    by_cases hq : ∃ k : ℕ, n - 1 = 2 ^ k <;> simp_all

lemma odd_coeff_iff (H : PowerSeries ℤ) (n : ℕ) :
    (∃ z : ℤ, coeff n (PowerSeries.map (Int.castRingHom ℚ) H) = (z : ℚ) ∧ Odd z) ↔
      coeff n (PowerSeries.map (Int.castRingHom (ZMod 2)) H) = 1 := by
  simp only [coeff_map, cast_apply, ZMod.intCast_eq_one_iff_odd]
  constructor
  · rintro ⟨z, hz, ho⟩
    have he : coeff n H = z := by exact_mod_cast hz
    simpa [he] using ho
  · intro ho
    exact ⟨coeff n H, rfl, ho⟩

end OMA.A397592Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a397592.main := by
  intro A hA n hn
  obtain ⟨H, rfl⟩ := OMA.A397592Proof.integer_series A hA
  obtain ⟨T, hT, hB⟩ := OMA.A397592Proof.characterization H hA
  rw [OMA.A397592Proof.odd_coeff_iff, hB]
  exact OMA.A397592Proof.support_coeff T hT n hn
