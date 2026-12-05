import OMAStatements.S_oeis_a389343
import Mathlib

/-!
# A389343: the generating function of 3-coloured partitions with colour weight `≡ 0 (mod 3)`

This is a roots-of-unity filter. With `ω` a primitive cube root of unity,
`1 + ω^s + ω^(2s)` is `3` when `3 ∣ s` and `0` otherwise (`filt`), so `3 a(n)` is
`∑_{t < 3} [x^n] ∏_{j < n} ∏_{c < 3} (1 - ω^(tc) x^(j+1))⁻¹`.

* The coefficient of `x^n` only sees the truncated geometric series `∑_{k ≤ n}` (`trunc_dvd`,
  `prod_congr_mod`). Expanding that product of sums over all `m : Fin n → Fin 3 → Fin (n+1)` gives
  `∑_m [weight m = n] ω^(t · colour m)` (`coeff_F`).
* For `t = 0` the product is `∏ (1 - x^(j+1))⁻³`. For `t = 1, 2`,
  `(1 - Y)(1 - zY)(1 - z²Y) = 1 - Y³` with `z = ω^t` (`three_factors`), so the product is
  `∏ (1 - x^(3(j+1)))⁻¹` (`G_prim`).
-/

namespace OMA.P389343

open PowerSeries Finset OMA.S_oeis_a389343

/-- A primitive cube root of unity. -/
noncomputable def ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / 3)

lemma hω : IsPrimitiveRoot ω 3 := Complex.isPrimitiveRoot_exp 3 (by norm_num)

lemma ω3 : ω ^ 3 = 1 := hω.pow_eq_one

lemma ωsum : 1 + ω + ω ^ 2 = 0 := by
  have := hω.geom_sum_eq_zero (by norm_num)
  simpa [Finset.sum_range_succ, add_assoc] using this

lemma filt (s : ℕ) : (1 : ℂ) + ω ^ s + ω ^ (2 * s) = if s % 3 = 0 then 3 else 0 := by
  obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 3 ∧ s = 3 * q + r :=
    ⟨s / 3, s % 3, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod s 3).symm⟩
  have e1 : ω ^ (3 * q + r) = ω ^ r := by rw [pow_add, pow_mul, ω3, one_pow, one_mul]
  have e2 : ω ^ (2 * (3 * q + r)) = ω ^ (2 * r) := by
    rw [show 2 * (3 * q + r) = 3 * (2 * q) + 2 * r by ring, pow_add, pow_mul, ω3, one_pow, one_mul]
  rw [e1, e2]
  interval_cases r
  · rw [if_pos (by omega)]; norm_num
  · rw [if_neg (by omega)]; simpa using ωsum
  · rw [if_neg (by omega)]; linear_combination ωsum + ω * ω3

/-- A truncated geometric series agrees with the inverse modulo `X ^ (n + 1)`. -/
lemma trunc_dvd (n d : ℕ) (hd : 1 ≤ d) (z : ℂ) :
    (X : PowerSeries ℂ) ^ (n + 1) ∣
      (∑ k ∈ range (n + 1), (C z * X ^ d : PowerSeries ℂ) ^ k) - (1 - C z * X ^ d)⁻¹ := by
  set y : PowerSeries ℂ := C z * X ^ d with hy
  have hc : constantCoeff (1 - y) ≠ 0 := by
    obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
    simp [y, pow_succ]
  have hinv : (1 - y) * (1 - y)⁻¹ = 1 := PowerSeries.mul_inv_cancel _ hc
  have hg : (∑ k ∈ range (n + 1), y ^ k) * (1 - y) = 1 - y ^ (n + 1) := geom_sum_mul_neg y (n + 1)
  have key : (∑ k ∈ range (n + 1), y ^ k) - (1 - y)⁻¹ = -(y ^ (n + 1)) * (1 - y)⁻¹ := by
    calc (∑ k ∈ range (n + 1), y ^ k) - (1 - y)⁻¹
        = ((∑ k ∈ range (n + 1), y ^ k) * (1 - y) - 1) * (1 - y)⁻¹ := by
          rw [sub_mul, mul_assoc, hinv, mul_one, one_mul]
      _ = -(y ^ (n + 1)) * (1 - y)⁻¹ := by rw [hg]; ring
  rw [key]
  apply Dvd.dvd.mul_right
  rw [dvd_neg, show y ^ (n + 1) = C (z ^ (n + 1)) * X ^ (d * (n + 1)) by
    rw [hy, mul_pow, ← map_pow, ← pow_mul]]
  exact Dvd.dvd.mul_left (pow_dvd_pow X (by nlinarith)) _

/-- Products of factors that agree modulo `X ^ N` agree modulo `X ^ N`. -/
lemma prod_congr_mod {ι : Type*} [DecidableEq ι] (s : Finset ι) (f g : ι → PowerSeries ℂ) (N : ℕ)
    (h : ∀ i ∈ s, (X : PowerSeries ℂ) ^ N ∣ f i - g i) :
    (X : PowerSeries ℂ) ^ N ∣ ∏ i ∈ s, f i - ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [prod_insert hi, prod_insert hi]
    have h1 := h i (mem_insert_self i s)
    have h2 := ih (fun j hj => h j (mem_insert_of_mem hj))
    have e : f i * ∏ j ∈ s, f j - g i * ∏ j ∈ s, g j =
        (f i - g i) * ∏ j ∈ s, f j + g i * (∏ j ∈ s, f j - ∏ j ∈ s, g j) := by ring
    rw [e]
    exact dvd_add (h1.mul_right _) (h2.mul_left _)

/-- The truncated product. -/
noncomputable def F (n t : ℕ) : PowerSeries ℂ :=
  ∏ j : Fin n, ∏ c : Fin 3, ∑ k ∈ range (n + 1), (C (ω ^ (t * c.val)) * X ^ (j.val + 1)) ^ k

/-- The full product. -/
noncomputable def G (n t : ℕ) : PowerSeries ℂ :=
  ∏ j : Fin n, ∏ c : Fin 3, (1 - C (ω ^ (t * c.val)) * X ^ (j.val + 1))⁻¹

lemma coeff_F_eq_G (n t : ℕ) : coeff n (F n t) = coeff n (G n t) := by
  have hd : (X : PowerSeries ℂ) ^ (n + 1) ∣ F n t - G n t :=
    prod_congr_mod _ _ _ _ fun j _ => prod_congr_mod _ _ _ _ fun c _ =>
      trunc_dvd n (j.val + 1) (by omega) _
  obtain ⟨q, hq⟩ := hd
  have h0 : coeff n (F n t - G n t) = 0 := by rw [hq, coeff_X_pow_mul']; simp
  rwa [map_sub, sub_eq_zero] at h0

/-- Expanding the truncated product. -/
lemma coeff_F (n t : ℕ) : coeff n (F n t) =
    ∑ m : Fin n → Fin 3 → Fin (n + 1),
      if (∑ j : Fin n, ∑ c : Fin 3, (j.val + 1) * (m j c).val) = n then
        ω ^ (t * ∑ j : Fin n, ∑ c : Fin 3, c.val * (m j c).val) else 0 := by
  have hr : ∀ j : Fin n, ∀ c : Fin 3,
      ∑ k ∈ range (n + 1), (C (ω ^ (t * c.val)) * X ^ (j.val + 1) : PowerSeries ℂ) ^ k
        = ∑ k : Fin (n + 1), C (ω ^ (t * c.val * k.val)) * X ^ ((j.val + 1) * k.val) := by
    intro j c
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_pow, ← map_pow, ← pow_mul, ← pow_mul]
  simp only [F, hr]
  simp only [Fintype.prod_sum]
  rw [map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [show (∏ j : Fin n, ∏ c : Fin 3,
        C (ω ^ (t * (c : ℕ) * (m j c : ℕ))) * X ^ (((j : ℕ) + 1) * (m j c : ℕ)) : PowerSeries ℂ)
      = C (ω ^ (t * ∑ j : Fin n, ∑ c : Fin 3, (c : ℕ) * (m j c : ℕ))) *
          X ^ (∑ j : Fin n, ∑ c : Fin 3, ((j : ℕ) + 1) * (m j c : ℕ)) by
    simp only [Finset.prod_mul_distrib, ← map_prod, Finset.prod_pow_eq_pow_sum, Finset.mul_sum,
      mul_assoc]]
  rw [coeff_C_mul_X_pow]
  by_cases hW : (∑ j : Fin n, ∑ c : Fin 3, ((j : ℕ) + 1) * (m j c : ℕ)) = n
  · rw [if_pos hW.symm, if_pos hW]
  · rw [if_neg (Ne.symm hW), if_neg hW]

/-- `(1 - Y)(1 - zY)(1 - z²Y) = 1 - Y³` for a primitive cube root `z`. -/
lemma three_factors (z : ℂ) (h1 : 1 + z + z ^ 2 = 0) (h3 : z ^ 3 = 1) (Y : PowerSeries ℂ) :
    ∏ c : Fin 3, (1 - C (z ^ c.val) * Y) = 1 - Y ^ 3 := by
  rw [Fin.prod_univ_three]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, map_one, pow_one, one_mul, map_pow]
  have e1 : C (1 + z + z ^ 2) = (0 : PowerSeries ℂ) := by rw [h1, map_zero]
  have e3 : C (z ^ 3) = (1 : PowerSeries ℂ) := by rw [h3, map_one]
  simp only [map_add, map_one, map_pow] at e1 e3
  linear_combination (-Y + C z * Y ^ 2) * e1 - Y ^ 3 * e3

lemma G_prim (n t : ℕ) (z : ℂ) (hz : ω ^ t = z) (h1 : 1 + z + z ^ 2 = 0) (h3 : z ^ 3 = 1) :
    G n t = ∏ j ∈ range n, (1 - (X : PowerSeries ℂ) ^ (3 * (j + 1)))⁻¹ := by
  rw [Finset.prod_range (fun j => (1 - (X : PowerSeries ℂ) ^ (3 * (j + 1)))⁻¹), G]
  refine Finset.prod_congr rfl fun j _ => ?_
  have hc : ∀ c : Fin 3, constantCoeff (1 - C (ω ^ (t * c.val)) * (X : PowerSeries ℂ) ^ (j.val + 1)) ≠ 0 := by
    intro c; simp [pow_succ]
  rw [PowerSeries.eq_inv_iff_mul_eq_one (by
    rw [map_sub, map_one, map_pow, constantCoeff_X, zero_pow (by omega)]; norm_num)]
  have hf : ∏ c : Fin 3, (1 - C (ω ^ (t * c.val)) * (X : PowerSeries ℂ) ^ (j.val + 1)) =
      1 - X ^ (3 * (j.val + 1)) := by
    have hzc : ∀ c : Fin 3, ω ^ (t * c.val) = z ^ c.val := fun c => by rw [pow_mul, hz]
    simp only [hzc]
    rw [three_factors z h1 h3, ← pow_mul, Nat.mul_comm]
  rw [← hf, ← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun c _ => PowerSeries.inv_mul_cancel _ (hc c)

lemma G_zero (n : ℕ) : G n 0 = ∏ j ∈ range n, ((1 - (X : PowerSeries ℂ) ^ (j + 1))⁻¹) ^ 3 := by
  rw [Finset.prod_range (fun j => ((1 - (X : PowerSeries ℂ) ^ (j + 1))⁻¹) ^ 3), G]
  refine Finset.prod_congr rfl fun j _ => ?_
  simp [pow_three]

end OMA.P389343

open OMA.P389343 in
theorem OMA.solution : type_of% @OMA.S_oeis_a389343.main := by
  intro n
  have hsum : (3 : ℂ) * (OMA.S_oeis_a389343.a n : ℂ) =
      PowerSeries.coeff n (F n 0) + PowerSeries.coeff n (F n 1) + PowerSeries.coeff n (F n 2) := by
    rw [coeff_F, coeff_F, coeff_F, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      OMA.S_oeis_a389343.a, Finset.natCast_card_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    by_cases hW : (∑ j : Fin n, ∑ c : Fin 3, (j.val + 1) * (m j c).val) = n
    · simp only [hW, if_true, true_and, zero_mul, pow_zero, one_mul]
      have := filt (∑ j : Fin n, ∑ c : Fin 3, c.val * (m j c).val)
      rw [this]
      split_ifs <;> norm_num
    · simp [hW]
  rw [coeff_F_eq_G, coeff_F_eq_G, coeff_F_eq_G, G_zero,
    G_prim n 1 ω (pow_one ω) ωsum ω3,
    G_prim n 2 (ω ^ 2) rfl (by linear_combination ωsum + ω * ω3)
      (by rw [← pow_mul]; norm_num; rw [show (6 : ℕ) = 3 * 2 by rfl, pow_mul, ω3, one_pow])] at hsum
  rw [map_add, two_mul, map_add]
  linear_combination (1 / 3 : ℂ) * hsum
