import OMAStatements.S_oeis_a393850
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.PowerSeries.Expand

namespace OMA.P_oeis_a393850

open PowerSeries Finset
open scoped Classical

private lemma coeff_sq_zmod2 (F : PowerSeries (ZMod 2)) (m : ℕ) :
    coeff m (F ^ 2) = if 2 ∣ m then coeff (m / 2) F else 0 := by
  have h : expand 2 (by decide) F = F ^ 2 := by
    simpa only [ZMod.frobenius_zmod, MvPowerSeries.map_id, RingHom.id_apply, expand] using
      (MvPowerSeries.map_frobenius_expand (σ := Unit) (R := ZMod 2) 2 (by decide) (f := F))
  rw [← h, coeff_expand]

private lemma coeff_mul_of_X_pow_dvd {R : Type*} [CommRing R] {f g : PowerSeries R} {n : ℕ}
    (hg : X ^ n ∣ g) : coeff n (f * g) = coeff 0 f * coeff n g := by
  obtain ⟨r, rfl⟩ := hg
  rw [mul_left_comm, coeff_X_pow_mul', coeff_X_pow_mul', if_pos le_rfl, if_pos le_rfl,
    Nat.sub_self, coeff_zero_eq_constantCoeff, map_mul, ← coeff_zero_eq_constantCoeff]

private noncomputable def cat2 : PowerSeries (ZMod 2) :=
  PowerSeries.mk fun n => if n = 0 ∨ ∃ k : ℕ, n = 2 ^ k then 1 else 0

private lemma cat2_one : coeff 1 cat2 = 1 := by
  simp only [cat2, coeff_mk]; exact if_pos (Or.inr ⟨0, rfl⟩)

private lemma cat2_odd_zero {n : ℕ} (h1 : n ≠ 1) (ho : ¬ 2 ∣ n) : coeff n cat2 = 0 := by
  simp only [cat2, coeff_mk, ite_eq_right_iff, one_ne_zero, imp_false, not_or, not_exists]
  refine ⟨fun h0 => ho (h0 ▸ dvd_zero 2), fun k hk => ?_⟩
  cases k with
  | zero => exact h1 hk
  | succ k => exact ho ⟨2 ^ k, by rw [hk, pow_succ']⟩

private lemma cat2_sq : cat2 ^ 2 = cat2 + X := by
  ext m
  rw [coeff_sq_zmod2, map_add, coeff_X]
  by_cases hm0 : m = 0
  · subst hm0; simp [cat2]
  · by_cases hm1 : m = 1
    · subst hm1; rw [cat2_one, if_neg (by decide : ¬ 2 ∣ 1), if_pos rfl]; decide
    · rw [if_neg hm1, add_zero]
      by_cases h2m : 2 ∣ m
      · obtain ⟨r, rfl⟩ := h2m
        have hr0 : r ≠ 0 := by omega
        simp only [dvd_mul_right, ↓reduceIte, Nat.mul_div_right _ (by omega : 0 < 2), cat2, coeff_mk,
          hr0, hm0, false_or]
        have hiff : (∃ k : ℕ, r = 2 ^ k) ↔ ∃ k : ℕ, 2 * r = 2 ^ k := by
          constructor
          · rintro ⟨k, rfl⟩; exact ⟨k + 1, by rw [pow_succ']⟩
          · rintro ⟨k, hk⟩
            cases k with
            | zero => omega
            | succ k => exact ⟨k, by rw [pow_succ'] at hk; omega⟩
        simp [hiff]
      · simp [h2m, cat2_odd_zero hm1 h2m]

private lemma cat2_deriv : derivative (ZMod 2) cat2 = 1 := by
  ext m
  rw [coeff_derivative, coeff_one]
  cases m with
  | zero => simp [cat2_one]
  | succ m =>
    simp only [Nat.succ_ne_zero, ↓reduceIte]
    by_cases h2 : 2 ∣ m + 2
    · have hz : ((m + 2 : ℕ) : ZMod 2) = 0 := (ZMod.natCast_eq_zero_iff _ 2).mpr h2
      rw [show ((m + 1 : ℕ) : ZMod 2) + 1 = ((m + 2 : ℕ) : ZMod 2) by push_cast; ring, hz, mul_zero]
    · rw [cat2_odd_zero (by omega) h2, zero_mul]

private lemma coeff_cat2_mul_sq (F : PowerSeries (ZMod 2)) (m : ℕ) :
    coeff (2 * m + 1) (cat2 * F ^ 2) = coeff m F := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (f := fun i j => coeff i cat2 * coeff j (F ^ 2))]
  rw [sum_eq_single 1]
  · rw [cat2_one, one_mul, show 2 * m + 1 - 1 = 2 * m by omega, coeff_sq_zmod2]
    simp [Nat.mul_div_right _ (by omega : 0 < 2)]
  · intro i hi hi1
    have hle : i ≤ 2 * m + 1 := Nat.lt_succ_iff.mp (mem_range.mp hi)
    by_cases h2i : 2 ∣ i
    · rw [coeff_sq_zmod2, if_neg (by obtain ⟨r, rfl⟩ := h2i; intro ⟨t, ht⟩; omega), mul_zero]
    · rw [cat2_odd_zero hi1 h2i, zero_mul]
  · intro h; exact absurd (mem_range.mpr (by omega)) h

private lemma cat2_pow_diag : ∀ m : ℕ, coeff m (cat2 ^ m) = 1 := fun m => by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    cases m with
    | zero => simp
    | succ m =>
      rcases Nat.even_or_odd (m + 1) with ⟨r, hr⟩ | ⟨r, hr⟩
      · have h1 : m + 1 = 2 * r := by omega
        rw [h1, show cat2 ^ (2 * r) = (cat2 ^ r) ^ 2 by rw [mul_comm, pow_mul], coeff_sq_zmod2]
        simp [ih r (by omega)]
      · rw [hr, show cat2 ^ (2 * r + 1) = cat2 * (cat2 ^ r) ^ 2 by
            rw [pow_succ, mul_comm 2 r, pow_mul, mul_comm],
          coeff_cat2_mul_sq]
        exact ih r (by omega)

private lemma cat2_pow_zero : ∀ m n : ℕ, m ≤ 2 * n → n < m → coeff n (cat2 ^ m) = 0 := fun m => by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro n h1 h2
    rcases Nat.even_or_odd m with ⟨r, hr⟩ | ⟨r, hr⟩
    · have hm : m = 2 * r := by omega
      rw [hm, show cat2 ^ (2 * r) = (cat2 ^ r) ^ 2 by rw [mul_comm, pow_mul], coeff_sq_zmod2]
      split_ifs with h2n
      · obtain ⟨j, rfl⟩ := h2n
        rw [Nat.mul_div_right _ (by omega : 0 < 2)]
        exact ih r (by omega) j (by omega) (by omega)
      · rfl
    · have hr1 : 1 ≤ r := by omega
      have hpow : cat2 ^ m = cat2 ^ (2 * r) + X * cat2 ^ (2 * r - 1) := by
        calc cat2 ^ m = cat2 ^ (2 * r - 1) * cat2 ^ 2 := by rw [← pow_add, show 2 * r - 1 + 2 = m by omega]
          _ = cat2 ^ (2 * r - 1) * (cat2 + X) := by rw [cat2_sq]
          _ = cat2 ^ (2 * r) + X * cat2 ^ (2 * r - 1) := by
                rw [mul_add, ← pow_succ, show 2 * r - 1 + 1 = 2 * r by omega, mul_comm _ X]
      obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
      rw [hpow, map_add, coeff_succ_X_mul, Nat.succ_eq_add_one]
      by_cases hne : j + 1 = 2 * r
      · rw [hne, show j = 2 * r - 1 by omega, cat2_pow_diag (2 * r), cat2_pow_diag (2 * r - 1)]
        decide
      · rw [ih (2 * r) (by omega) (j + 1) (by omega) (by omega),
          ih (2 * r - 1) (by omega) j (by omega) (by omega), add_zero]

private theorem main_proved : type_of% @OMA.S_oeis_a393850.main := by
  intro a ha0 ha1 hcond
  let A : PowerSeries ℤ := PowerSeries.mk a
  let φ : ℤ →+* ZMod 2 := Int.castRingHom (ZMod 2)
  let A2 : PowerSeries (ZMod 2) := A.map φ
  have hmap_deriv (F : PowerSeries ℤ) : (derivative ℤ F).map φ = derivative (ZMod 2) (F.map φ) := by
    ext k; simp [coeff_map, coeff_derivative]
  have hA2_0 : coeff 0 A2 = 1 := by simp [A2, A, ha0]
  have hA2_1 : coeff 1 A2 = 1 := by simp [A2, A, ha1]
  have h2z : (2 : ZMod 2) = 0 := by decide
  have hA2_pow (m : ℕ) (hm : 1 ≤ m) : coeff m (A2 ^ (m + 1)) = 0 := by
    rw [show A2 ^ (m + 1) = (A ^ (m + 1)).map φ by simp [A2], coeff_map]
    change ((coeff m (A ^ (m + 1)) : ℤ) : ZMod 2) = 0
    rw [hcond m hm]
    have h2 : (2 : ℤ) ∣ (m : ℤ) * ((m : ℤ) + 1) := by
      rcases Nat.even_or_odd m with ⟨r, hr⟩ | ⟨r, hr⟩
      · exact ⟨r * (m + 1), by push_cast [hr]; ring⟩
      · exact ⟨m * (r + 1), by push_cast [hr]; ring⟩
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr (dvd_mul_of_dvd_left h2 _)
  have hA2_deriv (m : ℕ) (hm : 1 ≤ m) :
      coeff (2 * m) (A2 ^ (2 * m + 1) * derivative (ZMod 2) A2) = 0 := by
    have hd := congrArg (coeff (2 * m)) (derivative_pow A (2 * m + 2))
    rw [coeff_derivative, hcond (2 * m + 1) (by omega), Nat.add_sub_cancel,
      show 2 * m + 2 - 1 = 2 * m + 1 by omega] at hd
    have hZ : coeff (2 * m) (A ^ (2 * m + 1) * derivative ℤ A) =
        ((2 * m + 1 : ℕ) : ℤ) ^ 2 * coeff (2 * m) (A ^ (2 * m + 2)) := by
      have h1 : ((2 * m + 2 : ℕ) : ℤ) * coeff (2 * m) (A ^ (2 * m + 1) * derivative ℤ A) =
          ((2 * m + 2 : ℕ) : ℤ) * (((2 * m + 1 : ℕ) : ℤ) ^ 2 * coeff (2 * m) (A ^ (2 * m + 2))) := by
        rw [show ((2 * m + 2 : ℕ) : ℤ) * coeff (2 * m) (A ^ (2 * m + 1) * derivative ℤ A) =
            coeff (2 * m) (((2 * m + 2 : ℕ) : PowerSeries ℤ) * A ^ (2 * m + 1) * derivative ℤ A) by
              rw [mul_assoc, ← nsmul_eq_mul, ← nsmul_eq_mul, map_nsmul]]
        rw [← hd]; push_cast; ring
      exact mul_left_cancel₀ (by positivity : ((2 * m + 2 : ℕ) : ℤ) ≠ 0) h1
    have hM := congrArg φ hZ
    have hL : φ (coeff (2 * m) (A ^ (2 * m + 1) * derivative ℤ A)) =
        coeff (2 * m) (A2 ^ (2 * m + 1) * derivative (ZMod 2) A2) := by
      rw [← coeff_map, map_mul, map_pow, hmap_deriv]
    have hR : φ (((2 * m + 1 : ℕ) : ℤ) ^ 2 * coeff (2 * m) (A ^ (2 * m + 2))) = 0 := by
      rw [map_mul, ← coeff_map,
        show (A ^ (2 * m + 2)).map φ = (A2 ^ (m + 1)) ^ 2 by
          rw [map_pow, ← pow_mul, show (m + 1) * 2 = 2 * m + 2 by omega],
        coeff_sq_zmod2]
      simp [hA2_pow m hm]
    exact hL.symm.trans (hM.trans hR)
  have hA2_eq : ∀ n : ℕ, coeff n A2 = coeff n cat2 := fun n => by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      rcases n with _ | _ | n'
      · simp [hA2_0, cat2]
      · rw [hA2_1, cat2_one]
      · let n := n' + 2
        have hX : X ^ n ∣ A2 - cat2 := X_pow_dvd_iff.mpr fun j hj => by
          rw [map_sub, ih j hj, sub_self]
        rcases Nat.even_or_odd n with ⟨m, hm⟩ | ⟨m, hm⟩
        · have hsub : A2 ^ (n + 1) - cat2 ^ (n + 1) =
              (∑ i ∈ range (n + 1), A2 ^ i * cat2 ^ (n - i)) * (A2 - cat2) := by
            simpa only [Nat.add_sub_cancel] using (geom_sum₂_mul A2 cat2 (n + 1)).symm
          have hc := congrArg (coeff n) hsub
          rw [map_sub, hA2_pow n (by omega), cat2_pow_zero (n + 1) n (by omega) (by omega),
            sub_self, coeff_mul_of_X_pow_dvd hX] at hc
          have h0 : coeff 0 (∑ i ∈ range (n + 1), A2 ^ i * cat2 ^ (n - i)) = 1 := by
            rw [map_sum, sum_congr rfl fun i _ => by
              rw [coeff_zero_eq_constantCoeff, map_mul, map_pow, map_pow,
                ← coeff_zero_eq_constantCoeff, hA2_0,
                show coeff 0 cat2 = 1 by simp [cat2], one_pow, one_pow, one_mul]]
            rw [sum_const, card_range, nsmul_eq_mul, mul_one, show n + 1 = 2 * m + 1 by omega]
            push_cast; rw [h2z, zero_mul, zero_add]
          rw [h0, one_mul, map_sub] at hc
          exact sub_eq_zero.mp hc.symm
        · have hm1 : 1 ≤ m := by omega
          have hX1 : X ^ (2 * m + 1) ∣ A2 ^ (2 * m + 1) - cat2 ^ (2 * m + 1) :=
            (show X ^ (2 * m + 1) ∣ A2 - cat2 from hm ▸ hX).trans (sub_dvd_pow_sub_pow A2 cat2 _)
          have hX2 : X ^ (2 * m) ∣ derivative (ZMod 2) A2 - derivative (ZMod 2) cat2 :=
            X_pow_dvd_iff.mpr fun j hj => by
              rw [map_sub, coeff_derivative, coeff_derivative, ih (j + 1) (by omega), sub_self]
          have hsplit : A2 ^ (2 * m + 1) * derivative (ZMod 2) A2 =
              (A2 ^ (2 * m + 1) - cat2 ^ (2 * m + 1)) * derivative (ZMod 2) A2 +
              cat2 ^ (2 * m + 1) * (derivative (ZMod 2) A2 - derivative (ZMod 2) cat2) +
              cat2 ^ (2 * m + 1) * derivative (ZMod 2) cat2 := by ring
          have hc := congrArg (coeff (2 * m)) hsplit
          have h1 : coeff (2 * m) ((A2 ^ (2 * m + 1) - cat2 ^ (2 * m + 1)) * derivative (ZMod 2) A2) = 0 :=
            X_pow_dvd_iff.mp (dvd_mul_of_dvd_left hX1 _) (2 * m) (by omega)
          have h2 : coeff (2 * m) (cat2 ^ (2 * m + 1) * (derivative (ZMod 2) A2 - derivative (ZMod 2) cat2)) =
              coeff n A2 - coeff n cat2 := by
            rw [coeff_mul_of_X_pow_dvd hX2, coeff_zero_eq_constantCoeff, map_pow,
              ← coeff_zero_eq_constantCoeff, show coeff 0 cat2 = 1 by simp [cat2], one_pow, one_mul,
              map_sub, coeff_derivative, coeff_derivative, ← hm]
            have hodd : ((2 * m : ℕ) : ZMod 2) + 1 = 1 := by
              rw [Nat.cast_mul, Nat.cast_ofNat, h2z, zero_mul, zero_add]
            rw [hodd, mul_one, mul_one]
          rw [hA2_deriv m hm1, map_add, map_add, h1, h2, cat2_deriv, mul_one,
            cat2_pow_zero (2 * m + 1) (2 * m) (by omega) (by omega), zero_add, add_zero] at hc
          exact sub_eq_zero.mp hc.symm
  intro n hn
  have hodd : Odd (a n) ↔ ((a n : ℤ) : ZMod 2) = 1 := by
    constructor
    · rintro ⟨r, hr⟩; rw [hr]; push_cast; rw [h2z, zero_mul, zero_add]
    · intro h
      have hnd : ¬ (2 : ℤ) ∣ a n := fun hd =>
        one_ne_zero (h.symm.trans ((ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr hd))
      exact ⟨a n / 2, by omega⟩
  rw [hodd, show ((a n : ℤ) : ZMod 2) = coeff n A2 by simp [A2, A, φ], hA2_eq n]
  simp only [cat2, coeff_mk, show n ≠ 0 by omega, false_or]
  split_ifs with h <;> simp [h]

end OMA.P_oeis_a393850

theorem OMA.solution : type_of% @OMA.S_oeis_a393850.main :=
  OMA.P_oeis_a393850.main_proved
