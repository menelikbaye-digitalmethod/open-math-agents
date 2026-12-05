import OMAStatements.S_oeis_a395833
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

open OMA.S_oeis_a395833 PowerSeries

private lemma dvd_mul_coeff_pow (B : PowerSeries ℤ) {e m : ℕ} (hm : 1 ≤ m) :
    (e : ℤ) ∣ (m : ℤ) * coeff m (B ^ e) := by
  have hd := congrArg (coeff (m - 1)) ((derivative ℤ).leibniz_pow B e)
  rw [coeff_derivative, show m - 1 + 1 = m by omega, map_nsmul, nsmul_eq_mul] at hd
  rw [show ((m - 1 : ℕ) : ℤ) + 1 = m by omega, mul_comm] at hd
  exact ⟨coeff (m - 1) (B ^ (e - 1) • derivative ℤ B), hd⟩

private lemma dvd_mul_of_odd_sub {n k : ℕ} {a C : ℤ} (hk : 1 ≤ k) (hkn : k < n)
    (ha : ((2 * k - 1 : ℕ) : ℤ) ∣ a)
    (hC : ((2 * n - 1 : ℕ) : ℤ) ∣ ((n - k : ℕ) : ℤ) * C) :
    ((2 * n - 1 : ℕ) : ℤ) ∣ a * C := by
  set M := 2 * n - 1; set m := n - k; set d := Nat.gcd M m
  have hd : 0 < d := Nat.gcd_pos_of_pos_right M (by omega)
  have hMd := Nat.gcd_dvd_left M m; have hmd := Nat.gcd_dvd_right M m
  have hM : M = d * (M / d) := (Nat.mul_div_cancel' hMd).symm
  have hm : m = d * (m / d) := (Nat.mul_div_cancel' hmd).symm
  have hd_a : (d : ℤ) ∣ a := (Int.ofNat_dvd.mpr <| by
    rw [show 2 * k - 1 = M - 2 * m by omega]
    exact Nat.dvd_sub hMd (dvd_mul_of_dvd_right hmd 2)).trans ha
  have hM'_C : ((M / d : ℕ) : ℤ) ∣ C := by
    refine (Nat.isCoprime_iff_coprime.mpr (Nat.coprime_div_gcd_div_gcd hd)).dvd_of_dvd_mul_left ?_
    obtain ⟨q, hq⟩ := hC
    rw [hM, hm, Nat.cast_mul, Nat.cast_mul] at hq
    exact ⟨q, mul_left_cancel₀ (by positivity : (d : ℤ) ≠ 0) (by linarith)⟩
  rw [hM, Nat.cast_mul]; exact mul_dvd_mul hd_a hM'_C

private def invP (d : ℕ) : PowerSeries (ZMod 3) :=
  mk fun r => (-1 : ZMod 3) ^ r * ((Nat.choose (d + r) r : ℕ) : ZMod 3)

private lemma one_add_X_pow_mul_invP (d : ℕ) :
    (1 + (X : PowerSeries (ZMod 3))) ^ (d + 1) * invP d = 1 := by
  induction d with
  | zero =>
    ext n; rw [pow_one, add_mul, one_mul, map_add]
    cases n with
    | zero => simp [invP, coeff_zero_eq_constantCoeff]
    | succ n =>
      rw [← pow_one (X : PowerSeries (ZMod 3)), coeff_X_pow_mul', if_pos (by omega), Nat.add_sub_cancel]
      simp only [invP, coeff_mk, coeff_one, show n + 1 ≠ 0 by omega, ↓reduceIte, zero_add,
        Nat.choose_self, Nat.cast_one, mul_one, pow_succ]; ring
  | succ d ih =>
    have hstep : (1 + (X : PowerSeries (ZMod 3))) * invP (d + 1) = invP d := by
      ext n; rw [add_mul, one_mul, map_add]
      cases n with
      | zero => simp [invP, coeff_zero_eq_constantCoeff]
      | succ n =>
        rw [← pow_one (X : PowerSeries (ZMod 3)), coeff_X_pow_mul', if_pos (by omega), Nat.add_sub_cancel]
        simp only [invP, coeff_mk]
        have hch : Nat.choose (d + 1 + (n + 1)) (n + 1) =
            Nat.choose (d + (n + 1)) (n + 1) + Nat.choose (d + 1 + n) n := by
          rw [show d + 1 + (n + 1) = (d + 1 + n) + 1 by omega, Nat.choose_succ_succ,
            show d + 1 + n = d + (n + 1) by omega]; ring
        rw [hch]; push_cast; rw [pow_succ]; ring
    calc (1 + X) ^ (d + 2) * invP (d + 1)
        = (1 + X) ^ (d + 1) * ((1 + X) * invP (d + 1)) := by ring
      _ = 1 := by rw [hstep, ih]

private lemma part1 : ∀ n : ℕ, 1 ≤ n → ((2 * n - 1 : ℕ) : ℤ) ∣ A395833 n := by
  intro n hn
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => omega
    | 1 => simp [A395833]
    | r + 2 =>
      conv_rhs => unfold A395833
      rw [dvd_neg]
      refine Finset.dvd_sum fun k _ => dvd_mul_of_odd_sub (by omega) (by omega)
        (ih (k.1 + 1) (by omega) (by omega)) ?_
      have hC := dvd_mul_coeff_pow (Ring.inverse (mk fun j => if _ : j < r + 2 then A395833 j else 0))
        (e := (2 * (r + 2) - 1) * (k.1 + 1)) (m := r + 1 - k.1) (by omega)
      rw [show r + 2 - (k.1 + 1) = r + 1 - k.1 by omega]
      exact dvd_trans (by rw [Nat.cast_mul]; exact dvd_mul_right _ _) hC

private lemma part2 : ∀ n : ℕ, 2 ≤ n → (3 : ℤ) ∣ A395833 n := by
  intro n hn
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 | 1 => omega
    | r + 2 =>
      conv_rhs => unfold A395833
      rw [dvd_neg]
      set Atrunc : PowerSeries ℤ := mk fun j => if _ : j < r + 2 then A395833 j else 0
      set B : PowerSeries ℤ := Ring.inverse Atrunc
      change ((3 : ℕ) : ℤ) ∣ _
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast
      rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin (r + 1))]
      · simp only [Nat.zero_add, Nat.sub_zero, mul_one, A395833, Int.cast_one, one_mul]
        let φ := PowerSeries.map (Int.castRingHom (ZMod 3))
        have hA3 : φ Atrunc = 1 + (X : PowerSeries (ZMod 3)) := by
          ext j; rw [coeff_map, map_add, coeff_one, coeff_X]; simp only [Atrunc, coeff_mk]
          match j with
          | 0 => simp [A395833]
          | 1 => simp [A395833]
          | j + 2 =>
            simp only [show j + 2 ≠ 0 by omega, show j + 2 ≠ 1 by omega, ↓reduceIte, add_zero]
            split_ifs with hlt
            · exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mpr (ih (j + 2) hlt (by omega))
            · simp
        have hAB : (1 + (X : PowerSeries (ZMod 3))) * φ B = 1 := by
          have hu : IsUnit Atrunc := isUnit_iff_constantCoeff.mpr (by rw [← coeff_zero_eq_constantCoeff]; simp [Atrunc, A395833])
          simpa [map_mul, map_one, hA3] using congrArg φ (Ring.mul_inverse_cancel Atrunc hu)
        have hpow : φ (B ^ (2 * (r + 2) - 1)) = invP (2 * (r + 2) - 2) := by
          have h1 : (1 + (X : PowerSeries (ZMod 3))) ^ (2 * (r + 2) - 1) * φ (B ^ (2 * (r + 2) - 1)) = 1 := by
            rw [map_pow, ← mul_pow, hAB, one_pow]
          have h2 := one_add_X_pow_mul_invP (2 * (r + 2) - 2)
          rw [show 2 * (r + 2) - 2 + 1 = 2 * (r + 2) - 1 by omega] at h2
          calc φ (B ^ (2 * (r + 2) - 1))
              = (invP (2 * (r + 2) - 2) * (1 + X) ^ (2 * (r + 2) - 1)) * φ (B ^ (2 * (r + 2) - 1)) := by
                rw [mul_comm (invP _), h2, one_mul]
            _ = invP (2 * (r + 2) - 2) * ((1 + X) ^ (2 * (r + 2) - 1) * φ (B ^ (2 * (r + 2) - 1))) := by ring
            _ = invP (2 * (r + 2) - 2) := by rw [h1, mul_one]
        have hc := congrArg (coeff (r + 1)) hpow
        rw [coeff_map] at hc
        change (Int.castRingHom (ZMod 3)) (coeff (r + 1) (B ^ (2 * (r + 2) - 1))) = 0
        rw [hc]; simp only [invP, coeff_mk, show 2 * (r + 2) - 2 + (r + 1) = 3 * (r + 1) by omega]
        have h3 : 3 ∣ Nat.choose (3 * (r + 1)) (r + 1) := by
          have h := Nat.add_one_mul_choose_eq (3 * (r + 1) - 1) r
          rw [show 3 * (r + 1) - 1 + 1 = 3 * (r + 1) by omega] at h
          exact ⟨Nat.choose (3 * (r + 1) - 1) r, Nat.eq_of_mul_eq_mul_left (by omega : 0 < r + 1) (by linarith)⟩
        rw [(ZMod.natCast_eq_zero_iff _ 3).mpr h3, mul_zero]
      · intro k _ hk0
        have hne : k.1 ≠ 0 := fun h => hk0 (Fin.ext h)
        rw [(ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mpr (ih (k.1 + 1) (by omega) (by omega)), zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h

theorem OMA.solution : type_of% @OMA.S_oeis_a395833.main := ⟨part1, part2⟩
