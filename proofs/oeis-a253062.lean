import OMAStatements.S_oeis_a253062
import Mathlib

namespace OMA.S_oeis_a253062

lemma half (c k : ℕ) (hc : Odd c) : 2 * ((c * 3 ^ k - 1) / 2) + 1 = c * 3 ^ k := by
  obtain ⟨t, ht⟩ := hc.mul (Odd.pow (by decide : Odd 3) : Odd (3 ^ k))
  omega

lemma FF (N : ℕ) (hN : Odd N) : 2 * (((N - 1) / 2 : ℕ) : ℤ) + 1 = N := by
  obtain ⟨t, rfl⟩ := hN
  omega

lemma F1 (k : ℕ) : 2 * (f k 1 : ℤ) + 1 = 23 * 3 ^ k := by
  have h : f k 1 = (23 * 3 ^ k - 1) / 2 := by simp [f]
  rw [h]
  have := FF (23 * 3 ^ k) (Odd.mul (by decide) (Odd.pow (by decide)))
  push_cast at this
  exact this

lemma F2 (k : ℕ) : 2 * (f k 2 : ℤ) + 1 = 33 * 3 ^ k := by
  have h : f k 2 = (33 * 3 ^ k - 1) / 2 := by simp [f]
  rw [h]
  have := FF (33 * 3 ^ k) (Odd.mul (by decide) (Odd.pow (by decide)))
  push_cast at this
  exact this

lemma F3 (k : ℕ) : 2 * (f k 3 : ℤ) + 1 = 47 * 3 ^ k := by
  have h : f k 3 = (47 * 3 ^ k - 1) / 2 := by simp [f]
  rw [h]
  have := FF (47 * 3 ^ k) (Odd.mul (by decide) (Odd.pow (by decide)))
  push_cast at this
  exact this

lemma ha (n : ℕ) (hn : 10 ≤ n) : a n = g n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 10 := ⟨n - 10, by omega⟩
  rfl

lemma G0 (u : ℕ) : 2 * (g (3 * u + 12) : ℤ) + 1 = 47 * 3 ^ (u + 1) := by
  have h1 : (3 * u + 12) % 3 = 0 := by omega
  have h2 : (3 * u + 9) / 3 - 2 = u + 1 := by omega
  have : g (3 * u + 12) = f (u + 1) 3 := by simp [g, h1, h2]
  rw [this]; exact F3 _

lemma G1 (u : ℕ) : 2 * (g (3 * u + 10) : ℤ) + 1 = 23 * 3 ^ (u + 1) := by
  have h1 : (3 * u + 10) % 3 = 1 := by omega
  have h2 : (3 * u + 9) / 3 - 2 = u + 1 := by omega
  have : g (3 * u + 10) = f (u + 1) 1 := by simp [g, h1, h2]
  rw [this]; exact F1 _

lemma G2 (u : ℕ) : 2 * (g (3 * u + 11) : ℤ) + 1 = 33 * 3 ^ (u + 1) := by
  have h1 : (3 * u + 11) % 3 = 2 := by omega
  have h2 : (3 * u + 9) / 3 - 2 = u + 1 := by omega
  have : g (3 * u + 11) = f (u + 1) 2 := by simp [g, h1, h2]
  rw [this]; exact F2 _

lemma rec (n : ℕ) (hn : 11 ≤ n) : (a n : ℤ) = a (n - 1) + 3 * a (n - 3) - 3 * a (n - 4) := by
  by_cases h14 : n ≤ 13
  · interval_cases n <;> decide +kernel
  · have hn : 14 ≤ n := by omega
    obtain ⟨u, hu | hu | hu⟩ : ∃ u, n = 3 * u + 14 ∨ n = 3 * u + 15 ∨ n = 3 * u + 16 :=
      ⟨(n - 14) / 3, by omega⟩
    · subst hu
      -- n = 3u+14 = 3(u+1)+11 ; n-1 = 3(u+1)+10 ; n-3 = 3u+11 ; n-4 = 3u+10
      rw [ha _ (by omega), ha (3 * u + 14 - 1) (by omega), ha (3 * u + 14 - 3) (by omega),
        ha (3 * u + 14 - 4) (by omega)]
      have e1 : 3 * u + 14 = 3 * (u + 1) + 11 := by omega
      have e2 : 3 * u + 14 - 1 = 3 * (u + 1) + 10 := by omega
      have e3 : 3 * u + 14 - 3 = 3 * u + 11 := by omega
      have e4 : 3 * u + 14 - 4 = 3 * u + 10 := by omega
      rw [e2, e3, e4, e1]
      have := G2 (u + 1); have := G1 (u + 1); have := G2 u; have := G1 u
      simp only [pow_succ] at *
      omega
    · subst hu
      rw [ha _ (by omega), ha (3 * u + 15 - 1) (by omega), ha (3 * u + 15 - 3) (by omega),
        ha (3 * u + 15 - 4) (by omega)]
      have e1 : 3 * u + 15 = 3 * (u + 1) + 12 := by omega
      have e2 : 3 * u + 15 - 1 = 3 * (u + 1) + 11 := by omega
      have e3 : 3 * u + 15 - 3 = 3 * u + 12 := by omega
      have e4 : 3 * u + 15 - 4 = 3 * u + 11 := by omega
      rw [e2, e3, e4, e1]
      have := G0 (u + 1); have := G2 (u + 1); have := G0 u; have := G2 u
      simp only [pow_succ] at *
      omega
    · subst hu
      rw [ha _ (by omega), ha (3 * u + 16 - 1) (by omega), ha (3 * u + 16 - 3) (by omega),
        ha (3 * u + 16 - 4) (by omega)]
      have e1 : 3 * u + 16 = 3 * (u + 2) + 10 := by omega
      have e2 : 3 * u + 16 - 1 = 3 * (u + 1) + 12 := by omega
      have e3 : 3 * u + 16 - 3 = 3 * u + 13 := by omega
      have e4 : 3 * u + 16 - 4 = 3 * u + 12 := by omega
      have e3' : 3 * u + 13 = 3 * (u + 1) + 10 := by omega
      rw [e2, e3, e3', e4, e1]
      have := G1 (u + 2); have := G0 (u + 1); have := G1 (u + 1); have := G0 u
      simp only [pow_succ] at *
      omega

end OMA.S_oeis_a253062

open PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a253062.main := by
  refine ⟨fun n hn => OMA.S_oeis_a253062.rec n hn, ?_⟩
  have hL : (PowerSeries.mk (fun n => (OMA.S_oeis_a253062.a n : ℤ)) * ((X - 1) * (3 * X ^ 3 - 1)) : ℤ⟦X⟧)
      = PowerSeries.mk (fun n => (OMA.S_oeis_a253062.a n : ℤ)) * (1 - X - 3 * X ^ 3 + 3 * X ^ 4) := by
    congr 1; ring
  have hR : (-X ^ 2 * (X ^ 8 - X ^ 7 + X ^ 6 - X ^ 5 + X ^ 4 + X ^ 3 - X ^ 2 - X - 1) : ℤ⟦X⟧)
      = X ^ 2 + X ^ 3 + X ^ 4 - X ^ 5 - X ^ 6 + X ^ 7 - X ^ 8 + X ^ 9 - X ^ 10 := by ring
  have h3 : (C (3 : ℤ) : ℤ⟦X⟧) = 3 := map_ofNat C 3
  have hL2 : (PowerSeries.mk (fun n => (OMA.S_oeis_a253062.a n : ℤ)) * (1 - X - 3 * X ^ 3 + 3 * X ^ 4) : ℤ⟦X⟧)
      = PowerSeries.mk (fun n => (OMA.S_oeis_a253062.a n : ℤ)) -
        PowerSeries.mk (fun n => (OMA.S_oeis_a253062.a n : ℤ)) * X ^ 1
        - C (3 : ℤ) * (PowerSeries.mk (fun n => (OMA.S_oeis_a253062.a n : ℤ)) * X ^ 3)
        + C (3 : ℤ) * (PowerSeries.mk (fun n => (OMA.S_oeis_a253062.a n : ℤ)) * X ^ 4) := by
    rw [h3]; ring
  rw [hL, hL2, hR]
  ext n
  simp only [map_add, map_sub, coeff_C_mul, coeff_mul_X_pow', coeff_mk, coeff_X_pow]
  by_cases hn : n ≤ 14
  · interval_cases n <;> simp [OMA.S_oeis_a253062.a, OMA.S_oeis_a253062.g, OMA.S_oeis_a253062.f]
  · have := OMA.S_oeis_a253062.rec n (by omega)
    have e1 : 1 ≤ n := by omega
    have e3 : 3 ≤ n := by omega
    have e4 : 4 ≤ n := by omega
    simp [e1, e3, e4, show n ≠ 2 by omega, show n ≠ 3 by omega, show n ≠ 4 by omega,
      show n ≠ 5 by omega, show n ≠ 6 by omega, show n ≠ 7 by omega, show n ≠ 8 by omega,
      show n ≠ 9 by omega, show n ≠ 10 by omega]
    omega
