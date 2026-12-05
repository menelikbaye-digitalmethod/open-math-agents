import OMAStatements.S_oeis_a267851
import Mathlib

namespace A267851Aux

open OMA.S_oeis_a267851 in
lemma rule_iff (l c r : Bool) : rule l c r = true ↔ ¬(¬l ∧ r ∨ l ∧ ¬c ∧ ¬r) := by
  cases l <;> cases c <;> cases r <;> decide

open OMA.S_oeis_a267851 in
lemma sgen (t : ℕ) : ∀ i : ℤ, row (t + 2) i = true ↔ ¬(i = t + 2) := by
  induction t with
  | zero =>
    intro i
    simp only [row, rule_iff]
    simp
    omega
  | succ t ih =>
    intro i
    rw [row, rule_iff]
    simp only [ih]
    push_cast
    omega

lemma geom2 (m : ℕ) : ∑ e ∈ Finset.range m, (2 : ℤ) ^ e = 2 ^ m - 1 := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ih]; ring

open OMA.S_oeis_a267851 in
lemma a_cl (n : ℕ) (hn : 2 ≤ n) : ((a n : ℕ) : ℤ) = 2 ^ (2 * n + 1) - 2 := by
  obtain ⟨t, rfl⟩ : ∃ t, n = t + 2 := ⟨n - 2, by omega⟩
  unfold a
  push_cast
  have h := sgen t
  have val : ∀ e : ℕ, (if row (t + 2) ((t : ℤ) + 2 - e) = true then (2 : ℤ) ^ e else 0) =
      2 ^ e - (if e = 0 then (1 : ℤ) else 0) := by
    intro e
    simp only [h]
    split_ifs <;> first | omega | (exfalso; omega) | simp_all
  simp only [val, Finset.sum_sub_distrib, geom2]
  simp
  ring

open PowerSeries in
lemma coeff_term (f : ℕ → ℤ) (c : ℤ) (k n : ℕ) :
    coeff n (mk f * (C c * X ^ k)) = if k ≤ n then c * f (n - k) else 0 := by
  rw [← mul_assoc, mul_comm (mk f) (C c), mul_assoc, coeff_C_mul, coeff_mul_X_pow']
  split_ifs <;> simp [coeff_mk]

end A267851Aux

set_option maxHeartbeats 1600000 in
open OMA.S_oeis_a267851 A267851Aux in
theorem OMA.solution : type_of% @OMA.S_oeis_a267851.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
    simp only [show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega]
    rw [a_cl (m + 4) (by omega), a_cl (m + 3) (by omega), a_cl (m + 2) (by omega)]
    ring
  · have hD : ((1 - PowerSeries.X) * (1 - 4 * PowerSeries.X) : PowerSeries ℤ) =
        PowerSeries.C 1 * PowerSeries.X ^ 0 + PowerSeries.C (-5) * PowerSeries.X ^ 1 + PowerSeries.C 4 * PowerSeries.X ^ 2 := by
      simp only [map_one, map_ofNat, map_neg]; ring
    have hN : (1 - 3 * PowerSeries.X + 24 * PowerSeries.X ^ 2 - 16 * PowerSeries.X ^ 3 : PowerSeries ℤ) =
        PowerSeries.C 1 * PowerSeries.X ^ 0 + PowerSeries.C (-3) * PowerSeries.X ^ 1 + PowerSeries.C 24 * PowerSeries.X ^ 2 + PowerSeries.C (-16) * PowerSeries.X ^ 3 := by
      simp only [map_one, map_ofNat, map_neg]; ring
    rw [hD, hN]
    ext n
    simp only [mul_add, map_add, coeff_term, PowerSeries.coeff_C_mul_X_pow]
    have a0 : a 0 = 1 := by decide
    have a1 : a 1 = 2 := by decide
    have a2 := a_cl 2 (by norm_num)
    have a3 := a_cl 3 (by norm_num)
    norm_num at a2 a3
    rcases n with _ | _ | _ | _ | n
    · simp [a0]
    · simp [a0, a1]
    · simp [a0, a1, a2]
    · simp [a1, a2, a3]
    · have f0 := a_cl (n + 4) (by omega)
      have f1 := a_cl (n + 3) (by omega)
      have f2 := a_cl (n + 2) (by omega)
      simp [f0, f1, f2]
      ring
  · intro n hn
    have h := a_cl n hn
    have h1 := Nat.one_le_pow n 4 (by norm_num)
    unfold A002446
    rw [pow_succ, pow_mul] at h ⊢
    norm_num at h ⊢
    exact ⟨by zify [h1]; linarith, by omega⟩
