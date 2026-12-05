import OMAStatements.S_mo_449981
import Mathlib

open OMA.S_mo_449981 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_mo_449981.main := by
  have L (K) (hK : 0 < K) (A : PowerSeries ℕ) c : coeff ((c + 1) * K - 1) (A * geometric K) =
      ∑ j ∈ Finset.range (c + 1), coeff ((j + 1) * K - 1) A := by
    have g : geometric K = 1 + geometric K * X ^ K := by
      ext d
      simp [geometric, coeff_mul_X_pow', coeff_one]
      split_ifs with a <;> simp_all
      · exact absurd (Nat.le_of_dvd (by omega) a) (by omega)
      · exact a ⟨1, by omega⟩
    induction c with
    | zero => rw [g]; simp [mul_add, ← mul_assoc, coeff_mul_X_pow']; omega
    | succ c ih =>
      rw [Finset.sum_range_succ, ← ih]
      nth_rw 1 [g]
      simp [add_mul, mul_add, ← mul_assoc, coeff_mul_X_pow']
      rw [if_pos (by omega), add_comm, show c * K + K + K - 1 - K = c * K + K - 1 by omega]
  intro m n hm
  suffices ∀ n q, R m n q = coeff ((q + 1) * m ^ (n + 1) - 1) (series m n) by simpa using this n 0
  intro n
  induction n with
  | zero => simp [R, series, geometric]
  | succ n ih =>
    intro q
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_one.2 (Nat.mul_pos hm q.add_one_pos)
    rw [R, series, hk, Finset.sum_congr rfl fun j _ => ih j, ← L _ (by positivity), ← hk]
    ring_nf
