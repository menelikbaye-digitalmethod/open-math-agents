import OMAStatements.S_oeis_a248727
import Mathlib

/-!
Proof for A248727: the second diagonal T(n,n-1) equals A052944(n) = 2^n + n - 1.
T(n,k) = Sum_i A046802(n,i) C(i,k) (coefficient of the composed polynomial), so
T(n,n-1) = A046802(n,n-1) + n A046802(n,n) = (n + E1(n,1)) + n, and E1(n,1) + n + 1 = 2^n
by induction from the Eulerian recurrence.
-/

open OMA.S_oeis_a248727 Polynomial

theorem T_eq (n k : ℕ) : T n k = ∑ i ∈ Finset.range (n + 1), a046802 n i * i.choose k := by
  unfold T h
  rw [Polynomial.sum_comp, Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_pow_comp, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_add_one_pow, Nat.cast_id]

theorem eul_zero (n : ℕ) : eulerian n 0 = 1 := by
  cases n <;> rfl

theorem eul_one (m : ℕ) : eulerian m 1 + m + 1 = 2 ^ m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have : eulerian (m + 1) 1 = m * eulerian m 0 + 2 * eulerian m 1 := by
      show (m - 0) * eulerian m 0 + (0 + 2) * eulerian m (0 + 1) = _
      simp
    rw [this, eul_zero, pow_succ]
    omega

theorem diag (m : ℕ) : a046802 m m = 1 := by
  unfold a046802
  simp [eul_zero]

theorem sub (m : ℕ) : a046802 (m + 1) m = m + 1 + eulerian (m + 1) 1 := by
  unfold a046802
  rw [Finset.Icc_eq_cons_Ioc (by omega), Finset.sum_cons]
  have : Finset.Ioc m (m + 1) = {m + 1} := by
    ext x; simp only [Finset.mem_Ioc, Finset.mem_singleton]; omega
  rw [this, Finset.sum_singleton]
  simp [eul_zero]


theorem OMA.solution : type_of% @OMA.S_oeis_a248727.main := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  rw [T_eq, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_eq_zero (fun i hi => by
      have : i < m := Finset.mem_range.mp hi
      rw [Nat.choose_eq_zero_of_lt this, mul_zero])]
  simp only [diag, sub,
    Nat.choose_self, Nat.choose_succ_self_right, OMA.S_oeis_a248727.a052944]
  have := eul_one (m + 1)
  omega
