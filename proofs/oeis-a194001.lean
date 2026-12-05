import OMAStatements.S_oeis_a194001
import Mathlib

/-!
Proof of the A194001 factorization: the row entry h[m][t] equals Sum_{s=1..m-t} F(s) F(s+t+1),
which has a closed product form by induction; then compare the two sides in pairs of terms.
-/

namespace OMA.P_oeis_a194001

open Finset OMA.S_oeis_a194001

/-- Sum_{s=1..M} F(s) F(s+t+1), shifted to start at 0. -/
def G (M t : ℕ) : ℕ := ∑ s ∈ range M, Nat.fib (s + 1) * Nat.fib (s + t + 2)

theorem G_spec (t M : ℕ) : (Even M → G M t = Nat.fib (M + t + 2) * Nat.fib M) ∧
    (Odd M → G M t = Nat.fib (M + t + 1) * Nat.fib (M + 1)) := by
  induction M with
  | zero => simp [G]
  | succ M ih =>
    have hs : G (M + 1) t = G M t + Nat.fib (M + 1) * Nat.fib (M + t + 2) := by
      simp [G, sum_range_succ]
    constructor
    · intro he
      rw [hs, ih.2 (by grind), show M + 1 + t + 2 = M + t + 1 + 2 by omega,
        Nat.fib_add_two (n := M + t + 1)]
      ring
    · intro ho
      rw [hs, ih.1 (by grind), show M + 1 + t + 1 = M + t + 2 by omega,
        Nat.fib_add_two (n := M)]
      ring

theorem h_reflect (m t : ℕ) : h m t = ∑ j ∈ range m, Nat.fib (j + 2) * p1 j t := by
  unfold h
  rw [← sum_range_reflect]
  refine sum_congr rfl fun j hj => ?_
  have hj' := mem_range.mp hj
  rw [show m - 1 - (m - 1 - j) = j by omega, p1, if_pos (by omega),
    show m - (m - 1 - j) + 1 = j + 2 by omega]

theorem h_eq (t M : ℕ) : h (t + M) t = G M t := by
  rw [h_reflect, sum_range_add, G]
  have hz : ∑ j ∈ range t, Nat.fib (j + 2) * p1 j t = 0 :=
    sum_eq_zero fun j hj => by simp [p1, (mem_range.mp hj).not_ge]
  rw [hz, zero_add]
  exact sum_congr rfl fun j _ => by simp [p1, add_comm, mul_comm]

theorem sum_pairs {R : Type*} [AddCommMonoid R] (f : ℕ → R) (N : ℕ) :
    ∑ j ∈ range (2 * N), f j = ∑ i ∈ range N, (f (2 * i) + f (2 * i + 1)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [show 2 * (N + 1) = 2 * N + 1 + 1 by omega,
      sum_range_succ, sum_range_succ, ih, sum_range_succ, add_assoc]

end OMA.P_oeis_a194001

open OMA.P_oeis_a194001 Finset OMA.S_oeis_a194001 in
theorem OMA.solution : type_of% @OMA.S_oeis_a194001.main := by
  rintro n ⟨q, rfl⟩
  rw [show (2 * q + 1 + 1) / 2 = q + 1 by omega, r, ← sum_range_reflect,
    show 2 * q + 1 + 1 = 2 * (q + 1) by omega, sum_pairs, mul_sum]
  refine sum_congr rfl fun i hi => ?_
  have hi' := mem_range.mp hi
  set m := 2 * (q + 1) with hm
  have odd := (G_spec (m - 1 - 2 * i) (2 * i + 1)).2 ⟨i, rfl⟩
  have even := (G_spec (m - 1 - (2 * i + 1)) (2 * i + 2)).1 ⟨i + 1, by omega⟩
  rw [← h_eq] at odd even
  have b1 : h m (m - 1 - 2 * i) = Nat.fib (2 * q + 1 + 2) * Nat.fib (2 * i + 2) := by
    convert odd using 3 <;> omega
  have b2 : h m (m - 1 - (2 * i + 1)) = Nat.fib (2 * q + 1 + 3) * Nat.fib (2 * i + 2) := by
    convert even using 3 <;> omega
  have reflect (k : ℕ) (hk : k < m) : m - 1 - (m - 1 - k) = k := by omega
  rw [b1, b2, reflect (2 * i) (by omega), reflect (2 * i + 1) (by omega)]
  push_cast
  simp only [Polynomial.C_mul]
  ring
