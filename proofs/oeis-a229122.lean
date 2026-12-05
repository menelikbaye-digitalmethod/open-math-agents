import OMAStatements.S_oeis_a229122
import Mathlib

/-!
Unboundedness, by a backward chain. Every odd `y` with `3 ∤ y` has predecessors
`x_i = g^i(x_0)` with `g(x) = 4x + 1` and `3 x_0 + 1 = 2^e y`: always `3 x_i + 1 = 2^(e+2i) y`, so
`f(x_i) = y`; appending `01` in binary raises the digit sum by one, and `x_{i+1} ≡ x_i + 1 (mod 3)`.
With `s` the digit sum of `x_0`, one of `i = s % 2` and `i = s % 2 + 2` gives an evil `x_i` with
`3 ∤ x_i`. Starting from the odious number `1`, this gives odd `m` with `f^K(m) = 1` and `f^j(m)`
evil for all `j < K`, for every `K`.
-/

namespace OMA.A229122Proof

open OMA.S_oeis_a229122

theorem dsum_g (x : ℕ) : (Nat.digits 2 (4 * x + 1)).sum = (Nat.digits 2 x).sum + 1 := by
  rcases x.eq_zero_or_pos with rfl | hx
  · simp
  rw [show 4 * x + 1 = 1 + 2 * (0 + 2 * x) by ring, Nat.digits_add 2 one_lt_two _ _ one_lt_two
    (by simp), Nat.digits_add 2 one_lt_two _ _ two_pos (Or.inr hx.ne')]
  simp [add_comm]

theorem pred (y : ℕ) (hy : Odd y) (h3 : y % 3 ≠ 0) :
    ∃ x, Odd x ∧ x % 3 ≠ 0 ∧ ¬ Odd (Nat.digits 2 x).sum ∧ f x = y := by
  obtain ⟨x0, e0, he0, hx0⟩ : ∃ x0 e0, 1 ≤ e0 ∧ 3 * x0 + 1 = 2 ^ e0 * y := by
    rcases (by omega : y % 3 = 1 ∨ y % 3 = 2) with h | h
    · exact ⟨(4 * y - 1) / 3, 2, by norm_num, by norm_num; omega⟩
    · exact ⟨(2 * y - 1) / 3, 1, le_rfl, by norm_num; omega⟩
  have key : ∀ i, 3 * ((4 * · + 1)^[i] x0) + 1 = 2 ^ (e0 + 2 * i) * y ∧
      (Nat.digits 2 ((4 * · + 1)^[i] x0)).sum = (Nat.digits 2 x0).sum + i ∧
      (4 * · + 1)^[i] x0 % 3 = (x0 + i) % 3 := by
    intro i
    induction i with
    | zero => simpa using hx0
    | succ i ih =>
      simp only [Function.iterate_succ_apply']
      rw [dsum_g, show e0 + 2 * (i + 1) = e0 + 2 * i + 2 by ring, pow_add]
      exact ⟨by linarith [ih.1], by linarith [ih.2.1], by omega⟩
  obtain ⟨i, hi1, hi2⟩ : ∃ i, ¬ Odd ((Nat.digits 2 x0).sum + i) ∧ (x0 + i) % 3 ≠ 0 := by
    simp only [Nat.not_odd_iff_even, Nat.even_iff]
    by_cases h : (x0 + (Nat.digits 2 x0).sum % 2) % 3 = 0
    exacts [⟨(Nat.digits 2 x0).sum % 2 + 2, by omega, by omega⟩,
      ⟨(Nat.digits 2 x0).sum % 2, by omega, by omega⟩]
  obtain ⟨k1, k2, k3⟩ := key i
  refine ⟨(4 * · + 1)^[i] x0, Nat.odd_iff.2 ?_, by omega, by rwa [k2], ?_⟩
  · have : 2 ∣ 2 ^ (e0 + 2 * i) * y := Dvd.dvd.mul_right (dvd_pow_self 2 (by omega)) y
    omega
  · rw [f, oddPart, k1, Nat.factorization_mul (by positivity) hy.pos.ne', Finsupp.add_apply,
      Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
      Nat.factorization_eq_zero_of_not_dvd hy.not_two_dvd_nat, add_zero,
      Nat.mul_div_cancel_left _ (by positivity)]

theorem chain (K : ℕ) : ∃ m, Odd m ∧ m % 3 ≠ 0 ∧ f^[K] m = 1 ∧
    ∀ j < K, ¬ Odd (Nat.digits 2 (f^[j] m)).sum := by
  induction K with
  | zero => exact ⟨1, odd_one, by norm_num, rfl, by simp⟩
  | succ K ih =>
    obtain ⟨m, hmo, hm3, hmK, hmj⟩ := ih
    obtain ⟨x, hxo, hx3, hxe, hfx⟩ := pred m hmo hm3
    refine ⟨x, hxo, hx3, by rw [Function.iterate_succ_apply, hfx, hmK], fun j hj => ?_⟩
    rcases j with _ | j
    · simpa using hxe
    · rw [Function.iterate_succ_apply, hfx]
      exact hmj j (by omega)

end OMA.A229122Proof

open OMA.S_oeis_a229122 OMA.A229122Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a229122.main := by
  intro M
  obtain ⟨m, ⟨t, rfl⟩, -, hmK, hmj⟩ := chain (M + 1)
  refine ⟨t + 1, M + 1, by omega, by omega, ?_, fun j _ hj => ?_⟩ <;>
    rw [show 2 * (t + 1) - 1 = 2 * t + 1 by omega]
  · rw [hmK]
    norm_num [IsOdious]
  · exact hmj j hj
