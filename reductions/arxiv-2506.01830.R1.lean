import OMAStatements.S_arxiv_2506_01830
import Mathlib

-- Reduction arxiv-2506.01830.R1: the divisor-sum Collatz map R (sigma on odd numbers,
-- halving on even ones) reaches 1 from every positive integer, provided the odd-part map
-- T(m) = odd part of sigma(m) (OEIS A161942) reaches 1 from every odd m.
-- From any n > 0, R halves down to the odd part of n; from an odd m, one sigma step followed by
-- halving lands exactly on T(m). So the R-orbit runs through all T-iterates of the odd part of
-- n (main, proved below). The remaining core is split by whether the odd start is a square
-- (sigma of an odd square is odd, so T then equals sigma; otherwise sigma is even):
--   H1: the T-orbit of every odd square reaches 1,
--   H2: the T-orbit of every odd non-square reaches 1.

namespace OMA.R_arxiv_2506_01830_R1

open OMA.S_arxiv_2506_01830

/-- From every odd square, iterating `m ↦ ordCompl[2] (sigma m)` reaches `1`. -/
def H1 : Prop := ∀ m : ℕ, Odd m → IsSquare m →
  ∃ k : ℕ, (fun x : ℕ => ordCompl[2] (ArithmeticFunction.sigma 1 x))^[k] m = 1

/-- From every odd non-square, iterating `m ↦ ordCompl[2] (sigma m)` reaches `1`. -/
def H2 : Prop := ∀ m : ℕ, Odd m → ¬ IsSquare m →
  ∃ k : ℕ, (fun x : ℕ => ordCompl[2] (ArithmeticFunction.sigma 1 x))^[k] m = 1

lemma R_of_odd {n : ℕ} (h : n % 2 = 1) : R n = ArithmeticFunction.sigma 1 n := by
  simp [R, h]

lemma R_of_even {n : ℕ} (h : n % 2 = 0) : R n = n / 2 := by
  simp [R, h]

lemma ordCompl_odd {n : ℕ} (hn : n ≠ 0) : ordCompl[2] n % 2 = 1 := by
  have := Nat.not_dvd_ordCompl Nat.prime_two hn
  omega

/-- From any `n > 0`, halving reaches the odd part of `n`. -/
lemma reach_ordCompl : ∀ n : ℕ, 0 < n → ∃ j : ℕ, R^[j] n = ordCompl[2] n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    rcases Nat.mod_two_eq_zero_or_one n with h | h
    · obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m := ⟨n / 2, by omega⟩
      have hm : 0 < m := by omega
      obtain ⟨j, hj⟩ := ih m (by omega) hm
      refine ⟨j + 1, ?_⟩
      rw [Function.iterate_succ_apply, R_of_even h, Nat.mul_div_cancel_left _ (by norm_num), hj]
      have := Nat.ordCompl_self_pow_mul m 1 Nat.prime_two
      rw [pow_one] at this
      exact this.symm
    · refine ⟨0, ?_⟩
      have hnd : ¬ 2 ∣ n := by omega
      simp [(Nat.ordCompl_eq_self_iff_zero_or_not_dvd n Nat.prime_two).mpr (Or.inr hnd)]

/-- Every iterate of the odd-part map from an odd number is odd. -/
lemma iter_odd (m : ℕ) (hm : m % 2 = 1) : ∀ k : ℕ,
    (fun x : ℕ => ordCompl[2] (ArithmeticFunction.sigma 1 x))^[k] m % 2 = 1 := by
  intro k
  induction k with
  | zero => simpa using hm
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    refine ordCompl_odd ?_
    exact (ArithmeticFunction.sigma_pos_iff.mpr (by omega)).ne'

/-- From an odd `m`, the `R`-orbit passes through every iterate of the odd-part map. -/
lemma reach_iterate (m : ℕ) (hm : m % 2 = 1) : ∀ k : ℕ, ∃ J : ℕ,
    R^[J] m = (fun x : ℕ => ordCompl[2] (ArithmeticFunction.sigma 1 x))^[k] m := by
  intro k
  induction k with
  | zero => exact ⟨0, rfl⟩
  | succ k ih =>
    obtain ⟨J, hJ⟩ := ih
    have hxodd := iter_odd m hm k
    have hspos : 0 < ArithmeticFunction.sigma 1
        ((fun x : ℕ => ordCompl[2] (ArithmeticFunction.sigma 1 x))^[k] m) :=
      ArithmeticFunction.sigma_pos_iff.mpr (by omega)
    obtain ⟨j, hj⟩ := reach_ordCompl _ hspos
    refine ⟨j + (1 + J), ?_⟩
    rw [Function.iterate_add_apply, Function.iterate_add_apply, hJ, Function.iterate_one,
      R_of_odd hxodd, hj, Function.iterate_succ_apply']

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2506_01830.main := by
  intro h1 h2 n hn
  obtain ⟨j0, hj0⟩ := reach_ordCompl n hn
  have hodd : ordCompl[2] n % 2 = 1 := ordCompl_odd hn.ne'
  have hOdd : Odd (ordCompl[2] n) := Nat.odd_iff.mpr hodd
  obtain ⟨k, hk⟩ : ∃ k : ℕ,
      (fun x : ℕ => ordCompl[2] (ArithmeticFunction.sigma 1 x))^[k] (ordCompl[2] n) = 1 := by
    by_cases hsq : IsSquare (ordCompl[2] n)
    · exact h1 _ hOdd hsq
    · exact h2 _ hOdd hsq
  obtain ⟨J, hJ⟩ := reach_iterate _ hodd k
  exact ⟨J + j0, by rw [Function.iterate_add_apply, hj0, hJ, hk]⟩

end OMA.R_arxiv_2506_01830_R1
