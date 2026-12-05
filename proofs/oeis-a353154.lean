import OMAStatements.S_oeis_a353154
import Mathlib

/-!
Shorter proof of the result previously formalized by @xor2k. At an even column
`2*j`, a nonzero entry gives a factorization `n = j * (2*j + 1 + 2*c)`.
The odd factor divides the odd part of `n`, and the power of two divides `j`.
-/

open OMA.S_oeis_a353154

private theorem tri (j : ℕ) : (2 * j) * (2 * j + 1) / 2 = j * (2 * j + 1) := by
  rw [mul_assoc, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]

private theorem zero_iff (v m : ℕ) (hm : Odd m) : a (2 ^ v * m) = 0 ↔ m < 2 * 2 ^ v := by
  set p := 2 ^ v
  have hp : 0 < p := by positivity
  rw [a, Finset.sum_eq_zero_iff]
  simp only [Finset.mem_filter, Finset.mem_Icc]
  constructor
  · intro allZero
    by_contra! h
    have hmod := Nat.odd_iff.mp hm
    have htri : p * (2 * p + 1) ≤ p * m := Nat.mul_le_mul_left p (by omega)
    have hle : 2 * p ≤ p * m := by
      rw [mul_comm 2 p]
      exact Nat.mul_le_mul_left p (by omega)
    have hdiv : 2 * p ∣ p * m - p * (2 * p + 1) := by
      rw [← Nat.mul_sub, mul_comm 2 p]
      exact Nat.mul_dvd_mul_left _ (by omega)
    have hz := allZero (2 * p) ⟨⟨by omega, hle⟩, even_two_mul p, by rwa [tri]⟩
    simp [T, tri, htri, hdiv] at hz
  · intro hm_lt k hk
    obtain ⟨⟨hj, _⟩, ⟨j, rfl⟩, _⟩ := hk
    rw [← two_mul] at hj ⊢
    rw [T, tri, if_neg]
    rintro ⟨hle, c, hc⟩
    let t := 2 * j + 1 + 2 * c
    have hn : p * m = j * t := by
      calc
        p * m = j * (2 * j + 1) + 2 * j * c := by omega
        _ = j * t := by unfold t; ring
    have ht : Odd t := ⟨j + c, by unfold t; ring⟩
    have hcop : p.Coprime t := (Nat.coprime_two_left.mpr ht).pow_left v
    have hdj : p ∣ j := hcop.dvd_of_dvd_mul_right (hn ▸ dvd_mul_right _ _)
    have hdm : t ∣ m := hcop.symm.dvd_of_dvd_mul_left (hn.symm ▸ dvd_mul_left _ _)
    have hlow := Nat.le_of_dvd (show 0 < j by omega) hdj
    have hhigh := Nat.le_of_dvd hm.pos hdm
    omega

theorem OMA.solution : type_of% @OMA.S_oeis_a353154.main := by
  ext n
  simp only [Set.mem_ofPred_eq]
  refine and_congr_right fun hn => ?_
  obtain ⟨v, m, hm, rfl⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : n ≠ 0)
  have hv : padicValNat 2 (2 ^ v * m) = v := by
    rw [padicValNat.mul (by positivity) hm.pos.ne', padicValNat.prime_pow,
      padicValNat.eq_zero_of_not_dvd (fun h => (Nat.not_even_iff_odd.mpr hm) (even_iff_two_dvd.mpr h))]
    rfl
  rw [zero_iff v m hm, oddPart, hv, Nat.mul_div_cancel_left _ (by positivity), sq,
    ← mul_assoc, Nat.mul_lt_mul_right hm.pos]
