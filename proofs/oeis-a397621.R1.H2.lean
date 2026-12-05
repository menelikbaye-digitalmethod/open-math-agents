import OMAReductions.R_oeis_a397621_R1
import Mathlib.Algebra.CharP.Lemmas

open Polynomial

theorem OMA.solution : OMA.R_oeis_a397621_R1.H2 := by
  intro n hn m hm
  obtain ⟨Q, hQ0, hQdeg, hQ⟩ := hm
  let M : ℕ := 2 ^ n.log2
  have hM : M ≤ n := Nat.log2_self_le hn.ne'
  rw [pow_succ]
  change M * 2 - n ≤ m
  by_contra! hsmall
  let r := n - M
  have hnr : n = M + r := by dsimp [r]; omega
  let B : (ZMod 2)[X] := 1 + X
  let P := Q * B ^ r
  have hBdeg : B.natDegree ≤ 1 := (natDegree_add_le _ _).trans (by simp)
  have hPdeg : P.natDegree < M := by
    have hdeg : P.natDegree ≤ m + r := by
      have hBpow : (B ^ r).natDegree ≤ r := by
        simpa only [Nat.mul_one] using natDegree_pow_le_of_le r hBdeg
      exact natDegree_mul_le.trans (Nat.add_le_add hQdeg hBpow)
    omega
  have hB0 (s : ℕ) : (B ^ s).coeff 0 = 1 := by
    induction s with
    | zero => simp
    | succ s ih => simp [pow_succ, mul_coeff_zero, ih, B]
  have hP0 : P.coeff 0 = 1 := by simp [P, mul_coeff_zero, hQ0, hB0]
  have hpow : B ^ M = 1 + X ^ M := by
    let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    simpa only [one_pow] using add_pow_char_pow (1 : (ZMod 2)[X]) X 2 n.log2
  have hprod : Q * B ^ n = P + X ^ M * P := by
    calc
      Q * B ^ n = B ^ M * P := by rw [hnr, pow_add]; dsimp only [P]; ac_rfl
      _ = _ := by rw [hpow, add_mul, one_mul]
  have hzero : (Q * B ^ n).coeff M = 0 := hQ M (by omega) hM
  have hshift : (X ^ M * P).coeff M = 1 := by
    simpa using (coeff_X_pow_mul P M 0).trans hP0
  rw [hprod, coeff_add, coeff_eq_zero_of_natDegree_lt hPdeg, hshift, zero_add] at hzero
  exact one_ne_zero hzero
