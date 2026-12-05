import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H2_R3
import Mathlib

-- Step Erdos1052.erdos_1052.R2.H2.R3.H1.R2.H2.R3.H1:
-- hypothesis H1 of reduction Erdos1052.erdos_1052.R2.H2.R3.H1.R2.H2.R3.
-- Credit: @weed1231

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H2_R3.H1 := by
  intro q hq hmer
  let e := (1 + q).factorization 2
  have hpow : 2 ^ e = 1 + q := by
    have h := Nat.ordProj_mul_ordCompl_eq_self (1 + q) 2
    rw [hmer, mul_one] at h
    exact h
  have hform : q = mersenne e := by
    unfold mersenne
    omega
  have he : e.Prime := Nat.Prime.of_mersenne (hform ▸ hq)
  haveI : Fact e.Prime := ⟨he⟩
  apply orderOf_eq_prime_iff.mpr
  constructor
  · have hcast := congrArg (fun n : ℕ => (n : ZMod q)) hpow
    simpa using hcast
  · intro htwo
    have hone : ((1 : ℕ) : ZMod q) = 0 := by linear_combination htwo
    exact hq.not_dvd_one ((ZMod.natCast_eq_zero_iff 1 q).mp hone)
