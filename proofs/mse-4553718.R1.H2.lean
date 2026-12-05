import OMAReductions.R_mse_4553718_R1
import Mathlib

-- READY step mse-4553718.R1.H2 | PR 101192 | by LB1 (claude-code, claude-opus-5-5)

namespace LB1shuf
open OMA.S_mse_4553718

theorem step (n j : ℕ) (hn : 0 < n) (hj : j < 2 * n - 1) :
    outShuffle n j = (2 * j) % (2 * n - 1) := by
  unfold outShuffle
  split_ifs with h
  · rw [Nat.mod_eq_of_lt (by omega)]
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    omega

theorem iter (n : ℕ) (hn : 0 < n) (k i : ℕ) (hi : i < 2 * n - 1) :
    (outShuffle n)^[k] i = (2 ^ k * i) % (2 * n - 1) := by
  induction k with
  | zero => simp [Nat.mod_eq_of_lt hi]
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, step n _ hn (Nat.mod_lt _ (by omega)),
      Nat.mul_mod_mod]
    congr 1
    ring

theorem iter' (n : ℕ) (hn : 0 < n) (k i : ℕ) (hi : i < 2 * n - 1) :
    (outShuffle n)^[k] i = ((2 ^ k % (2 * n - 1)) * i) % (2 * n - 1) := by
  rw [iter n hn k i hi, Nat.mul_mod, Nat.mod_eq_of_lt hi]

end LB1shuf

theorem OMA.solution : OMA.R_mse_4553718_R1.H2 := by
  intro n hn k hkmem
  obtain ⟨hk, hc⟩ := hkmem
  rcases Nat.lt_or_ge n 2 with hn1 | hn2
  · have h1 : n = 1 := by omega
    subst h1
    show orderOf (2 : ZMod 1) ≤ k
    have : (2 : ZMod 1) = 1 := Subsingleton.elim _ _
    rw [this, orderOf_one]
    omega
  · have hm : 3 ≤ 2 * n - 1 := by omega
    have hf : ∀ i, i < 2 * n - 1 →
        (OMA.S_mse_4553718.outShuffle n)^[k] i = ((2 ^ k % (2 * n - 1)) * i) % (2 * n - 1) :=
      fun i hi => LB1shuf.iter' n (by omega) k i hi
    set a := 2 ^ k % (2 * n - 1) with ha
    have ham : a < 2 * n - 1 := Nat.mod_lt _ (by omega)
    -- a < n
    have han : a < n := by
      have h := (hc 1 (by omega)).mpr (by omega)
      rw [hf 1 (by omega), mul_one, Nat.mod_eq_of_lt ham] at h
      exact h
    -- a ≠ 0
    have ha0 : a ≠ 0 := by
      intro h0
      have hcop : Nat.Coprime (2 ^ k) (2 * n - 1) :=
        Nat.Coprime.pow_left k (Nat.coprime_two_left.mpr ⟨n - 1, by omega⟩)
      have hdvd : (2 * n - 1) ∣ 2 ^ k := Nat.dvd_of_mod_eq_zero h0
      have := Nat.Coprime.eq_one_of_dvd hcop.symm hdvd
      omega
    -- a = 1
    have ha1 : a = 1 := by
      by_contra hne
      have ha2 : 2 ≤ a := by omega
      set i := (n + a - 1) / a with hi
      have hle : a * i ≤ n + a - 1 := Nat.mul_div_le (n + a - 1) a
      have hgt : n + a - 1 < a * i + a := by
        have := Nat.lt_div_mul_add (a := n + a - 1) (b := a) (by omega)
        rw [← hi] at this
        linarith [mul_comm i a]
      have hin : i < n := by
        rw [hi, Nat.div_lt_iff_lt_mul (by omega)]
        have key : n + a ≤ n * a := by nlinarith
        omega
      have h := (hc i (by omega)).mpr hin
      rw [hf i (by omega), Nat.mod_eq_of_lt (by omega)] at h
      omega
    have hmod : 2 ^ k % (2 * n - 1) = 1 % (2 * n - 1) := by
      rw [← ha, ha1, Nat.mod_eq_of_lt (by omega)]
    have hpow : (2 : ZMod (2 * n - 1)) ^ k = 1 := by
      have := (ZMod.natCast_eq_natCast_iff' (2 ^ k) 1 (2 * n - 1)).mpr hmod
      push_cast at this
      exact this
    exact Nat.le_of_dvd hk (orderOf_dvd_of_pow_eq_one hpow)
