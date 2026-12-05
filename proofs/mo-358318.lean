import OMAStatements.S_mo_358318
import Mathlib

open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_358318.main := by
  intro n hn hpow A _ _ H hmul htrunc ev hev sq hsq dual hd hadj hPD
  apply hPD _ (hd _)
  intro x hx
  have hp : ∀ m : ℕ, x ^ (m+1) ∈ H (m+1) := by
    intro m
    induction m with
    | zero => simpa using hx
    | succ m ih => rw [pow_succ]; exact hmul _ _ _ _ ih hx
  have hp' : ∀ m : ℕ, 0 < m → x ^ m ∈ H m := by
    intro m hm
    cases m with
    | zero => omega
    | succ m => exact hp m
  have htwo : (2 : A) = 0 := by
    rw [← map_ofNat (algebraMap (ZMod 2) A) 2, show (2 : ZMod 2) = 0 by decide, map_zero]
  have hadd (a : A) : a + a = 0 := by rw [← two_mul, htwo, zero_mul]
  have hf : ∀ k : ℕ, sq (x ^ (2 ^ k)) = x ^ (2 ^ k) + x ^ (2 ^ (k+1)) := by
    intro k
    induction k with
    | zero => simpa using hsq x hx
    | succ k ih =>
      rw [show (2 ^ (k+1) : ℕ) = 2 ^ k * 2 by rw [pow_succ], pow_mul, map_pow, ih]
      rw [add_sq, htwo, zero_mul, zero_mul, add_zero, ← pow_mul, ← pow_mul, ← pow_succ, ← pow_succ]
  have ht : ∀ m : ℕ, sq (∑ k ∈ Finset.range m, x ^ (2 ^ k)) = x + x ^ (2 ^ m) := by
    intro m
    induction m with
    | zero => simp [hadd]
    | succ m ih =>
      rw [Finset.sum_range_succ, map_add, ih, hf, ← add_assoc, add_assoc x, hadd, add_zero]
  have hlarge : n < 2 ^ n := by exact Nat.lt_two_pow_self
  have hz : x ^ (2 ^ n) = 0 := by
    have h := hp' (2 ^ n) (by positivity)
    rwa [htrunc _ hlarge, Submodule.mem_bot] at h
  have hpre : sq (∑ k ∈ Finset.range n, x ^ (2 ^ k)) = x := by rw [ht, hz, add_zero]
  have hzero : ev (∑ k ∈ Finset.range n, x ^ (2 ^ k)) = 0 := by
    rw [map_sum]
    apply Finset.sum_eq_zero
    intro k hk
    exact hev _ _ (Ne.symm (hpow k)) (hp' _ (by positivity))
  have h := hadj (∑ k ∈ Finset.range n, x ^ (2 ^ k))
  rw [hpre, hzero, map_sum] at h
  rw [← h]
  symm
  apply Finset.sum_eq_single (n - 1)
  · intro i hi hne
    apply hev (i+1) _ (by omega)
    exact hmul _ _ _ _ (hd i) hx
  · intro hnot
    exfalso
    apply hnot
    simp only [Finset.mem_range]
    omega
