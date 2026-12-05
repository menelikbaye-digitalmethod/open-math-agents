import OMAStatements.S_oeis_a138511
import Mathlib

/-! `q + 1 ∈ S p q` via `k = 0`. If `p ^ 2 < q`, any `r ∈ S p q` with `k ≥ 1` has `r ≤ r ^ k ≤ p`,
so `q < r ^ (k + 1) ≤ p ^ 2`, impossible; hence the infimum is `q + 1`. Conversely if `q ≤ p ^ 2`
then `q < p ^ 2` as `q` is prime, so `p ∈ S p q` via `k = 1`, below `q + 1`. -/

open OMA.S_oeis_a138511 in
theorem OMA.solution : type_of% @OMA.S_oeis_a138511.main := by
  intro m
  constructor
  · rintro ⟨p, q, hp, hq, -, rfl, h⟩
    have := hp.two_le
    have s : q + 1 ∈ S p q := ⟨0, by rw [pow_zero]; omega, by simp⟩
    refine ⟨p, q, hp, hq, by nlinarith, rfl, le_antisymm (Nat.sInf_le s) (le_csInf ⟨_, s⟩ ?_)⟩
    rintro r ⟨k, a, b⟩
    by_contra c
    obtain _ | k := k
    · simp at b
      omega
    · have := (Nat.le_self_pow k.succ_ne_zero r).trans a
      nlinarith [Nat.mul_le_mul a this, pow_succ r (k + 1)]
  · rintro ⟨p, q, hp, hq, hl, rfl, h⟩
    refine ⟨p, q, hp, hq, hl.le, rfl, ?_⟩
    by_contra c
    have := hp.two_le
    have e : q ≠ p ^ 2 := fun e => by
      have := hq.eq_one_or_self_of_dvd p (e ▸ dvd_pow_self p two_ne_zero)
      omega
    have t : p ∈ S p q := ⟨1, by simp, by simpa using lt_of_le_of_ne (not_lt.1 c) e⟩
    have := Nat.sInf_le t
    omega
