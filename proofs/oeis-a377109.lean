import OMAStatements.S_oeis_a377109
import Mathlib.Tactic

open OMA.S_oeis_a377109 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a377109.main) := by
  intro h
  obtain ⟨k, hk, d, -, table⟩ := h 2 Nat.prime_two
  obtain ⟨j, hj⟩ := (d 1).1 (by decide)
  have e0 : k 0 = 1 := by
    have e := hj ▸ hk.monotone (Nat.zero_le j)
    have hd := (d (k 0)).2 ⟨0, rfl⟩
    interval_cases E : k 0 <;> simp_all [a, coords]
  obtain ⟨i, hi⟩ := (d 3).1 (by decide)
  have ip : 1 ≤ i := by
    by_contra! E
    have : i = 0 := by omega
    simp_all
  have e1 : k 1 = 3 := by
    have e := hi ▸ hk.monotone ip
    have e' := hk (Nat.zero_lt_one)
    have hd := (d (k 1)).2 ⟨1, rfl⟩
    interval_cases E : k 1 <;> simp_all [a, coords]
  obtain ⟨p, hp⟩ := (table [4] (by decide)).1
  simpa [gap, e0, e1, Nat.mod_one] using hp 0
