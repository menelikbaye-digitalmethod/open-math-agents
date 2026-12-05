import OMAStatements.S_oeis_a352425
import Mathlib

open OMA.S_oeis_a352425 Finset

namespace P352425

theorem rs (l m : ℕ) : runSum l (2 * m + 1) = (2 * m + 1) * (l + m) := by
  induction m with
  | zero => simp [runSum]
  | succ m ih =>
    rw [runSum, show 2 * (m + 1) + 1 = 2 * m + 1 + 1 + 1 by ring, sum_range_succ,
      sum_range_succ, ← runSum, ih]
    ring

theorem tr_iff (n d : ℕ) : d ≤ triangularRoot n ↔ d * (d + 1) ≤ 2 * n :=
  ⟨fun h => (Nat.mul_le_mul h (Nat.succ_le_succ h)).trans
    (Nat.findGreatest_spec (P := fun d => d * (d + 1) ≤ 2 * n) (Nat.zero_le n) (by simp)),
    fun h => Nat.le_findGreatest (by nlinarith) h⟩

end P352425

theorem OMA.solution : type_of% @OMA.S_oeis_a352425.main := by
  intro n hn
  apply sum_nbij' (fun z => z.2) (fun d => (n / d - (d - 1) / 2, d))
  · rintro ⟨l, d⟩ hz
    simp only [runs, mem_filter, mem_product, mem_Icc] at hz
    obtain ⟨⟨⟨hl1, hln⟩, hd1, hdn⟩, ⟨m, rfl⟩, hs⟩ := hz
    rw [P352425.rs] at hs
    simp only [lengths, mem_filter, Nat.mem_divisors, P352425.tr_iff]
    refine ⟨⟨⟨l + m, hs.symm⟩, by omega⟩, ⟨m, rfl⟩, ?_⟩
    rw [← hs]; nlinarith
  · intro d hd
    simp only [lengths, mem_filter, Nat.mem_divisors, P352425.tr_iff] at hd
    obtain ⟨⟨⟨q, hq⟩, -⟩, ⟨m, rfl⟩, hle⟩ := hd
    have hdpos : 0 < 2 * m + 1 := by omega
    have hqd : n / (2 * m + 1) = q := by rw [hq]; exact Nat.mul_div_cancel_left q hdpos
    have hmq : m + 1 ≤ q := by rw [hq] at hle; nlinarith
    simp only [runs, mem_filter, mem_product, mem_Icc]
    rw [hqd, show (2 * m + 1 - 1) / 2 = m by omega]
    refine ⟨⟨⟨by omega, ?_⟩, by omega, ?_⟩, ⟨m, rfl⟩, ?_⟩
    · nlinarith [Nat.sub_le q m]
    · rw [hq]; nlinarith
    · rw [P352425.rs, show q - m + m = q by omega, hq]
  · rintro ⟨l, d⟩ hz
    simp only [runs, mem_filter, mem_product, mem_Icc] at hz
    obtain ⟨-, ⟨m, rfl⟩, hs⟩ := hz
    rw [P352425.rs] at hs
    simp only [Prod.mk.injEq, and_true]
    rw [← hs, Nat.mul_div_cancel_left _ (by omega), show (2 * m + 1 - 1) / 2 = m by omega]
    omega
  · intro d _; rfl
  · intro z _; rfl
