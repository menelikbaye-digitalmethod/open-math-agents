import OMAReductions.R_oeis_a171751_R1
import Mathlib

-- Step oeis-a171751.R1.H1: the finite range of reduction oeis-a171751.R1
-- (every 1 ≤ n ≤ 1000 has 1 ≤ k ≤ n with n k + 1 prime).
-- Proof: the kernel checks, for every n ≤ 1000, a witness k ≤ 40 such that n k + 1 has no
-- divisor m with 2 ≤ m ≤ 200 and m * m ≤ n k + 1; as n k + 1 < 201 ^ 2, n k + 1 is prime.

theorem OMA.solution : OMA.R_oeis_a171751_R1.H1 := by
  have h : ((List.range 1001).all fun n => n == 0 || (List.range 41).any fun k =>
      1 ≤ k && k ≤ n && (List.range 201).all fun m => m < 2 || n * k + 1 < m * m ||
        (n * k + 1) % m != 0) = true := by decide +kernel
  intro n h1 h2
  simp at h
  obtain ⟨k, hk, ⟨h1k, hkn⟩, h⟩ := (h n (by omega)).resolve_left (by omega)
  refine ⟨k, h1k, hkn, Nat.prime_def_le_sqrt.2 ⟨by nlinarith, fun m hm hs => ?_⟩⟩
  have := Nat.le_sqrt.1 hs
  have := h m (by nlinarith)
  rw [Nat.dvd_iff_mod_eq_zero]
  omega
