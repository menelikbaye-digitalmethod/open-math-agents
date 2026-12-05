import OMAStatements.S_oeis_a087324
import Mathlib

open OMA.S_oeis_a087324 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a087324.main) := by
  intro h
  obtain ⟨n, ⟨h1, -, h3⟩, hs⟩ := h.2 0 (by simp)
  have : n = 0 ∨ n = 1 := by simpa [sig, Nat.primeFactors_eq_empty] using hs
  obtain rfl : n = 1 := by omega
  simp [comp9, sig, hs] at h3
