import OMAStatements.S_mo_171470
import Mathlib
open OMA.S_mo_171470

theorem OMA.solution : type_of% @OMA.S_mo_171470.main := by
  intro n L b f r hr O hd
  refine ⟨r+1, by omega, le_rfl, ?_⟩
  intro h hh
  apply hd h
  rintro x ⟨hx, hn, hl⟩
  apply hh x
  refine ⟨hx, ?_⟩
  intro p hp hdiv
  have h0 : (val f x).natAbs ≠ 0 := by simpa using hn
  have hle := (Nat.primeFactorsList_sublist_of_dvd hdiv h0).length_le
  rw [hp.primeFactorsList_pow, List.length_replicate] at hle
  omega
