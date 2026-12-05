import OMAStatements.S_mo_207536
import Mathlib

open OMA.S_mo_207536 PowerSeries

theorem OMA.solution : type_of% @OMA.S_mo_207536.main := by
  intro x y hx hy
  rw [add_mul, one_mul, X_mul]
  constructor
  · intro h
    apply PowerSeries.ext
    intro n
    cases n with
    | zero => simp [ogf, coeff_expand, hx, hy]
    | succ n => simpa [ogf, coeff_expand, add_assoc] using h (n+1) (by omega)
  · intro h n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    have hh := congrArg (PowerSeries.coeff (R := ℂ) (k+1)) h
    simpa [ogf, coeff_expand, add_assoc] using hh
