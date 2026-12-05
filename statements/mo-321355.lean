import Mathlib
/-! # Darkness in the lamplighter group
https://mathoverflow.net/questions/321355

Use a backward transfer operator on polynomial-valued functions of the state.
The outer power series variable marks length; polynomial X marks dark prefixes.
-/
namespace OMA.S_mo_321355
open Polynomial
abbrev State (n : ℕ) := ℤ × (ℤ → ZMod n)
def start (n : ℕ) : State n := (0, fun _ => 0)
def step {n} (s : State n) (a : Fin 3) : State n :=
  if a = 0 then (s.1-1,s.2) else if a = 1 then (s.1+1,s.2) else
  (s.1, Function.update s.2 s.1 (s.2 s.1 + 1))
def dark {n} (s : State n) : ℕ := if s.2 s.1 = 0 then 1 else 0
/-- Count the current prefix, then process the remaining letters. -/
def visits {n} : (m : ℕ) → State n → (Fin m → Fin 3) → ℕ
  | 0, s, _ => dark s
  | m+1, s, w => dark s + visits m (step s (w 0)) (Fin.tail w)
noncomputable def transfer {n} (g : State n → ℕ[X]) (s : State n) : ℕ[X] :=
  X ^ dark s * ∑ a : Fin 3, g (step s a)
noncomputable def series (n : ℕ) : PowerSeries ℕ[X] := PowerSeries.mk fun m =>
  (transfer^[m] (fun s => X ^ dark s)) (start n)
theorem main : ∀ (n : ℕ) (_ : 0 < n) (m k : ℕ),
  ((PowerSeries.coeff m (series n)).coeff k) =
  (Finset.univ.filter (fun w : Fin m → Fin 3 => visits m (start n) w = k)).card := by sorry
end OMA.S_mo_321355
