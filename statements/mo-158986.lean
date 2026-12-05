import Mathlib

/-!
# Irrationality of the sum of the reciprocals of perfect powers

Source: https://mathoverflow.net/questions/158986
Credit: @jarrettbranch

The question: with `𝒫 = {n^a | n, a ≥ 2}` the set of perfect powers (the Goldbach–Euler theorem
says `∑_{p ∈ 𝒫} 1/(p-1) = 1`), consider `S = ∑_{p ∈ 𝒫} 1/p ≈ 0.874464368`. *Is S known to be
irrational?* (It then asks about algebraicity and transcendence.)

Conventions:
* `𝒫` is a set, so each perfect power is counted once (e.g. `16 = 2^4 = 4^2` once). The sum
  converges (it is bounded by the Goldbach–Euler sum) and is written as a `tsum` over the subtype.
* `main` states the affirmative answer to the first question: `S` is irrational.
-/

namespace OMA.S_mo_158986

/-- The set of perfect powers `n^a` with `n, a ≥ 2`. -/
def perfectPowers : Set ℕ := {m | ∃ n a : ℕ, 2 ≤ n ∧ 2 ≤ a ∧ m = n ^ a}

/-- `S = ∑_{p ∈ 𝒫} 1/p`. -/
noncomputable def S : ℝ := ∑' p : perfectPowers, (1 : ℝ) / (p : ℕ)

/-- The question of mo-158986, in the affirmative: `S` is irrational. -/
theorem main : Irrational S := by
  sorry

end OMA.S_mo_158986
