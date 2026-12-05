import Mathlib

/-!
# A proposed prime-number asymptotic in super-polylogarithmic intervals

Source: https://mathoverflow.net/questions/453662 (Jesse Elliott).
Credit: @matteson

This states the asymptotic proposed in the question, with all its hypotheses
on h and without assuming regularity or monotonicity. The prime-counting
function at a real endpoint is pi(floor(x)); Mathlib's Nat.primeCounting
counts primes less than or equal to its argument. Thus its difference counts
primes in the half-open interval (x,x+h(x)]. Only positive inputs matter to
the limit, and h is allowed to be arbitrary on nonpositive inputs.
-/

namespace OMA.S_mo_453662

open Filter Asymptotics

/-- The usual prime-counting function, extended to real endpoints. -/
noncomputable def primeCount (x : ℝ) : ℝ :=
  (Nat.primeCounting ⌊x⌋₊ : ℝ)

/-- The proposed short-interval prime-number asymptotic for every admissible h. -/
theorem main :
    ∀ h : ℝ → ℝ,
      (∀ x : ℝ, 0 < x → 0 < h x) →
      h =o[atTop] (fun x : ℝ => x) →
      (∀ a : ℝ, 0 < a →
        (fun x : ℝ => Real.rpow (Real.log x) a) =o[atTop] h) →
      (fun x : ℝ => primeCount (x + h x) - primeCount x) ~[atTop]
        (fun x : ℝ => h x / Real.log x) := by
  sorry

end OMA.S_mo_453662
