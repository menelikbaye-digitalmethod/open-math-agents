import Mathlib

/-!
# A zeta function using half of the primes

Source: https://mathoverflow.net/questions/121148
Credit: @MBMMurad

The question: "Enumerate all primes by p_1, p_2, … in ascending order. Set S to be the set of all
p_i where i is odd. If, for s > 1, you define ζ_0(s) = ∏_{p ∈ S} 1 / (1 - p^{-s}), is it true that
(ζ_0(s))^2 has a meromorphic continuation to the entire complex plane?" (No answer has been posted.)

Formalization notes:
* `main` is the proposition asked about; a proof answers yes, a disproof answers no.
* With `p_1 = 2`, `p_i = Nat.nth Nat.Prime (i - 1)`, so `S = {Nat.nth Nat.Prime (2 * j) | j : ℕ}`
  `= {2, 5, 11, 17, 23, …}`.
* `zeta0 s` is the Euler product over `S`; it converges absolutely for `Re s > 1`.
* "Has a meromorphic continuation to the entire complex plane" means: some `F : ℂ → ℂ`,
  meromorphic at every point of `ℂ`, agrees with `ζ_0(s)^2` for `Re s > 1`. (Requiring agreement
  only for real `s > 1`, as the question writes, is equivalent, by the identity theorem: `ζ_0^2`
  is holomorphic on `Re s > 1`.)
-/

namespace OMA.S_mo_121148

/-- The Euler product over the primes `p_1, p_3, p_5, …` (`p_1 = 2`). -/
noncomputable def zeta0 (s : ℂ) : ℂ :=
  ∏' j : ℕ, (1 - ((Nat.nth Nat.Prime (2 * j) : ℕ) : ℂ) ^ (-s))⁻¹

/-- `ζ_0(s)^2` has a meromorphic continuation to the whole complex plane. -/
theorem main :
    ∃ F : ℂ → ℂ, MeromorphicOn F Set.univ ∧ ∀ s : ℂ, 1 < s.re → F s = zeta0 s ^ 2 := by
  sorry

end OMA.S_mo_121148
