import Mathlib

/-!
# A242213: least prime p < prime(n) with B_{p-1} a primitive root mod prime(n)

Source: https://oeis.org/A242213

Credit: @max-otc

Claim: a(n) is positive for all n > 2, i.e. for every n > 2 some prime p < prime(n) has B_{p-1} a primitive root modulo prime(n).
Conventions: offset 1, prime(n) = Nat.nth Nat.Prime (n-1). Bernoulli numbers use Mathlib's `bernoulli` (B_1 = -1/2, which matches the OEIS data). B_{p-1} is read mod q as num * den⁻¹ in ZMod q (the denominator is invertible since p < q). a(n) = sInf of the set of such p, and sInf of the empty set is 0.
-/

namespace OMA.S_oeis_a242213

/-- The n-th prime, with n starting at 1. -/
noncomputable def pr (n : ℕ) : ℕ := Nat.nth Nat.Prime (n - 1)

/-- B_{p-1} reduced modulo q, as numerator times inverse of denominator in ZMod q. -/
noncomputable def bmod (p q : ℕ) : ZMod q :=
  ((bernoulli (p - 1)).num : ZMod q) * ((bernoulli (p - 1)).den : ZMod q)⁻¹

/-- A242213: least prime p < prime(n) with B_{p-1} a primitive root mod prime(n), or 0 if none. -/
noncomputable def a (n : ℕ) : ℕ :=
  sInf {p : ℕ | p.Prime ∧ p < pr n ∧ IsPrimitiveRoot (bmod p (pr n)) (pr n - 1)}

theorem main : ∀ n : ℕ, 2 < n → 0 < a n := by
  sorry

end OMA.S_oeis_a242213
