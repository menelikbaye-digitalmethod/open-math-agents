import Mathlib

/-!
# Summation form of the Hasse-Weil zeta function?

Source: https://mathoverflow.net/questions/383403

For the zeta function of an elliptic curve given as the product of local
zeta factors, take C(p,k) to be the effective zero-cycles of degree k on
the fiber at p. The local factor counts those cycles. In the absolutely
convergent region, the coefficient at n counts collections of local
cycles whose degrees are the prime exponents of n. Equivalently their
total residue-field norm is n. The empty cycle contributes one.
-/

namespace OMA.S_mo_383403

open scoped BigOperators

noncomputable def cycleCoefficient (C : ℕ → ℕ → Type*) (n : ℕ) : ℕ :=
  if n = 0 then 0 else n.factorization.prod fun p k => Nat.card (C p k)

theorem main : ∀ (C : ℕ → ℕ → Type*) [∀ p k, Finite (C p k)]
    (empty : ∀ p, Nat.card (C p 0) = 1) (s : ℂ),
    Summable (fun n : ℕ => ‖(cycleCoefficient C n : ℂ) * (n : ℂ) ^ (-s)‖) →
    (∏' p : Nat.Primes, ∑' k : ℕ, (Nat.card (C p k) : ℂ) * (p : ℕ) ^ (-(k : ℂ) * s)) =
      ∑' n : ℕ, (cycleCoefficient C n : ℂ) * (n : ℂ) ^ (-s) := by
  sorry

end OMA.S_mo_383403
