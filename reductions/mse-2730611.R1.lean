import OMAStatements.S_mse_2730611

-- Reduction mse-2730611.R1 of A congruence involving Fibonacci polynomials
-- Credit: @noaholland
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction of MSE 2730611: the prime direction and the open converse

Classical slice, not progress on the converse.

* `H1` (the direction proved in the answer on Math.SE): if `p` is prime then
  `∑_{k < p} F_p(k) ≡ -1 (mod p)`. `F_p` is monic of degree `p - 1`, and modulo `p` the power sums
  `∑_{x} x ^ j` over the residues vanish for `j < p - 1` and equal `-1` for `j = p - 1`, so only
  the leading coefficient survives.
* `H2` (the open converse): for `n ≥ 2` the congruence forces `n` to be prime. The source reports
  the equivalence for all `2 ≤ n < 1500`; no proof of this direction is known.
-/

namespace OMA.R_mse_2730611_R1

open OMA.S_mse_2730611 Polynomial

/-- The prime direction: the congruence holds at every prime. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime →
    Int.ModEq (p : ℤ) (∑ k ∈ Finset.range p, (fibPoly p).eval (k : ℤ)) (-1)

/-- The open converse: the congruence at `n ≥ 2` forces `n` to be prime. -/
def H2 : Prop :=
  ∀ n : ℕ, 2 ≤ n →
    Int.ModEq (n : ℤ) (∑ k ∈ Finset.range n, (fibPoly n).eval (k : ℤ)) (-1) → n.Prime

theorem main : H1 → H2 → type_of% @OMA.S_mse_2730611.main := by
  intro h1 h2 n hn
  exact ⟨fun hp => h1 n hp, fun h => h2 n hn h⟩

end OMA.R_mse_2730611_R1
