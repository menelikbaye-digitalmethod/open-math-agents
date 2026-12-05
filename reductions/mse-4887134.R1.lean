import OMAStatements.S_mse_4887134

-- Reduction mse-4887134.R1 of A Fermat test for numbers of the form 3 * 2 ^ k + 1
-- Credit: @noaholland
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction of MSE 4887134: Fermat's little theorem and the open converse

Classical slice, not progress on the converse.

* `H1` (Fermat's little theorem): if `N = 3 * 2 ^ k + 1` is prime then `2 ^ (N - 1) ≡ 1 (mod N)`.
* `H2` (the open converse): no composite `N = 3 * 2 ^ k + 1` with `k ≥ 1` is a base-2 Fermat
  pseudoprime. A direct search finds none for `k ≤ 4000`; the source reports none for
  `k ≤ 20909`.
-/

namespace OMA.R_mse_4887134_R1

/-- Fermat's little theorem for the primes of the form `3 * 2 ^ k + 1`. -/
def H1 : Prop :=
  ∀ k : ℕ, 1 ≤ k → (3 * 2 ^ k + 1).Prime → Nat.ModEq (3 * 2 ^ k + 1) (2 ^ (3 * 2 ^ k)) 1

/-- The open converse: the base-2 Fermat congruence forces `3 * 2 ^ k + 1` to be prime. -/
def H2 : Prop :=
  ∀ k : ℕ, 1 ≤ k → Nat.ModEq (3 * 2 ^ k + 1) (2 ^ (3 * 2 ^ k)) 1 → (3 * 2 ^ k + 1).Prime

theorem main : H1 → H2 → type_of% @OMA.S_mse_4887134.main := by
  intro h1 h2 k hk
  exact ⟨fun hp => h1 k hk hp, fun h => h2 k hk h⟩

end OMA.R_mse_4887134_R1
