import OMAReductions.R_mse_468037_R1
import Mathlib

/-!
# Step `mse-468037.R1.H2`: the local condition at `101`

If `N` is perfect then `σ(N) = 2N`. Write `N = 101^e · M` with `101 ∤ M`. Multiplicativity gives
`σ(N) = σ(101^e) σ(M)`, and `σ(101^e) = 1 + 101 (1 + ⋯ + 101^{e-1}) ≡ 1 (mod 101)`.
So if `101 ∣ N` then `101 ∣ 2N = σ(N)`, hence `101 ∣ σ(M)`: the cofactor `M = N / 101^{v_101(N)}`
must have its divisor sum divisible by `101`.

* `H1`: the case `101 ∤ σ(N / 101^{v_101(N)})`, which contradicts this congruence.
* `H2`: the case `101 ∣ σ(N / 101^{v_101(N)})`, the open core.
-/
-- Credit: @dogaozden

namespace OMA.R_mse_468037_R1_H2_R1

open ArithmeticFunction

/-- The cofactor of `101` fails the local congruence. -/
def H1 : Prop :=
  ∀ N q k m : ℕ, Odd N → Nat.Perfect N → q.Prime → q % 4 = 1 → k % 4 = 1 → q.Coprime m →
    N = q ^ k * m ^ 2 → 101 ∣ N →
    ¬ 101 ∣ sigma 1 (N / 101 ^ N.factorization 101) → False

/-- The cofactor of `101` satisfies the local congruence (the open core). -/
def H2 : Prop :=
  ∀ N q k m : ℕ, Odd N → Nat.Perfect N → q.Prime → q % 4 = 1 → k % 4 = 1 → q.Coprime m →
    N = q ^ k * m ^ 2 → 101 ∣ N →
    101 ∣ sigma 1 (N / 101 ^ N.factorization 101) → False

theorem main : H1 → H2 → OMA.R_mse_468037_R1.H2 := by
  intro h1 h2 N q k m hN hP hq hq4 hk4 hqm hform h101
  by_cases h : 101 ∣ sigma 1 (N / 101 ^ N.factorization 101)
  · exact h2 N q k m hN hP hq hq4 hk4 hqm hform h101 h
  · exact h1 N q k m hN hP hq hq4 hk4 hqm hform h101 h

end OMA.R_mse_468037_R1_H2_R1
