import Mathlib

/-!
# Congruences for Domb numbers twisted by Lucas sequences

Source: https://mathoverflow.net/questions/497120
Credit: @jarrettbranch

Let `D_n = Σ_{k=0}^n C(n,k)^2 C(2k,k) C(2(n-k),n-k)` be the Domb numbers, and let
`u_0 = 0, u_1 = 1, u_{n+1} = 11 u_n - u_{n-1}` and `v_0 = 2, v_1 = 11, v_{n+1} = 11 v_n - v_{n-1}`.
Z.-W. Sun conjectures, for an odd prime `p`:
*(i) If one of the Legendre symbols `(p/3)` and `(p/13)` is `1`, then
`Σ_{k=0}^{p-1} D_k u_k ≡ 0 (mod p^2)`. Moreover, when `(p/3) = (p/13) = 1`, we have
`Σ_{k=0}^{p-1} D_k u_k ≡ 0 (mod p^3)`.
(ii) If the Jacobi symbol `(p/39)` is `-1`, then `Σ_{k=0}^{p-1} D_k v_k ≡ 0 (mod p^2)`.*

Conventions:
* The symbols are `jacobiSym p 3`, `jacobiSym p 13`, `jacobiSym p 39` (Legendre symbols for the
  primes `3`, `13`).
* For `p = 3` we have `(3/13) = 1` but `Σ_{k<3} D_k u_k = 0·1 + 4·1 + 28·11 = 312` is not divisible
  by `9`, so the first congruence fails there; `main` states the conjecture for primes `p > 3`.
-/

namespace OMA.S_mo_497120

/-- The Domb numbers. -/
def D (n : ℕ) : ℤ :=
  ∑ k ∈ Finset.range (n + 1),
    ((n.choose k) ^ 2 * (2 * k).choose k * (2 * (n - k)).choose (n - k) : ℕ)

/-- The Lucas sequence `u`. -/
def u : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | n + 2 => 11 * u (n + 1) - u n

/-- The Lucas sequence `v`. -/
def v : ℕ → ℤ
  | 0 => 2
  | 1 => 11
  | n + 2 => 11 * v (n + 1) - v n

/-- The conjecture of mo-497120, for primes `p > 3`. -/
theorem main : ∀ p : ℕ, p.Prime → 3 < p →
    ((jacobiSym p 3 = 1 ∨ jacobiSym p 13 = 1) →
      (p : ℤ) ^ 2 ∣ ∑ k ∈ Finset.range p, D k * u k) ∧
    (jacobiSym p 3 = 1 → jacobiSym p 13 = 1 →
      (p : ℤ) ^ 3 ∣ ∑ k ∈ Finset.range p, D k * u k) ∧
    (jacobiSym p 39 = -1 → (p : ℤ) ^ 2 ∣ ∑ k ∈ Finset.range p, D k * v k) := by
  sorry

end OMA.S_mo_497120
