import Mathlib

/-!
# A322154: gcd(k^2, sigma(k^2)) > sigma(k), and the Descartes–Frenicle–Sorli conjecture

Source: https://oeis.org/A322154
Credit: @jarrettbranch

A322154 lists the numbers `k` with `gcd(k^2, sigma(k^2)) > sigma(k)`. In its formula section, the
entry treats an odd perfect number `N = q^k * n^2` written in Euler's form (`q` prime,
`q ≡ k ≡ 1 (mod 4)`, `gcd(q, n) = 1`), and records: *The assertion k = 1 is known as the
Descartes-Frenicle-Sorli Conjecture on odd perfect numbers.*

Conventions:
* Euler showed that every odd perfect number has the form `q^k * n^2` with `q` prime,
  `q ≡ k ≡ 1 (mod 4)` and `gcd(q, n) = 1` (the "special prime" `q`).
* `main` states the Descartes–Frenicle–Sorli conjecture: in any such representation of an odd
  perfect number (Mathlib's `Nat.Perfect`), `k = 1`.
-/

namespace OMA.S_oeis_a322154

/-- The Descartes–Frenicle–Sorli conjecture (OEIS A322154): if an odd perfect number is
`q^k * n^2` with `q` prime, `q ≡ k ≡ 1 (mod 4)` and `gcd(q, n) = 1`, then `k = 1`. -/
theorem main : ∀ N q k n : ℕ, Nat.Perfect N → Odd N → q.Prime → q % 4 = 1 → k % 4 = 1 →
    Nat.Coprime q n → N = q ^ k * n ^ 2 → k = 1 := by
  sorry

end OMA.S_oeis_a322154
