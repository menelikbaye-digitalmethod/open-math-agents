import Mathlib

/-!
# A series related to log 192 - sqrt(3) pi

Source: https://mathoverflow.net/questions/507666
Credit: @JeremyDevs

Question (MathOverflow 507666, Zhi-Wei Sun, 2026). Let `H_n = ∑_{0<k≤n} 1/k`. The asker
discovered the identity
`∑_{k=0}^∞ binom(2k,k)^2 binom(3k,k) / (-192)^k · (3 H_{3k} + 2 H_{2k} - 5 H_k)
= Γ(1/3)^6 / (4π^4) · (log 192 - √3 π)`  (1)
and asks whether it is known and how it can be proven.

`main` states identity (1).

Conventions:
* `H_n` is Mathlib's `harmonic n` (a rational number, cast to `ℝ`); `Γ` is `Real.Gamma`; the
  identity is stated with `HasSum` over the reals.
-/

namespace OMA.S_mo_507666

/-- `∑_k binom(2k,k)^2 binom(3k,k)/(-192)^k (3H_{3k} + 2H_{2k} - 5H_k)
= Γ(1/3)^6/(4π^4) (log 192 - √3 π)`. -/
theorem main : HasSum
    (fun k : ℕ => (((2 * k).choose k : ℝ) ^ 2 * ((3 * k).choose k : ℝ)) / (-192 : ℝ) ^ k *
      (3 * (harmonic (3 * k) : ℝ) + 2 * (harmonic (2 * k) : ℝ) - 5 * (harmonic k : ℝ)))
    (Real.Gamma (1 / 3) ^ 6 / (4 * Real.pi ^ 4) *
      (Real.log 192 - Real.sqrt 3 * Real.pi)) := by
  sorry

end OMA.S_mo_507666
