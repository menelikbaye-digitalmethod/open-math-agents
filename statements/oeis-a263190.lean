import Mathlib

/-!
# A263190: G.f. satisfies [x^(n-1)] A(x)^(n^2) = (n!)^2 for n >= 1

Source: https://oeis.org/A263190
-- Credit: @julianibarz

Statement:
Let A(x) = Sum_{k>=0} a(k)*x^k be the generating function of A263190, defined by
[x^(n-1)] A(x)^(n^2) = (n!)^2 for n >= 1 (offset 0; initial terms 1, 1, 0, 1, 46, 1723, ...).
The entry lists three conjectures (verified to at least a(1000) by Sean A. Irvine):
(1) Limit a(n)/(n!)^2 = 1/exp(1).
(2) There are no negative terms.
(3) For k > 0, a(k) is odd iff k = 2*A003714(n) + 1 for n >= 0, where A003714 is the
    fibbinary numbers (nonnegative integers whose binary representation contains no
    consecutive ones).

Conventions:
- Offset 0 as in the OEIS (%O 0,5): `coeff n A` is `a(n)` for `n : ℕ`.
- `IsGF A` encodes `[x^(n-1)] A(x)^(n^2) = (n!)^2` for `n >= 1` directly on `A : PowerSeries ℤ`.
  Taking `n = 1` forces `coeff 0 A = 1`, and for `n >= 2` each `coeff (n - 1) A` is uniquely
  determined and is always an integer (as `n^2` divides `(n!)^2` and also divides
  `[x^(n-1)] P(x)^(n^2)` for every `P : ℤ[X]` via `(P^(n^2))' = n^2 * P^(n^2 - 1) * P'` and
  `gcd(n - 1, n^2) = 1`).
- The theorem asserts both existence of such `A : PowerSeries ℤ` and that every such `A`
  satisfies the conjunction of all three conjectures (matching the catalogue note referring
  to the conjectures in the plural).
- `Fibbinary m` means no two adjacent bits of `m : ℕ` are both 1, which characterizes the
  range of A003714 (starting at 0).
-/

namespace OMA.S_oeis_a263190

open PowerSeries

/-- `A` satisfies the defining condition of A263190: `[x^(n-1)] A(x)^(n^2) = (n!)^2` for `n >= 1`. -/
def IsGF (A : PowerSeries ℤ) : Prop :=
  ∀ n : ℕ, 1 ≤ n → coeff (n - 1) (A ^ (n ^ 2)) = (n.factorial : ℤ) ^ 2

/-- Fibbinary numbers (A003714): nonnegative integers whose binary representation contains no
consecutive ones. -/
def Fibbinary (n : ℕ) : Prop :=
  ∀ i : ℕ, ¬ (n.testBit i = true ∧ n.testBit (i + 1) = true)

theorem main :
    (∃ A : PowerSeries ℤ, IsGF A) ∧
    ∀ A : PowerSeries ℤ, IsGF A →
      Filter.Tendsto (fun n : ℕ => ((coeff n A : ℤ) : ℝ) / ((n.factorial : ℝ) ^ 2))
        Filter.atTop (nhds (1 / Real.exp 1)) ∧
      (∀ n : ℕ, 0 ≤ coeff n A) ∧
      (∀ k : ℕ, 0 < k → (Odd (coeff k A) ↔ ∃ m : ℕ, Fibbinary m ∧ k = 2 * m + 1)) := by
  sorry

end OMA.S_oeis_a263190
