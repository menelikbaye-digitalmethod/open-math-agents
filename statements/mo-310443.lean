import Mathlib

/-!
# A variant of Chapman's Legendre-symbol determinant

Source: https://mathoverflow.net/questions/310443
Credit: @jarrettbranch

For an odd prime `p` let `C_p = [((i-j)/p)]_{0 ≤ i,j ≤ (p-1)/2}` (Legendre symbols), and let `M_p`
be `C_p` with all entries of the first row replaced by `1`. Z.-W. Sun asks whether, for every prime
`p > 3`, *`det M_p = (-1)^{(p-1)/4}` if `p ≡ 1 (mod 4)`, and `(-1)^{(h(-p)-1)/2}` if
`p ≡ 3 (mod 4)`*, where `h(-p)` is the class number of `ℚ(√-p)` (verified for `p < 2000`), and
reports that `det M_p^+ = 2^{(p-1)/2} det M_p`, where `M_p^+` is `[((i+j)/p)]` with its first row
replaced by `1`s.

Conventions:
* For `p ≡ 3 (mod 4)`, `p > 3`, the class number is given by Dirichlet's class number formula
  `h(-p) = (Σ_{k=1}^{(p-1)/2} (k/p)) / (2 - (2/p))`, which is used as the definition of `h`.
* Matrices are indexed by `Fin ((p-1)/2 + 1)`; determinants are taken in `ℤ`.
* `main` states both formulas for all primes `p > 3`.
-/

namespace OMA.S_mo_310443

/-- `h(-p)`, via the class number formula (for `p ≡ 3 (mod 4)`). -/
def h (p : ℕ) [Fact p.Prime] : ℤ :=
  (∑ k ∈ Finset.Icc 1 ((p - 1) / 2), legendreSym p k) / (2 - legendreSym p 2)

/-- The matrix `M_p`. -/
def M (p : ℕ) [Fact p.Prime] : Matrix (Fin ((p - 1) / 2 + 1)) (Fin ((p - 1) / 2 + 1)) ℤ :=
  Matrix.of fun i j => if i = 0 then 1 else legendreSym p ((i : ℤ) - j)

/-- The matrix `M_p^+`. -/
def Mplus (p : ℕ) [Fact p.Prime] : Matrix (Fin ((p - 1) / 2 + 1)) (Fin ((p - 1) / 2 + 1)) ℤ :=
  Matrix.of fun i j => if i = 0 then 1 else legendreSym p ((i : ℤ) + j)

/-- The determinant formulas of mo-310443. -/
theorem main : ∀ p : ℕ, (hp : p.Prime) → 3 < p →
    haveI := Fact.mk hp
    (M p).det = (if p % 4 = 1 then (-1) ^ ((p - 1) / 4) else (-1) ^ ((h p - 1) / 2).toNat) ∧
    (Mplus p).det = 2 ^ ((p - 1) / 2) * (M p).det := by
  sorry

end OMA.S_mo_310443
