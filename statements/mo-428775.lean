import Mathlib

/-!
# Number of monic polynomials free of k-th powers

Source: https://mathoverflow.net/questions/428775

For any finite field and every exponent `k ≥ 2`, the answer is `q^n`
for degrees `n < k` and `q^n - q^(n-k+1)` otherwise. The condition
excludes powers of all irreducible polynomials, independently of characteristic.
-/
namespace OMA.S_mo_428775
open Polynomial

def KFree {F : Type} [Field F] (k : ℕ) (p : F[X]) : Prop :=
  ∀ r : F[X], Irreducible r → ¬ r^k ∣ p

theorem main : ∀ (F : Type) [Field F] [Fintype F] (k n : ℕ), 2 ≤ k →
    Nat.card {p : F[X] // p.Monic ∧ p.natDegree = n ∧ KFree k p} =
      if n < k then Fintype.card F ^ n else
        Fintype.card F ^ n - Fintype.card F ^ (n-k+1) := by
  sorry

end OMA.S_mo_428775
