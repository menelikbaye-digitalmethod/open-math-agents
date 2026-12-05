import Mathlib

/-!
# Ordered determinantal inequalities for positive definite matrices

Source: https://mathoverflow.net/questions/224121
Credit: Sudharsan Rajendiran

The asker reports, as experimentally observed generalizations of the inequality
det (A^4 + ABBA + BAAB + B^4) ≥ det (A^4 + AABB + BBAA + B^4), the following claims for
n × n Hermitian positive definite matrices A, B, with C := ABBA and D := BAAB and k ∈ ℕ:

* det (A^(4k) + C^k + D^k + B^(4k)) ≥ det (A^(2k) + B^(2k))^2;
* det (A^(16k) + C^k D^k D^k C^k + D^k C^k C^k D^k + B^(16k)) ≥ det (A^(8k) + B^(8k))^2
  (the k = 1 case is the asker's second claim).

Conventions: matrices are complex, indexed by Fin n; positive definite is Mathlib's
Matrix.PosDef (which includes Hermitian). All matrices whose determinants are compared are
Hermitian, so the determinants are real; we compare their real parts. We take k ≥ 1
(the case k = 0 holds with equality anyway).
-/

namespace OMA.S_mo_224121

open Matrix
open scoped ComplexOrder

theorem main :
    ∀ (n : ℕ) (A B : Matrix (Fin n) (Fin n) ℂ), A.PosDef → B.PosDef → ∀ k : ℕ, 1 ≤ k →
      (((A ^ (2 * k) + B ^ (2 * k)).det) ^ 2).re ≤
          (A ^ (4 * k) + (A * B * B * A) ^ k + (B * A * A * B) ^ k + B ^ (4 * k)).det.re ∧
        (((A ^ (8 * k) + B ^ (8 * k)).det) ^ 2).re ≤
          (A ^ (16 * k)
              + (A * B * B * A) ^ k * (B * A * A * B) ^ k * (B * A * A * B) ^ k * (A * B * B * A) ^ k
              + (B * A * A * B) ^ k * (A * B * B * A) ^ k * (A * B * B * A) ^ k * (B * A * A * B) ^ k
              + B ^ (16 * k)).det.re := by
  sorry

end OMA.S_mo_224121
