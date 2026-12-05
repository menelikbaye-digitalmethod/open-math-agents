import Mathlib

/-!
# OEIS A229452: G.f. exp( Sum_{n>=1} (3n)!/(3! n!^3) x^n/n )

Source: https://oeis.org/A229452
Credit: Sudharsan Rajendiran

A229452 has g.f. `A(x) = exp( Sum_{n>=1} (3n)!/(3! n!^3) x^n/n )`. Peter Bala (Feb 2020, extended
Oct 2024) conjectured:
1. `b(n) = [x^n] A(x)^n` satisfies `b(n p^k) ≡ b(n p^(k-1)) (mod p^(3k))` for primes `p ≥ 5` and
   all positive integers `n` and `k`; more generally, for a positive integer `r` and an integer `s`,
   `b(r,s; n) = [x^(r n)] A(x)^(s n)` satisfies the same supercongruences.
2. For a positive integer `m`, with `A_m(x) = exp( Sum_{n >= 1} (m n)!/(m! n!^m) x^n/n )` and
   `b_m(n) = [x^n] A_m(x)^n` (`n ≥ 1`), `b_m(n)` is an integer sequence satisfying the same
   congruences.
We state all of these (claim 1 for `A = A_3`).

Conventions: series are in `ℚ⟦X⟧`. `A_m` is characterized by `constantCoeff = 1` and the
log-derivative equation `X A_m' = A_m * Sum_{n >= 1} (m n)!/(m! n!^m) X^n`, which determines it
uniquely; the theorem quantifies over such series. Negative powers are powers of the inverse
series (`zpowS`). A congruence `s ≡ t (mod N)` between these values is stated as `s - t = N z`
with `z ∈ ℤ` (all values involved are integers, for `m = 3` since `A_3` has integer
coefficients, and in general by the integrality part of claim 2).
-/

namespace OMA.S_oeis_a229452

/-- The coefficient `(m n)!/(m! n!^m)`. -/
def c (m n : ℕ) : ℚ := ((m * n).factorial : ℚ) / ((m.factorial : ℚ) * (n.factorial : ℚ) ^ m)

/-- Integer powers of a power series (negative exponents use the inverse series). -/
noncomputable def zpowS (G : PowerSeries ℚ) (e : ℤ) : PowerSeries ℚ :=
  if 0 ≤ e then G ^ e.toNat else G⁻¹ ^ (-e).toNat

/-- `S ≡ T (mod N)` for integer-valued rationals: `S - T = N z` with `z ∈ ℤ`. -/
def Cong (S T : ℚ) (N : ℕ) : Prop := ∃ z : ℤ, S - T = (N : ℚ) * z

/-- `[x^(r n)] G(x)^(s n)`. -/
noncomputable def bb (G : PowerSeries ℚ) (r : ℕ) (s : ℤ) (n : ℕ) : ℚ :=
  PowerSeries.coeff (r * n) (zpowS G (s * n))

open PowerSeries in
theorem main : ∀ m : ℕ, 1 ≤ m → ∀ A : PowerSeries ℚ,
    constantCoeff A = 1 →
    X * derivative ℚ A = A * mk (fun k => if k = 0 then 0 else c m k) →
    (∀ n : ℕ, 1 ≤ n → ∃ z : ℤ, bb A 1 1 n = z) ∧
      (∀ p : ℕ, p.Prime → 5 ≤ p → ∀ n k : ℕ, 0 < n → 0 < k →
        Cong (bb A 1 1 (n * p ^ k)) (bb A 1 1 (n * p ^ (k - 1))) (p ^ (3 * k))) ∧
      (m = 3 → ∀ r : ℕ, 0 < r → ∀ s : ℤ, ∀ p : ℕ, p.Prime → 5 ≤ p → ∀ n k : ℕ, 0 < n → 0 < k →
        Cong (bb A r s (n * p ^ k)) (bb A r s (n * p ^ (k - 1))) (p ^ (3 * k))) := by
  sorry

end OMA.S_oeis_a229452
