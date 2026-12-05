import Mathlib

/-!
# A218465: Sun's conjecture on [1,3,...,2n+1] in base b

Source: https://oeis.org/A218465
Credit: @jarrettbranch

A218465 is the least integer `b > 2n+1` such that the numbers written as `[1,3,...,2n-1,2n+1]` and
`[2n+1,2n-1,...,3,1]` in base `b` are both prime. The entry records Zhi-Wei Sun's conjecture:
*Let n be any positive integer. Then a(n) exists, moreover there are infinitely many integers
b > 2n+1 such that [1,3,...,2n-1,2n+1] and [2n+1,2n-1,...,3,1] in base b are both prime. Also,
the polynomial S_n(x) = sum_{k=0}^n (2k+1)*x^{n-k} is irreducible modulo some prime
p < (n+1)(n+2), and the Galois group of S_n(x) over the field of rational numbers is isomorphic to
the symmetric group S_n.*

Conventions:
* `[1,3,...,2n+1]` in base `b` (most significant digit first) is `S_n(b) = ∑_{k=0}^n (2k+1) b^(n-k)`,
  and `[2n+1,...,3,1]` is `∑_{k=0}^n (2k+1) b^k`. All digits are `< b` since `b > 2n+1`.
  "Infinitely many `b`" implies that `a(n)` exists.
* `S_n` is a polynomial over `ℤ`. "Irreducible modulo `p`" is irreducibility of its image in
  `(ZMod p)[X]`. The Galois group is `Polynomial.Gal` of its image in `ℚ[X]`, and "isomorphic to
  `S_n`" is a group isomorphism with `Equiv.Perm (Fin n)`.
* `main` is the conjunction of the three parts, for every `n ≥ 1`.
-/

namespace OMA.S_oeis_a218465

open Polynomial

/-- `S_n(x) = ∑_{k=0}^n (2k+1) x^(n-k)` over `ℤ`. -/
noncomputable def S (n : ℕ) : ℤ[X] :=
  ∑ k ∈ Finset.range (n + 1), C ((2 * k + 1 : ℕ) : ℤ) * X ^ (n - k)

/-- `[1,3,...,2n+1]` in base `b`. -/
def forward (n b : ℕ) : ℕ := ∑ k ∈ Finset.range (n + 1), (2 * k + 1) * b ^ (n - k)

/-- `[2n+1,...,3,1]` in base `b`. -/
def backward (n b : ℕ) : ℕ := ∑ k ∈ Finset.range (n + 1), (2 * k + 1) * b ^ k

/-- Sun's conjecture (OEIS A218465). -/
theorem main : ∀ n : ℕ, 1 ≤ n →
    {b : ℕ | 2 * n + 1 < b ∧ (forward n b).Prime ∧ (backward n b).Prime}.Infinite ∧
    (∃ p : ℕ, ∃ _ : Fact p.Prime, p < (n + 1) * (n + 2) ∧
      Irreducible ((S n).map (Int.castRingHom (ZMod p)))) ∧
    Nonempty (((S n).map (Int.castRingHom ℚ)).Gal ≃* Equiv.Perm (Fin n)) := by
  sorry

end OMA.S_oeis_a218465
