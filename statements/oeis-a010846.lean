import Mathlib

/-!
# A010846 / Granville's refinement of the ABC conjecture

OEIS A010846: a(n) = number of m in [1, n] whose set of prime factors is a subset of
the set of prime factors of n. The entry says this function appears in an ABC-conjecture
of Andrew Granville; see D. Goldfeld, Modular forms, elliptic curves and the
ABC-conjecture (A Panorama of Number Theory, CUP 2002), where it is stated as:

Let A, B, C be non-zero, pairwise relatively prime integers with A + B + C = 0, and let
N be the product of the distinct primes dividing ABC. Let Theta(N) be the number of
integers less than or equal to N composed only of prime factors of N. Then
max(|A|, |B|, |C|) << N * Theta(N), i.e. there is an absolute constant K with
max(|A|, |B|, |C|) <= K * N * Theta(N).
-/

namespace OMA.S_oeis_a010846

/-- A010846: the number of `m` with `1 ≤ m ≤ n` whose prime factors all divide `n`. -/
def theta (n : ℕ) : ℕ :=
  ((Finset.Icc 1 n).filter (fun m => m.primeFactors ⊆ n.primeFactors)).card

/-- The radical of a nonzero integer: the product of the distinct primes dividing it. -/
def rad (z : ℤ) : ℕ := z.natAbs.primeFactors.prod id

theorem main :
    ∃ K : ℝ, 0 < K ∧
      ∀ A B C : ℤ, A ≠ 0 → B ≠ 0 → C ≠ 0 →
        IsCoprime A B → IsCoprime B C → IsCoprime A C →
        A + B + C = 0 →
        ((max |A| (max |B| |C|) : ℤ) : ℝ) ≤
          K * (rad (A * B * C) : ℝ) * (theta (rad (A * B * C)) : ℝ) := by
  sorry

end OMA.S_oeis_a010846
