import Mathlib

/-!
# A272882: Recurrences for the Cantor-number discriminator

Source: https://oeis.org/A272882
Haque and Shallit, *Discriminators and k-Regular Sequences*, §5:
https://arxiv.org/abs/1605.00092
-/

namespace OMA.S_oeis_a272882

/-- Read the binary digits of `n` as ternary digits, replacing each 1 with 2.
This lists the Cantor numbers from zero in increasing order. -/
def cantorNumber (n : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (Nat.log 2 n + 1), 2 * (n / 2 ^ i % 2) * 3 ^ i

/-- The least positive modulus separating the first `n` Cantor numbers. -/
noncomputable def discriminator (n : ℕ) : ℤ :=
  (sInf {m : ℕ | 0 < m ∧
    Function.Injective (fun i : Fin n => cantorNumber i % m)} : ℕ)

/-- Haque and Shallit's nine recurrences, with denominators cleared. -/
theorem main :
    ∀ n : ℕ, 0 < n →
      let D := discriminator
      (3 * D (8 * n) = 13 * D (4 * n) - 6 * D (4 * n + 1) + 2 * D (4 * n + 2)) ∧
      (2 * D (8 * n + 1) = 3 * D (2 * n) + 7 * D (4 * n) -
        4 * D (4 * n + 1) + 2 * D (4 * n + 2)) ∧
      (3 * D (8 * n + 2) = 10 * D (4 * n) - 6 * D (4 * n + 1) + 5 * D (4 * n + 2)) ∧
      (6 * D (8 * n + 3) = 27 * D (2 * n) + 11 * D (4 * n) -
        18 * D (4 * n + 1) + 16 * D (4 * n + 2)) ∧
      (D (8 * n + 4) = 6 * D (2 * n) - 2 * D (4 * n) +
        2 * D (4 * n + 1) + D (4 * n + 2)) ∧
      (D (8 * n + 5) = 6 * D (2 * n) - 2 * D (4 * n) +
        D (4 * n + 1) + 2 * D (4 * n + 2)) ∧
      (2 * D (8 * n + 6) = 3 * D (2 * n) - D (4 * n) -
        2 * D (4 * n + 1) + 8 * D (4 * n + 2)) ∧
      (D (16 * n + 7) = -3 * D (2 * n) + D (4 * n) +
        7 * D (4 * n + 1) + 2 * D (4 * n + 2)) ∧
      (2 * D (16 * n + 15) = -18 * D n + 27 * D (2 * n) - 15 * D (4 * n) +
        18 * D (4 * n + 1) - 12 * D (4 * n + 2) + 20 * D (4 * n + 3)) := by
  sorry

end OMA.S_oeis_a272882
