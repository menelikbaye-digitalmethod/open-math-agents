import OMAStatements.S_oeis_a055032
import Mathlib

/-!
Reduction oeis-a055032.R1: the two directions of Giuga's conjecture in the A055032 form.

`a(n)` is the denominator of `(1^(n-1) + ⋯ + (n-1)^(n-1) + 1) / n`, so for `n ≥ 1` we have
`a(n) = 1` exactly when `n` divides `S(n) = 1 + ∑_{m=1}^{n-1} m^(n-1)` (proved in `main` from
`Rat.den_div_natCast_eq_one_iff`); `a(1) = 1` directly.

* H1 (primes): for a prime `p`, Fermat's little theorem gives `m^(p-1) ≡ 1 (mod p)` for
  `1 ≤ m ≤ p - 1`, so `S(p) ≡ (p - 1) + 1 ≡ 0 (mod p)`.
* H2 (Giuga's conjecture, open): an integer `n ≥ 2` with `n ∣ S(n)` is prime.
-/

namespace OMA.R_oeis_a055032_R1

/-- Primes divide `1 + ∑_{m=1}^{p-1} m^(p-1)`. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → p ∣ ∑ m ∈ Finset.Icc 1 (p - 1), m ^ (p - 1) + 1

/-- Giuga's conjecture: `n ≥ 2` dividing `1 + ∑_{m=1}^{n-1} m^(n-1)` is prime. -/
def H2 : Prop :=
  ∀ n : ℕ, 2 ≤ n → n ∣ ∑ m ∈ Finset.Icc 1 (n - 1), m ^ (n - 1) + 1 → n.Prime

theorem den_eq_one_iff (n : ℕ) (hn : 1 ≤ n) :
    OMA.S_oeis_a055032.a n = 1 ↔ n ∣ ∑ m ∈ Finset.Icc 1 (n - 1), m ^ (n - 1) + 1 := by
  unfold OMA.S_oeis_a055032.a
  have hcast : (∑ m ∈ Finset.Icc 1 (n - 1), (m : ℚ) ^ (n - 1) + 1) =
      ((∑ m ∈ Finset.Icc 1 (n - 1), m ^ (n - 1) + 1 : ℕ) : ℚ) := by
    push_cast; rfl
  rw [hcast]
  exact Rat.den_div_natCast_eq_one_iff _ _ (by omega)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a055032.main := by
  intro h1 h2 n hn
  rw [den_eq_one_iff n hn]
  constructor
  · intro hd
    rcases Nat.lt_or_ge n 2 with h | h
    · left; omega
    · right; exact h2 n h hd
  · rintro (rfl | hp)
    · simp
    · exact h1 n hp

end OMA.R_oeis_a055032_R1
