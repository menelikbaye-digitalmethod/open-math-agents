import Mathlib

/-!
# Numbers k with {binom(n,k): n in N} dense in Z_p for any prime p <= k

Source: https://mathoverflow.net/questions/374173
Credit: @JeremyDevs

Question (MathOverflow 374173, Zhi-Wei Sun, 2020). Let `k` be a positive integer and `p` a
prime. The set `S(k) = {binom(n,k) : n = 0, 1, 2, ...}` is dense in the ring `ℤ_p` of `p`-adic
integers iff it contains a complete system of residues modulo any power of `p`. Call `k`
universal if `S(k)` is dense in `ℤ_p` for any prime `p ≤ k`. Sun and W. Zhang showed that
`1, 2, 3, 4, 5, 9, 11, 17, 29` are universal and believe that there are no other universal
numbers. Question: can one show that there is no universal number not listed?

`main` states that every universal positive integer is in the list.

Conventions:
* Density in `ℤ_p` is stated in the equivalent form given in the source: for every `a` and
  every residue `r` there is `n` with `binom(n,k) ≡ r (mod p^a)`.
-/

namespace OMA.S_mo_374173

/-- `k` is universal: for every prime `p ≤ k`, the binomial coefficients `binom(n,k)` cover
all residues modulo every power of `p`. -/
def Universal (k : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → p ≤ k → ∀ a r : ℕ, ∃ n : ℕ, Nat.choose n k ≡ r [MOD p ^ a]

/-- The only universal positive integers are `1, 2, 3, 4, 5, 9, 11, 17, 29`. -/
theorem main : ∀ k : ℕ, 0 < k → Universal k →
    k ∈ ({1, 2, 3, 4, 5, 9, 11, 17, 29} : Finset ℕ) := by
  sorry

end OMA.S_mo_374173
