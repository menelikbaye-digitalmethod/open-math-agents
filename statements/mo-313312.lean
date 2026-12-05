import Mathlib

/-!
# Product of quadratic residues plus product of quadratic non-residues, modulo p^2

Source: https://mathoverflow.net/questions/313312
Credit: @jarrettbranch

The question: *Find a prime p such that p ≡ 1 mod 4 and such that the product in the range [1,p-1]
of the quadratic residues + the product in the range [1,p-1] of the quadratic non-residues is
divisible by p^2, or show that such a prime does not exist.* (The asker notes that for primes
`p ≡ 3 mod 4` the sum is always divisible by `p^2`, and that no `p ≡ 1 mod 4` below 400000 works.)

Conventions:
* For a prime `p`, `x ∈ [1, p-1]` is a quadratic residue when `x ≡ y^2 (mod p)` for some `y`. The
  products are taken in `ℕ` over the residues, respectively the non-residues, in `[1, p-1]`.
* The question asks to find such a prime or show none exists. `main` states existence; a disproof
  (the negation) shows that no such prime exists.
-/

namespace OMA.S_mo_313312

/-- `x` is a quadratic residue modulo `p` (a witness `y` can always be taken in `[0, p)`). -/
def IsQR (p x : ℕ) : Prop := ∃ y ∈ Finset.range p, y ^ 2 % p = x % p

/-- The product of the quadratic residues in `[1, p-1]`. -/
noncomputable def prodQR (p : ℕ) : ℕ := ∏ x ∈ (Finset.Icc 1 (p - 1)).filter (fun x => ∃ y ∈ Finset.range p, y ^ 2 % p = x % p), x

/-- The product of the quadratic non-residues in `[1, p-1]`. -/
noncomputable def prodQNR (p : ℕ) : ℕ := ∏ x ∈ (Finset.Icc 1 (p - 1)).filter (fun x => ¬ ∃ y ∈ Finset.range p, y ^ 2 % p = x % p), x

/-- The question of mo-313312, stated as existence: some prime `p ≡ 1 (mod 4)` has
`p^2 ∣ prodQR p + prodQNR p`. -/
theorem main : ∃ p : ℕ, p.Prime ∧ p % 4 = 1 ∧ p ^ 2 ∣ prodQR p + prodQNR p := by
  sorry

end OMA.S_mo_313312
