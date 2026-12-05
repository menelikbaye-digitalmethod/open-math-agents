import Mathlib

/-!
# Compatible linear orders on the classical Laver tables

Source: https://mathoverflow.net/questions/284241
Credit: Sudharsan Rajendiran

Let `A_n` be the unique algebra on `{1, …, 2^n}` with `x * 1 = x + 1 mod 2^n` and
`x * (y * z) = (x * y) * (x * z)` (the classical Laver table). A linear order `≼` on `A_n` is
compatible if `y ≼ z` implies `x * y ≼ x * z` for all `x`. Let `t_n` be the number of compatible
linear orders. The asker (MathOverflow, 2017) records the (unverified, computed) values
`(t_0, …, t_5) = (1, 2, 4, 8, 64, 128)`; we state this claim.

Conventions:
* The element `k ∈ {1, …, 2^n}` is represented by `k - 1 : Fin (2^n)`, so the axiom
  `x * 1 = x + 1 mod 2^n` reads `op k 0 = (k + 1) mod 2^n`.
* We quantify over every operation satisfying the two axioms (by Laver's theorem there is exactly
  one, so this is the same as speaking of `A_n`).
* A linear order on `Fin (2^n)` is encoded by its rank bijection `σ`, with `y ≼ z ↔ σ y ≤ σ z`;
  distinct bijections give distinct orders, so `t_n` is the number of permutations `σ` making
  every left translation monotone.
-/

namespace OMA.S_mo_284241

/-- The number of linear orders on `Fin (2^n)` (encoded by rank bijections) compatible with the
operation `op`, i.e. making every left translation `y ↦ op x y` monotone. -/
def numCompatible (n : ℕ) (op : Fin (2 ^ n) → Fin (2 ^ n) → Fin (2 ^ n)) : ℕ :=
  (Finset.univ.filter (fun σ : Equiv.Perm (Fin (2 ^ n)) =>
    ∀ x y z : Fin (2 ^ n), σ y ≤ σ z → σ (op x y) ≤ σ (op x z))).card

theorem main :
    ∀ (n : ℕ) (op : Fin (2 ^ n) → Fin (2 ^ n) → Fin (2 ^ n)), n ≤ 5 →
      (∀ k : Fin (2 ^ n), ((op k ⟨0, Nat.two_pow_pos n⟩ : Fin (2 ^ n)) : ℕ) =
        ((k : ℕ) + 1) % 2 ^ n) →
      (∀ x y z : Fin (2 ^ n), op x (op y z) = op (op x y) (op x z)) →
      numCompatible n op = [1, 2, 4, 8, 64, 128].getD n 0 := by
  sorry

end OMA.S_mo_284241
