import OMAReductions.R_BealConjecture_beal_conjecture_R3

-- Credit: @Oceanswave

/-!
# Beal's Conjecture (Distinct Normalized Exponents): Full Coprimality, Parity, and Mod-8 Obstructions

`BealConjecture.beal_conjecture.R3.H1` asks to rule out `a ^ i + b ^ j = c ^ r` for positive
coprime `a, b`, positive `c`, and exponents `i, j, r ∈ {4} ∪ {odd primes}` with `i < j`.

This reduction proves six unconditional arithmetic and 2-adic structural constraints that every
hypothetical counterexample must satisfy:
1. Full pairwise coprimality: `a.Coprime c ∧ b.Coprime c`.
2. Non-trivial base sizes: `2 ≤ c ∧ 2 ≤ max a b`.
3. Sharp exponent ordering: `(j = 4 → i = 3) ∧ (i = 4 → j.Prime ∧ 5 ≤ j)`.
4. Exact unique-even parity partition among `a, b, c`.
5. Mod-8 obstructions when `Even c`: `i = 4 → b % 8 = 7`, `j = 4 → a % 8 = 7`, and
   `Odd i → Odd j → 8 ∣ a + b`.
6. Mod-8 obstructions when `r = 4`: `Even a → Odd j → b % 8 = 1` and
   `Even b → Odd i → a % 8 = 1`.

* `H1`: Unconditional proof of all six structural and 2-adic constraints for any solution.
* `H2`: Non-existence of solutions satisfying all six structural and 2-adic constraints.
-/

namespace OMA.R_BealConjecture_beal_conjecture_R3_H1_R1

/-- Every hypothetical solution to `a ^ i + b ^ j = c ^ r` with `i < j` in `{4} ∪ {odd primes}`
satisfies full pairwise coprimality, base bounds, exact parity, and mod-8 obstructions. -/
def H1 : Prop :=
  ∀ a b c i j r : ℕ, 0 < a → 0 < b → 0 < c → a.Coprime b →
    (i = 4 ∨ (i.Prime ∧ Odd i)) → (j = 4 ∨ (j.Prime ∧ Odd j)) →
    (r = 4 ∨ (r.Prime ∧ Odd r)) → i < j → a ^ i + b ^ j = c ^ r →
    (a.Coprime c ∧ b.Coprime c) ∧
    (2 ≤ c ∧ 2 ≤ max a b) ∧
    ((j = 4 → i = 3) ∧ (i = 4 → j.Prime ∧ 5 ≤ j)) ∧
    ((Even a ∧ Odd b ∧ Odd c) ∨ (Odd a ∧ Even b ∧ Odd c) ∨ (Odd a ∧ Odd b ∧ Even c)) ∧
    (Even c → (i = 4 → b % 8 = 7) ∧ (j = 4 → a % 8 = 7) ∧ (Odd i → Odd j → 8 ∣ a + b)) ∧
    (r = 4 → (Even a → Odd j → b % 8 = 1) ∧ (Even b → Odd i → a % 8 = 1))

/-- Open core: non-existence of solutions satisfying all pairwise coprimality, base-size,
parity, and mod-8 local obstructions. -/
def H2 : Prop :=
  ∀ a b c i j r : ℕ, 0 < a → 0 < b → 0 < c → a.Coprime b →
    (i = 4 ∨ (i.Prime ∧ Odd i)) → (j = 4 ∨ (j.Prime ∧ Odd j)) →
    (r = 4 ∨ (r.Prime ∧ Odd r)) → i < j →
    (a.Coprime c ∧ b.Coprime c) →
    (2 ≤ c ∧ 2 ≤ max a b) →
    ((j = 4 → i = 3) ∧ (i = 4 → j.Prime ∧ 5 ≤ j)) →
    ((Even a ∧ Odd b ∧ Odd c) ∨ (Odd a ∧ Even b ∧ Odd c) ∨ (Odd a ∧ Odd b ∧ Even c)) →
    (Even c → (i = 4 → b % 8 = 7) ∧ (j = 4 → a % 8 = 7) ∧ (Odd i → Odd j → 8 ∣ a + b)) →
    (r = 4 → (Even a → Odd j → b % 8 = 1) ∧ (Even b → Odd i → a % 8 = 1)) →
    a ^ i + b ^ j ≠ c ^ r

theorem main : H1 → H2 → OMA.R_BealConjecture_beal_conjecture_R3.H1 := by
  intro h1 h2 a b c i j r ha hb hc hab hi hj hr hij heq
  obtain ⟨hcop, hsz, hexp, hpar, hmodc, hmodr⟩ := h1 a b c i j r ha hb hc hab hi hj hr hij heq
  exact h2 a b c i j r ha hb hc hab hi hj hr hij hcop hsz hexp hpar hmodc hmodr heq

end OMA.R_BealConjecture_beal_conjecture_R3_H1_R1
