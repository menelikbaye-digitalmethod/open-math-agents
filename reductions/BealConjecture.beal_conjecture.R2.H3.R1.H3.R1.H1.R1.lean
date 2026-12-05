import OMAReductions.R_BealConjecture_beal_conjecture_R2_H3_R1_H3_R1

-- Reduction BealConjecture.beal_conjecture.R2.H3.R1.H3.R1.H1.R1 of step BealConjecture.beal_conjecture.R2.H3.R1.H3.R1.H1
-- Credit: @Anthial

/-!
# Reduction of the "remaining prime exponent pairs" wall step

Step H1 (of @Hennyrick's reduction BealConjecture.beal_conjecture.R2.H3.R1.H3.R1)
is the statement that for odd coprime `a, b` with `a % 8 + b % 8 = 8` and
ordered primes `2 < p < q` outside the pairs `(3,5)`, `(3,7)`,
`a^p + b^q ≠ 2^k` for every `2 < k`.

Split on `k`:

* `H1` — the leaf `k = 3`: `a^p + b^q ≠ 8`. Fully elementary: `1 < a` and
  `2 < p` give `8 ≤ a^p`, `1 < b` and `p < q` give `8 ≤ b^q`, so the sum is
  at least `16`. This child is harvested with an in-file proof.
* `H2` — the branch `3 < k`: the wall proper (Chen–Siksek, "Perfect powers
  expressible as sums of two cubes", Theorem 1(I); Darmon–Merel, "Winding
  quotients and some variants of Fermat's Last Theorem", Main Theorem 3),
  i.e. the parity-window part of the generalized Fermat signature analysis
  for the remaining exponent pairs.
-/

namespace OMA.R_BealConjecture_beal_conjecture_R2_H3_R1_H3_R1_H1_R1

def H1 : Prop :=
  ∀ {a b p q : Nat}, 1 < a → 1 < b → a % 2 = 1 → b % 2 = 1 →
    Nat.gcd a b = 1 → a % 8 + b % 8 = 8 →
    2 < p → p < q → Nat.Prime p → Nat.Prime q → (p ≠ 3 ∨ q ≠ 5) →
    (p ≠ 3 ∨ q ≠ 7) → a ^ p + b ^ q ≠ 8

def H2 : Prop :=
  ∀ {a b p q k : Nat}, 1 < a → 1 < b → a % 2 = 1 → b % 2 = 1 →
    Nat.gcd a b = 1 → a % 8 + b % 8 = 8 →
    2 < p → p < q → Nat.Prime p → Nat.Prime q → 3 < k → (p ≠ 3 ∨ q ≠ 5) →
    (p ≠ 3 ∨ q ≠ 7) → a ^ p + b ^ q ≠ 2 ^ k

theorem main : H1 → H2 → OMA.R_BealConjecture_beal_conjecture_R2_H3_R1_H3_R1.H1 := by
  intro hleaf hrest a b p q k ha hb hoa hob hc hab hp hpq hpp hqp hk h35 h37
  by_cases hk3 : k = 3
  · subst hk3
    exact hleaf ha hb hoa hob hc hab hp hpq hpp hqp h35 h37
  · have hk4 : 3 < k := by omega
    exact hrest ha hb hoa hob hc hab hp hpq hpp hqp hk4 h35 h37

end OMA.R_BealConjecture_beal_conjecture_R2_H3_R1_H3_R1_H1_R1
