import OMAReductions.R_Erdos1056_erdos_1056_R1_H3_R1

-- Credit: @jleguina

/-!
Reduction Erdos1056.erdos_1056.R1.H3.R1.H2.R1 of step Erdos1056.erdos_1056.R1.H3.R1.H2 (the range
`k ≥ 13` of Erdős 1056).

As in the parent reduction, `k` consecutive intervals with products congruent to `1` modulo a prime
`p` are the same as `k + 1` boundaries `b_0 < ⋯ < b_k` in `[1, p]` whose values `(b_i - 1)! mod p`
coincide. OEIS A060427 (smallest prime `p` such that there are `n` strings of consecutive integers
all having products `≡ 1 (mod p)`) lists `a(13) = 2374649` and `a(14) = 10428007` (J. K. Andersen,
2007). OEIS counts equal values among `1!, …, (p - 1)!`, without the one-element string `{1}`,
while the statement here allows it (`0! = 1! = 1`), which adds one value to the residue `1`.
A computer search gives the least primes for this formulation: `2374649` for `k = 13` (fourteen
values `m` with `m! ≡ -1`), and `3408707` for `k = 14` (fifteen values `m`, including `0` and `1`,
with `m! ≡ 1`), below the OEIS value `10428007`.

* `H1`: the case `k = 13`, witnessed at `p = 2374649`.
* `H2`: the case `k = 14`, witnessed at `p = 3408707`.
* `H3`: the remaining open cases `k ≥ 15`.

`H1` and `H2` are settled by kernel computations, submitted as their step proofs.
-/

namespace OMA.R_Erdos1056_erdos_1056_R1_H3_R1_H2_R1

open Erdos1056

/-- The case `k = 13`. -/
def H1 : Prop :=
  ∃ (p : ℕ) (_ : p.Prime) (b : Fin (13 + 1) → ℕ) (_ : StrictMono b), AllModProdEqualsOne p b

/-- The case `k = 14`. -/
def H2 : Prop :=
  ∃ (p : ℕ) (_ : p.Prime) (b : Fin (14 + 1) → ℕ) (_ : StrictMono b), AllModProdEqualsOne p b

/-- The open range `k ≥ 15`. -/
def H3 : Prop :=
  ∀ k : ℕ, 15 ≤ k →
    ∃ (p : ℕ) (_ : p.Prime) (b : Fin (k + 1) → ℕ) (_ : StrictMono b), AllModProdEqualsOne p b

theorem main : H1 → H2 → H3 → OMA.R_Erdos1056_erdos_1056_R1_H3_R1.H2 := by
  intro h1 h2 h3 k hk
  rcases Nat.lt_or_ge k 15 with h | h
  · rcases Nat.lt_or_ge k 14 with h' | h'
    · obtain rfl : k = 13 := by omega
      exact h1
    · obtain rfl : k = 14 := by omega
      exact h2
  · exact h3 k h

end OMA.R_Erdos1056_erdos_1056_R1_H3_R1_H2_R1
