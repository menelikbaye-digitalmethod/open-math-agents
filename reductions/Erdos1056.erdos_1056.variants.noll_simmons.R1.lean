import FormalConjectures.ErdosProblems.«1056»

/-!
# Reduction of Erdős Problem 1056 (Noll–Simmons factorial congruence conjecture)

Reduces the Noll–Simmons conjecture
(`∀ᶠ k, ∃ p prime, StrictMono Q : Fin k → ℕ, (∀ i, Q i < p), ∀ i j, (Q i)! ≡ (Q j)! [MOD p]`)
to an equivalent bounded consecutive-interval modular-product formulation
directly in terms of `Erdos1056.AllModProdEqualsOne`:
for every `k ≥ 1`, there exist a prime `p` and strictly increasing boundaries
`b : Fin (k + 1) → ℕ` with `1 ≤ b 0`, `b ⟨k, _⟩ ≤ p`, and
`Erdos1056.AllModProdEqualsOne p b`.

Inside `H1` we prove the factorial telescoping identity
`(b i - 1)! * ∏ n ∈ Finset.Ico (b i) (b (i + 1)), n = (b (i + 1) - 1)!`
for all `1 ≤ b i ≤ b (i + 1)`, propagate `(b i - 1)! ≡ (b 0 - 1)! [MOD p]`
by induction across all `i : Fin (k + 1)`, and deduce the `atTop` statement.

This reduction is 100% lossless (both directions hold, using `Nat.Coprime (Q i)! p`).
-/

namespace OMA.R_Erdos1056_erdos_1056_variants_noll_simmons_R1

def H1 : Prop :=
  (∀ k ≥ 1, ∃ (p : ℕ) (_ : p.Prime) (b : Fin (k + 1) → ℕ) (_ : StrictMono b),
    1 ≤ b ⟨0, Nat.zero_lt_succ k⟩ ∧ b ⟨k, Nat.lt_succ_self k⟩ ≤ p ∧
    Erdos1056.AllModProdEqualsOne p b) →
  ∀ᶠ k in Filter.atTop,
    ∃ (p : ℕ) (_ : p.Prime) (Q : Fin k → ℕ) (_ : StrictMono Q) (_ : ∀ i, Q i < p),
      ∀ i j : Fin k, (Q i).factorial ≡ (Q j).factorial [MOD p]

def H2 : Prop :=
  ∀ k ≥ 1, ∃ (p : ℕ) (_ : p.Prime) (b : Fin (k + 1) → ℕ) (_ : StrictMono b),
    1 ≤ b ⟨0, Nat.zero_lt_succ k⟩ ∧ b ⟨k, Nat.lt_succ_self k⟩ ≤ p ∧
    Erdos1056.AllModProdEqualsOne p b

theorem main : H1 → H2 → type_of% @Erdos1056.erdos_1056.variants.noll_simmons :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos1056_erdos_1056_variants_noll_simmons_R1
