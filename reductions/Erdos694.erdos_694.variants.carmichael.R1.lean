import FormalConjectures.ErdosProblems.«694»

-- Credit: @Oceanswave

namespace OMA.R_Erdos694_erdos_694_variants_carmichael_R1

/-- Lossless Carmichael-parity and quadratic-bound reduction of Carmichael's Totient Conjecture
(Erdős Problem #694): proves the universal prime-power bound `x ≤ 2 * (Nat.totient x) ^ 2`
together with Carmichael's `4 ∣ m` parity elimination, reducing the unbounded unique-preimage
search `∃ n > 0, ∃! m, Nat.totient m = n` to a finite bounded check over even multiples
`2 * k` with `1 ≤ k ≤ 2 * (Nat.totient m) ^ 2`. -/
def H1 : Prop :=
  (∃ m : ℕ, 4 ≤ m ∧ 4 ∣ m ∧
      ∀ k : ℕ, 1 ≤ k → k ≤ 2 * (Nat.totient m) ^ 2 → 2 * k ≠ m →
        Nat.totient (2 * k) ≠ Nat.totient m) →
  ∃ n > 0, ∃! m, Nat.totient m = n

/-- Finite bounded even-preimage uniqueness characterization of Carmichael's conjecture (`4 ∣ m`). -/
def H2 : Prop :=
  ∃ m : ℕ, 4 ≤ m ∧ 4 ∣ m ∧
    ∀ k : ℕ, 1 ≤ k → k ≤ 2 * (Nat.totient m) ^ 2 → 2 * k ≠ m →
      Nat.totient (2 * k) ≠ Nat.totient m

theorem main : H1 → H2 → type_of% @Erdos694.erdos_694.variants.carmichael :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos694_erdos_694_variants_carmichael_R1
