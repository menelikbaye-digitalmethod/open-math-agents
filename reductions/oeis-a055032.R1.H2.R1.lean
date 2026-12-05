import OMAReductions.R_oeis_a055032_R1

/-!
Reduction oeis-a055032.R1.H2.R1: Giuga's conjecture split along Giuga's characterization.

`H2` of `oeis-a055032.R1` is Giuga's conjecture: an integer `n ≥ 2` dividing
`S(n) = 1 + ∑_{m=1}^{n-1} m^(n-1)` is prime.

* H1 (Giuga 1950, classical): if `n ≥ 2` divides `S(n)`, then `n` is squarefree and every prime
  `p ∣ n` satisfies `p - 1 ∣ n - 1` (Korselt, so a composite such `n` is a Carmichael number)
  and `p ∣ n / p - 1` (so a composite such `n` is a Giuga number). Modulo `p` the sum is
  `(n / p) * ∑_{x : ZMod p} x^(n-1)`, which is `-(n / p)` when `p - 1 ∣ n - 1` and `0` otherwise.
* H2 (open core): a squarefree `n ≥ 2` satisfying both divisibility conditions at every prime
  factor is prime, i.e. no integer is simultaneously a Carmichael number and a Giuga number.
  This is the same core as `AgohGiuga.agoh_giuga.R1.H2.R1.H3`.
-/

namespace OMA.R_oeis_a055032_R1_H2_R1

/-- Giuga's characterization (one direction): a solution of `n ∣ S(n)` is squarefree and
satisfies Korselt's and Giuga's divisibility conditions at every prime factor. -/
def H1 : Prop :=
  ∀ n : ℕ, 2 ≤ n → n ∣ ∑ m ∈ Finset.Icc 1 (n - 1), m ^ (n - 1) + 1 →
    Squarefree n ∧ ∀ p : ℕ, p.Prime → p ∣ n → (p - 1 ∣ n - 1 ∧ p ∣ n / p - 1)

/-- Open core: no composite integer is both a Carmichael number and a Giuga number. -/
def H2 : Prop :=
  ∀ n : ℕ, 2 ≤ n → Squarefree n →
    (∀ p : ℕ, p.Prime → p ∣ n → (p - 1 ∣ n - 1 ∧ p ∣ n / p - 1)) → n.Prime

theorem main : H1 → H2 → OMA.R_oeis_a055032_R1.H2 := by
  intro h1 h2 n hn hd
  obtain ⟨hsq, hp⟩ := h1 n hn hd
  exact h2 n hn hsq hp

end OMA.R_oeis_a055032_R1_H2_R1
