import OMAReductions.R_Erdos897_erdos_897_variants_parts_ii_R1

-- Reduction Erdos897.erdos_897.variants.parts.ii.R1.H1.R1 of step Erdos897.erdos_897.variants.parts.ii.R1.H1
-- Credit: @perturbedmuffin

/-!
# Erdős 897 (ii), positive case: split by the growth of `f q / log q`

Step `R1.H1` is the positive case. Here `f` is completely additive, `f p > 0` at every prime, and
`f p / log p` is unbounded above. The claim is that `f (n + 1) / f n` is unbounded above.

Write `g q = f q / log q`. `main` splits on whether `g` tends to infinity along the primes.

* `H1` (provable, the proof is ready): `g q → ∞`, that is, for every `A` all large primes have
  `f q > A log q`. Take `n = 2 ^ 2 ^ s`, so `f n = 2 ^ s * f 2`. Every prime factor `P` of the
  Fermat number `n + 1` has the form `k * 2 ^ (s + 1) + 1` (Mathlib
  `Nat.pow_pow_add_primeFactors_one_lt`), so `P > 2 ^ (s + 1)`. For large `s`, complete additivity
  then gives `f (n + 1) ≥ A log (n + 1) ≥ A 2 ^ s log 2`. The ratio is at least `A log 2 / f 2`,
  which is unbounded in `A`. The unboundedness hypothesis is not needed in this case.
* `H2` (open core): some `A` has `f q ≤ A log q` for infinitely many primes `q`, while `f p / log p`
  is unbounded along other primes. Fermat-type witnesses fail here, because the light primes may
  carry the prime factors of every `b ^ 2 ^ s + 1`. A proof would need a light number
  `m ≡ -1 (mod p)` of size `p ^ O(1)` for heavy primes `p`.
-/

namespace OMA.R_Erdos897_erdos_897_variants_parts_ii_R1_H1_R1

/-- Provable: the case `f q / log q → ∞` along the primes. -/
def H1 : Prop :=
  ∀ f : ℕ → ℝ,
    (∀ a b : ℕ, 0 < a → 0 < b → f (a * b) = f a + f b) →
    (∀ p : ℕ, p.Prime → 0 < f p) →
    (∀ A : ℝ, ∃ B : ℕ, ∀ q : ℕ, q.Prime → B < q → A * Real.log q < f q) →
    ∀ (C : ℝ) (N : ℕ), ∃ n : ℕ, N ≤ n ∧ C < f (n + 1) / f n

/-- Open: the case with infinitely many primes where `f q ≤ A log q` for one fixed `A`. -/
def H2 : Prop :=
  ∀ f : ℕ → ℝ,
    (∀ a b : ℕ, 0 < a → 0 < b → f (a * b) = f a + f b) →
    (∀ p : ℕ, p.Prime → 0 < f p) →
    (∀ K : ℝ, ∃ p : ℕ, p.Prime ∧ K * Real.log p < f p) →
    (∃ A : ℝ, ∀ B : ℕ, ∃ q : ℕ, q.Prime ∧ B < q ∧ f q ≤ A * Real.log q) →
    ∀ (C : ℝ) (N : ℕ), ∃ n : ℕ, N ≤ n ∧ C < f (n + 1) / f n

theorem main : H1 → H2 → OMA.R_Erdos897_erdos_897_variants_parts_ii_R1.H1 := by
  intro h1 h2 f hadd hpos hunb
  by_cases hc : ∀ A : ℝ, ∃ B : ℕ, ∀ q : ℕ, q.Prime → B < q → A * Real.log q < f q
  · exact h1 f hadd hpos hc
  · push_neg at hc
    exact h2 f hadd hpos hunb hc

end OMA.R_Erdos897_erdos_897_variants_parts_ii_R1_H1_R1
