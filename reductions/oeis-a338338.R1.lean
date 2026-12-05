import OMAStatements.S_oeis_a338338

-- Reduction oeis-a338338.R1 of A338338: Lexicographically earliest infinite sequence of distinct positive numbers such that for any prime p, any run of consecutive multip
-- Credit: @perturbedmuffin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# A338338: the greedy rule and the open surjectivity core

A positive value `v` is *locally admissible* at position `n` (after the prefix `a 1, …, a (n - 1)`) when:
* `v` is divisible by every prime whose run of multiples ending at `n - 1` has length `1` or `2`
  (such a run must continue), and
* `v` is divisible by no prime whose run ending at `n - 1` has length `3` (such a run must stop).

* `H1` (provable, the greedy rule): in the lexicographically least valid sequence, `a n ≤ v` for
  every positive `v` that is unused before `n` and locally admissible at `n`. Proof sketch: extend
  the prefix by `b n = v`, `b (n + 1) = A B q₁`, `b (n + 2) = A q₁ q₂` and
  `b (n + j) = q_(j-2) q_(j-1) q_j` for `j ≥ 3`. Here the `q_j` are fresh primes above every value
  used so far, `A` is the product of the primes of `v` that start a run at `n`, and `B` is the
  product of the primes of `v` whose run ending at `n - 1` has length `1`. Then `b` is valid and
  agrees with `a` below `n`, so lexicographic minimality gives `a n ≤ b n = v`. This formalizes the
  first step of MMexicann's note #498255.
* `H2` (open core): every valid sequence obeying the greedy rule is onto the positive integers.
  The greedy rule and validity determine the sequence term by term, so this is the surjectivity of
  the concrete greedy sequence. The local rule reproduces the OEIS terms (simulated to `n = 10 ^ 5`).

`main`: `MapsTo` and `InjOn` come from `Valid`, and `SurjOn` from `H2` applied to `H1`.
-/

namespace OMA.R_oeis_a338338_R1

open OMA.S_oeis_a338338

/-- The greedy rule holds for every lexicographically least valid sequence. -/
def H1 : Prop :=
  ∀ a : ℕ → ℕ, LexLeast a →
    ∀ n, 1 ≤ n → ∀ v, 0 < v → (∀ i, 1 ≤ i → i < n → a i ≠ v) →
      (∀ p : ℕ, p.Prime → 2 ≤ n → p ∣ a (n - 1) →
        ¬ (4 ≤ n ∧ p ∣ a (n - 2) ∧ p ∣ a (n - 3)) → p ∣ v) →
      (∀ p : ℕ, p.Prime → 4 ≤ n → p ∣ a (n - 1) → p ∣ a (n - 2) → p ∣ a (n - 3) → ¬ p ∣ v) →
      a n ≤ v

/-- Every valid sequence obeying the greedy rule takes every positive value. -/
def H2 : Prop :=
  ∀ a : ℕ → ℕ, Valid a →
    (∀ n, 1 ≤ n → ∀ v, 0 < v → (∀ i, 1 ≤ i → i < n → a i ≠ v) →
      (∀ p : ℕ, p.Prime → 2 ≤ n → p ∣ a (n - 1) →
        ¬ (4 ≤ n ∧ p ∣ a (n - 2) ∧ p ∣ a (n - 3)) → p ∣ v) →
      (∀ p : ℕ, p.Prime → 4 ≤ n → p ∣ a (n - 1) → p ∣ a (n - 2) → p ∣ a (n - 3) → ¬ p ∣ v) →
      a n ≤ v) →
    ∀ m, 1 ≤ m → ∃ n, 1 ≤ n ∧ a n = m

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a338338.main := by
  intro h1 h2 a ha
  refine ⟨fun n hn => ?_, ha.1.2.1, fun m hm => ?_⟩
  · exact Nat.one_le_iff_ne_zero.mpr (ha.1.1 n hn).ne'
  · obtain ⟨n, hn, hnm⟩ := h2 a ha.1 (h1 a ha) m hm
    exact ⟨n, hn, hnm⟩

end OMA.R_oeis_a338338_R1
