import OMAReductions.R_oeis_a121571_R1_H1_R1
import Mathlib

/-!
Split the 71-prime case by the largest prime of `S`. A complement search over the 132 primes in
`[7, 761]` shows that every candidate set has its largest prime below `547`, and the work is spread
over the largest primes `461 .. 401`:
* `H1`: the largest prime of `S` is at least `461`;
* `H2`: the largest prime of `S` is in `[449, 460]`;
* `H3`: the largest prime of `S` is in `[439, 448]`;
* `H4`: every prime of `S` is at most `438`.
Each part is a finite search of a few million kernel steps.
-/

namespace OMA.R_oeis_a121571_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∀ S : Finset ℕ, S.card = 71 → (∀ p ∈ S, p.Prime ∧ 7 ≤ p ∧ p ≤ 763) → (∃ p ∈ S, 461 ≤ p) →
    (∑ p ∈ S, p ^ 4) ≠ 340250525111

def H2 : Prop :=
  ∀ S : Finset ℕ, S.card = 71 → (∀ p ∈ S, p.Prime ∧ 7 ≤ p ∧ p ≤ 460) → (∃ p ∈ S, 449 ≤ p) →
    (∑ p ∈ S, p ^ 4) ≠ 340250525111

def H3 : Prop :=
  ∀ S : Finset ℕ, S.card = 71 → (∀ p ∈ S, p.Prime ∧ 7 ≤ p ∧ p ≤ 448) → (∃ p ∈ S, 439 ≤ p) →
    (∑ p ∈ S, p ^ 4) ≠ 340250525111

def H4 : Prop :=
  ∀ S : Finset ℕ, S.card = 71 → (∀ p ∈ S, p.Prime ∧ 7 ≤ p ∧ p ≤ 438) →
    (∑ p ∈ S, p ^ 4) ≠ 340250525111

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a121571_R1_H1_R1.H2 := by
  intro h1 h2 h3 h4 S hc hS
  by_cases e1 : ∃ p ∈ S, 461 ≤ p
  · exact h1 S hc hS e1
  push_neg at e1
  by_cases e2 : ∃ p ∈ S, 449 ≤ p
  · exact h2 S hc (fun p hp => ⟨(hS p hp).1, (hS p hp).2.1, by have := e1 p hp; omega⟩) e2
  push_neg at e2
  by_cases e3 : ∃ p ∈ S, 439 ≤ p
  · exact h3 S hc (fun p hp => ⟨(hS p hp).1, (hS p hp).2.1, by have := e2 p hp; omega⟩) e3
  push_neg at e3
  exact h4 S hc (fun p hp => ⟨(hS p hp).1, (hS p hp).2.1, by have := e3 p hp; omega⟩)

end OMA.R_oeis_a121571_R1_H1_R1_H2_R1
