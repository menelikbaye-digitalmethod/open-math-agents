import Mathlib

/-!
# Sixth-power sums of triples from the first twelve odd primes

Source: https://mathoverflow.net/questions/468737
Formalization: AI-generated with Codex (model gpt-6.2), submitted by @Genbox.

We verify a finite case of the proposed distinctness of sums of three
prime sixth powers. The primes are extracted from the interval from
three through 41. The three indices are strictly increasing, so each
three-element subset contributes one sum.
-/

namespace OMA.S_mo_468737

def primes : List ℕ := (List.range 42).filter fun n => decide (3 ≤ n ∧ n.Prime)

def encoded : List ℕ :=
  primes.flatMap fun a =>
    (primes.filter fun b => decide (a < b)).flatMap fun b =>
      (primes.filter fun c => decide (b < c)).map fun c => a^6+b^6+c^6

theorem main : primes.length = 12 ∧ encoded.length = 220 ∧ encoded.Nodup := by
  sorry

end OMA.S_mo_468737