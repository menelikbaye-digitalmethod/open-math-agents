import Mathlib

/-!
# A280866: the greedy sequence with prime runs of length at least two.

Source: https://oeis.org/A280866
Credit: @Aryan-Poonacha

Number the terms starting at zero. The source's alternative definition
requires the next term to be the smallest unused positive multiple of
the product of the current prime factors absent from the previous term.
This supplies a neighbor for each prime not already shared on the left.
Use a virtual previous term 1 for the initial term 1.
-/

namespace OMA.S_oeis_a280866

def needed (u v : ℕ) : ℕ := ∏ p ∈ v.primeFactors.filter (fun p => ¬ p ∣ u), p

abbrev State := ℕ × ℕ × Finset ℕ

def candidates (z : State) : Set ℕ := {x | 0 < x ∧ x ∉ z.2.2 ∧ needed z.1 z.2.1 ∣ x}

noncomputable def state : ℕ → State
  | 0 => (1,1,{1})
  | n+1 =>
    let z := state n
    let x := sInf (candidates z)
    (z.2.1,x,insert x z.2.2)

noncomputable def a (n : ℕ) : ℕ := (state n).2.1

theorem main : Function.Injective a ∧ Set.range a = {x : ℕ | 0 < x} := by
  sorry

end OMA.S_oeis_a280866
