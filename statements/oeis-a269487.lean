import Mathlib

/-!
# Hardin's words with restrictions on successive repeated letters

Source: https://oeis.org/A269487. R. H. Hardin posed the counting problem
and Václav Kotěšovec conjectured its asymptotic formula in February 2016.

At a repeat position, a letter equals the next letter. Consecutive positions
in the ordered list of such repeats may not carry letters differing by one.
The alphabet for a length-n word is the set of integers from 0 through n.
-/

namespace OMA.S_oeis_a269487

def RepeatAt {n : ℕ} (w : Fin n → Fin (n+1)) (i : Fin n) : Prop :=
  ∃ j : Fin n, j.val = i.val + 1 ∧ w i = w j

def Good {n : ℕ} (w : Fin n → Fin (n+1)) : Prop :=
  ∀ i j : Fin n, i < j → RepeatAt w i → RepeatAt w j →
    (∀ k : Fin n, i < k → k < j → ¬ RepeatAt w k) →
    Nat.dist (w i).val (w j).val ≠ 1

noncomputable def a (n : ℕ) : ℕ :=
  Nat.card {w : Fin n → Fin (n+1) // Good w}

open Filter Topology in
theorem main :
    Tendsto (fun n : ℕ => (a n : ℝ) / (n : ℝ) ^ n) atTop (𝓝 (Real.exp 1)) := by
  sorry

end OMA.S_oeis_a269487
