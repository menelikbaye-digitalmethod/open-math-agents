import Mathlib

/-!
# The ratio-limit conjecture for initial-permutable binary words

Source: Peter Kagey, OEIS A297789, https://oeis.org/A297789.
This states the conjecture in the comments on convergence of successive ratios.
The count identifies a word with its letterwise complement. For every nonempty
word with the prefix property, exactly one representative begins with one.
Here the count at parameter n is the source's a(n+1), for words of length 2n+1.
The equality of prefix sums is the equality of the numbers of ones to the left
and right of the central bit of each odd-length prefix.
-/

namespace OMA.S_oeis_a297789

open Finset Filter
open scoped Topology

abbrev Word (n : ℕ) := Fin (2*n+1) → Fin 2

def bit {n : ℕ} (w : Word n) (i : ℕ) : ℕ :=
  if h : i < 2*n+1 then (w ⟨i,h⟩).val else 0

def prefixSum {n : ℕ} (w : Word n) (k : ℕ) : ℕ :=
  ∑ i ∈ range k, bit w i

def balanced {n : ℕ} (w : Word n) : Prop :=
  ∀ k ≤ n, prefixSum w (k+1) + prefixSum w k = prefixSum w (2*k+1)

noncomputable def a (n : ℕ) : ℕ :=
  Nat.card {w : Word n // bit w 0 = 1 ∧ balanced w}

theorem main :
    ∃ L : ℝ, L ∈ Set.Icc (1 : ℝ) 2 ∧
      Tendsto (fun n => (a (n+1) : ℝ) / (a n : ℝ)) atTop (𝓝 L) := by
  sorry

end OMA.S_oeis_a297789
