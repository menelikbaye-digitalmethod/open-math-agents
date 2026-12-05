import Mathlib

/-!
The Euler transform of the column of binary Lyndon words beginning with k
zeros. Its coefficient at n counts multisets of those words of total length n.
The generalized Fibonacci numbers count compositions with bounded parts.
Source: https://oeis.org/A349802 (CC BY-SA 4.0).
-/

namespace OMA.S_oeis_a349802

def inColumn (k : ℕ) (w : List Bool) : Prop :=
  w ≠ [] ∧ (w.takeWhile (fun b => !b)).length = k ∧
    ∀ j : ℕ, 0 < j → j < w.length → w < w.rotate j

noncomputable def eulerCoeff (k n : ℕ) : ℕ :=
  Set.ncard {s : Multiset (List Bool) |
    (s.map List.length).sum = n ∧ ∀ w ∈ s, inColumn k w}

noncomputable def boundedCompositions (m n : ℕ) : ℕ :=
  Set.ncard {c : List ℕ | c.sum = n ∧ ∀ i ∈ c, 0 < i ∧ i ≤ m}

theorem main : ∀ k : ℕ, 1 ≤ k → ∀ n : ℕ,
    eulerCoeff k n =
      if k = 1 then boundedCompositions 2 n
      else if n = 0 then 1 else if n ≤ k then 0 else boundedCompositions (k+1) (n-(k+1)) := by
  sorry

end OMA.S_oeis_a349802
