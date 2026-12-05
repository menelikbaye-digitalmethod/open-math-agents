import Mathlib.Combinatorics.Enumerative.Partition.Basic
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Set.Card
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Order.Interval.Finset.Nat

/-!
# Distinct degrees in the integer partition graph

Sean A. Irvine conjectured the partial-sum identity on July 14, 2022.
Clark Kimberling and Peter J. C. Moses introduced the partition graph in 2014.
Sources: https://oeis.org/A241151, https://oeis.org/A241150, https://oeis.org/A097806
OEIS metadata and sequence descriptions are licensed under CC BY-SA 4.0.
Credit: @jacklarmer
Tool: Codex
-/

namespace OMA.S_oeis_a241151

/-- Split one part of size at least two into one and its predecessor. -/
def rawSplit (p q : Multiset ℕ) : Prop :=
  ∃ (k : ℕ) (rest : Multiset ℕ),
    p = (k+2) ::ₘ rest ∧ q = 1 ::ₘ (k+1) ::ₘ rest

/-- The partition graph of A241150. Two partitions are adjacent when one is
obtained from the other by splitting a part x ≥ 2 into x-1 and 1. -/
def partitionGraph (n : ℕ) : SimpleGraph (Nat.Partition n) where
  Adj p q := rawSplit p.parts q.parts ∨ rawSplit q.parts p.parts
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun p h => by
    obtain ⟨k, rest, h₁, h₂⟩ := h.elim id id
    have hc₁ := congrArg Multiset.card h₁
    have hc₂ := congrArg Multiset.card h₂
    simp only [Multiset.card_cons] at hc₁ hc₂
    omega⟩

noncomputable def graphDegree {n : ℕ} (p : Nat.Partition n) : ℕ := by
  classical
  exact (partitionGraph n).degree p

/-- Zero-based index of the first entry of row r. Row r has r+1 entries. -/
def riordanStart : ℕ → ℕ
  | 0 => 0
  | r+1 => riordanStart r + (r+1)

/-- The triangular array whose k-th column has generating function x^k (1+x). -/
def riordanEntry (r c : ℕ) : ℕ :=
  if c = r ∨ c+1 = r then 1 else 0

/-- Contribution from row r through the zero-based flattened index n-2.
The guard also defines the empty prefix for n < 2. -/
def riordanRow (n r : ℕ) : ℕ :=
  ∑ c ∈ Finset.range (r+1),
    if riordanStart r + c + 2 ≤ n then riordanEntry r c else 0

/-- Partial sum of the row-wise reading of A097806 through its (n-1)-st term. -/
def riordanPartialSum (n : ℕ) : ℕ :=
  riordanRow n 0 + ∑ r ∈ Finset.Icc 1 n, riordanRow n r

theorem main : ∀ n : ℕ, 2 ≤ n → (Set.range (@graphDegree n)).ncard = riordanPartialSum n := by
  sorry

end OMA.S_oeis_a241151
