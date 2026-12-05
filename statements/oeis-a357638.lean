import Mathlib.Combinatorics.Enumerative.Partition.Basic
import Mathlib.RingTheory.PowerSeries.PiTopology
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Topology.Instances.Rat
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Palindromic columns of the skew-alternating partition triangle
Source: https://oeis.org/A357638 (Gus Wiseman, October 10, 2022)
Credit: @NOELOO6

An integer partition gives the multiset of column heights of its Ferrers
diagram. Counting columns of height greater than i gives the length of its
zero-based ith row. The signs of the row lengths are +,−,−,+,+,−,−,+,...
In row n, the jth entry (j starting at zero) has skew sum 2j−n. The Euler
factors on the right are those of OEIS A298311.
-/

namespace OMA.S_oeis_a357638
open Finset PowerSeries
open scoped PowerSeries PowerSeries.WithPiTopology Topology
noncomputable section

def positive (i : ℕ) : Bool := i%4==0 || i%4==3

def rowLen {n : ℕ} (p : n.Partition) (i : ℕ) := p.parts.countP (i<·)

def skew {n : ℕ} (p : n.Partition) : ℤ :=
  ∑ i ∈ range n, if positive i then (rowLen p i : ℤ) else -(rowLen p i : ℤ)

abbrev Fiber (n j : ℕ) := {p : n.Partition // skew p=2*(j:ℤ)-n}

def T (n j : ℕ) := Nat.card (Fiber n j)

def factor (i : ℕ) : ℚ⟦X⟧ :=
  (1-X^(2*i+2))⁻¹ * ((1-X^(2*i+1))⁻¹)^3

theorem main : (∀ (j n : ℕ), (n<j ∨ 3*j<n) → T n j=0) ∧
    (∀ j : ℕ, T j j=1 ∧ T (3*j) j=1) ∧
    (∀ (j n : ℕ), n≤4*j → T n j=T (4*j-n) j) ∧
    (∀ j : ℕ, ((∑ n ∈ range (3*j+1), T n j) : ℚ)=coeff j (∏' i : ℕ, factor i)) := by
  sorry

end
end OMA.S_oeis_a357638
