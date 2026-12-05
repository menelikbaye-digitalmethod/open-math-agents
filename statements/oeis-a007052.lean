import Mathlib.Order.Interval.Finset.Nat
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Wiseman's ordered set partitions and OEIS A007052
Source: https://oeis.org/A007052 (Gus Wiseman, March 2020)
Credit: @NOELOO6

Assign a block label to every element of a set of n+1 elements. Labels
form an initial interval, so the blocks are nonempty. If two block
indices differ by at least two, every element of the earlier block
must be smaller than every element of the later block.

For the original order-consecutive partitions, the second representation
lists the last block first. All blocks are nonempty and mutually
disjoint, their union is the entire underlying set, and each nonempty
tail has interval union. These tails are exactly the cumulative unions
of the blocks in forward order.
-/
namespace OMA.S_oeis_a007052
open Finset
noncomputable section

def restricted (n : ℕ) := {f : Fin (n+1) → ℕ //
    (∃ b : ℕ, ∀ j : ℕ, (∃ i, f i=j) ↔ j<b) ∧
    ∀ i j, f i+1<f j → i<j}

def covered : List (Finset ℕ) → Finset ℕ
  | [] => ∅
  | b::w => b∪covered w

def proper : List (Finset ℕ) → Prop
  | [] => True
  | b::w => b.Nonempty ∧ Disjoint b (covered w) ∧
      (∃ a m : ℕ, covered (b::w)=Finset.Icc a (a+m)) ∧ proper w

def consecutive (n : ℕ) := {w : List (Finset ℕ) // proper w ∧ covered w=Finset.Icc 0 n}

def sequence : ℕ → ℕ
  | 0 => 1
  | 1 => 3
  | n+2 => 4*sequence (n+1)-2*sequence n

theorem main : ∀ n : ℕ, Nat.card (restricted n)=Nat.card (consecutive n) ∧
    Nat.card (restricted n)=sequence n := by
  sorry

end
end OMA.S_oeis_a007052
