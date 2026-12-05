import Mathlib.Data.List.Pairwise
import Mathlib.Tactic

/-!
# Irwin's nested sum for minimum-piece two-pan partitions

Source: https://oeis.org/A254439 and https://arxiv.org/abs/1502.07730
Credit: @NOELOO6

Each piece can go on either pan or be left aside. A partition is a
nondecreasing list of positive masses that weighs every integer up to
its total, using the minimum number of pieces. The middle mass of the
range for m pieces is 3^(m−1). Irwin conjectured the nested sum in
2016 and predicted the three further values below.
-/
namespace OMA.S_oeis_a254439
open Finset

inductive Placement : List ℕ → ℤ → Prop
  | nil : Placement [] 0
  | cons {L : List ℕ} {z : ℤ} (w : ℕ) (d : Fin 3) (h : Placement L z) :
      Placement (w::L) (((d.val:ℤ)-1)*w+z)

def feasible (N : ℕ) (L : List ℕ) : Prop :=
  L.sum=N ∧ (∀ w∈L,0<w) ∧ L.Pairwise (· ≤ ·) ∧
    ∀ z : ℤ, -(L.sum:ℤ) ≤ z → z ≤ L.sum → Placement L z

def Partition (N : ℕ) := {L : List ℕ // feasible N L ∧
  ∀ K, feasible N K → L.length ≤ K.length}

def nested : ℕ → ℕ → ℕ
  | 0,_ => 1
  | r+1,x => ∑ j∈Icc 1 (3*x-1),nested r j

theorem main :
    (∀ r : ℕ, Nat.card (Partition (3^(r+1)))=nested r 1) ∧
    Nat.card (Partition (3^11))=1107102779611719118 ∧
    Nat.card (Partition (3^12))=11090084422457163934046 ∧
    Nat.card (Partition (3^13))=302002529294596303158583642 := by
  sorry

end OMA.S_oeis_a254439
