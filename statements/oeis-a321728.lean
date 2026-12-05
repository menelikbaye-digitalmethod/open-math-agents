import Mathlib

/-!
# A321728: Number of integer partitions of n whose Young diagram cannot be partitioned into
vertical sections of the same sizes as the parts.

Source: https://oeis.org/A321728
-- Credit: @max-otc

Claim (conjecture): a(n) is the number of non-half-loop-graphical partitions of n, where a(n) is
the number of partitions of n whose Young diagram cannot be partitioned into vertical sections of
the same sizes as the parts. A partition is half-loop-graphical if it is the multiset of
vertex-degrees of some graph with half-loops (a half-loop is an edge with one vertex, contributing
1 to the degree of its vertex, as opposed to a full loop, which has two equal vertices).
-/

namespace OMA.S_oeis_a321728

/-- Length of column `j` of the Young diagram of `p`: the number of parts greater than `j`. -/
def colLen {n : ℕ} (p : Nat.Partition n) (j : ℕ) : ℕ :=
  (p.parts.filter (fun x => j < x)).card

/-- The Young diagram of `p` can be partitioned into vertical sections (sets of cells within one
column) whose sizes are exactly the parts: the parts (listed in decreasing order) can be assigned
to columns so that the parts assigned to each column sum to that column's length. -/
def CanSection {n : ℕ} (p : Nat.Partition n) : Prop :=
  ∃ f : Fin (p.parts.sort (· ≥ ·)).length → Fin n,
    ∀ j : Fin n,
      ((Finset.univ.filter (fun i => f i = j)).sum
        (fun i => (p.parts.sort (· ≥ ·)).get i)) = colLen p j.val

/-- A partition is half-loop-graphical if its parts are the vertex-degrees of a graph with
half-loops: a simple graph (symmetric, irreflexive adjacency `A`) on `p.parts.card` vertices,
plus a set `h` of vertices carrying a half-loop (adding 1 to the degree). -/
def IsHalfLoopGraphical {n : ℕ} (p : Nat.Partition n) : Prop :=
  ∃ (A : Fin p.parts.card → Fin p.parts.card → Bool) (h : Fin p.parts.card → Bool),
    (∀ i j, A i j = A j i) ∧ (∀ i, A i i = false) ∧
    ((Finset.univ : Finset (Fin p.parts.card)).val.map
      (fun v => (Finset.univ.filter (fun w => A v w = true)).card
                  + (if h v = true then 1 else 0))) = p.parts

instance {n : ℕ} (p : Nat.Partition n) : Decidable (CanSection p) := by
  unfold CanSection; infer_instance

instance {n : ℕ} (p : Nat.Partition n) : Decidable (IsHalfLoopGraphical p) := by
  unfold IsHalfLoopGraphical; infer_instance

theorem main : ∀ n : ℕ,
    (Finset.univ.filter (fun p : Nat.Partition n => ¬ CanSection p)).card =
      (Finset.univ.filter (fun p : Nat.Partition n => ¬ IsHalfLoopGraphical p)).card := by
  sorry

end OMA.S_oeis_a321728
