import Mathlib

/-!
# Sahin's conjecture on (s, s+r)-core partitions with d-distinct parts

Source: https://arxiv.org/abs/1803.01603 (Murat Sahin, "Core Partitions With d-Distinct Parts", 2018).

Conjecture 1 (Section 3): "For 1 ≤ r ≤ d, the number N_{d,r}(s) of (s, s+r)-core partitions
with d-distinct parts is characterized by N_{d,r}(s) = s for 1 ≤ s ≤ d, N_{d,r}(d+1) = d + r,
and for s ≥ d + 2, N_{d,r}(s) = N_{d,r}(s-1) + N_{d,r}(s-(d+1))."

Formalization notes.
* A partition with d-distinct parts (paper: λ_i - λ_{i+1} ≥ d) has, for d ≥ 1, pairwise distinct
  parts, so it is determined by its set of parts. We encode it as a `Finset ℕ` of positive parts in
  which any two parts differ by at least d; for parts listed in decreasing order this is the
  same as asking it of consecutive parts. The empty partition is included (the paper counts {}).
* Hook length (paper: boxes to the right, boxes below, plus the box itself). The row of part p
  has boxes in columns j = 0, ..., p-1. Its arm is p - j - 1 and its leg is the number of rows
  below (smaller parts q) that reach column j, that is with j < q.
* An s-core partition has no box of hook length s; (s, s+r)-core means both s-core and
  (s+r)-core.
* `Nseq d r s` is the paper's recurrence, and the conjecture is stated for every s ≥ 1 and
  1 ≤ r ≤ d. The count is `Set.ncard` of the set of such partitions (finiteness is part of what
  has to be shown; an infinite set would have ncard 0).
-/

namespace OMA.S_arxiv_1803_01603

/-- Partition with d-distinct parts, given by its set of parts. -/
def DDistinct (d : ℕ) (L : Finset ℕ) : Prop :=
  0 ∉ L ∧ ∀ p ∈ L, ∀ q ∈ L, q < p → q + d ≤ p

/-- Hook length of the box in column j (0-indexed) of the row of part p. -/
def hook (L : Finset ℕ) (p j : ℕ) : ℕ :=
  (p - j - 1) + (L.filter (fun q => j < q ∧ q < p)).card + 1

/-- No box has hook length u. -/
def IsCore (L : Finset ℕ) (u : ℕ) : Prop :=
  ∀ p ∈ L, ∀ j < p, hook L p j ≠ u

/-- The recurrence of Conjecture 1. -/
def Nseq (d r : ℕ) : ℕ → ℕ
  | s => if h1 : s ≤ d then s else if h2 : s = d + 1 then d + r
      else Nseq d r (s - 1) + Nseq d r (s - (d + 1))
termination_by s => s
decreasing_by all_goals omega

theorem main : ∀ d r s : ℕ, 1 ≤ r → r ≤ d → 1 ≤ s →
    {L : Finset ℕ | DDistinct d L ∧ IsCore L s ∧ IsCore L (s + r)}.ncard = Nseq d r s := by
  sorry

end OMA.S_arxiv_1803_01603
