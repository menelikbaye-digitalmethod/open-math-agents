import Mathlib

/-!
# A272729: a(n) is the number of repetitions of 2n-1 in A272727

Source: https://oeis.org/A272729 (related entries: https://oeis.org/A272727 and
https://oeis.org/A037988)

Conjecture (Sean A. Irvine, Jun 26 2022, comment section of A272729):
"Conjectured first differences of A037988 (true for at least 8192 terms)."

This is the conjecture recorded in A037988 as "Conjectured partial sums of A272729", read from
the A272729 side. The definitions `mirror`, `repetitions`, `selfCounting` and `critical` below
are the ones of the merged statement `statements/oeis-a037988.lean`, unchanged.

Conventions and interpretation choices.
* `mirror n` is A272727(n) (offset 0), by the rule in its NAME: "a(0)=0; thereafter a(n+1) is the
  number of coincidences between the sequence so far (a(0), ..., a(n)) and its reverse (a(n), ...,
  a(0))", i.e. A272727(n) is the number of j < n with A272727(j) = A272727(n-1-j).
* A272729 has offset 1; `repetitions j` is A272729(j+1), the number of indices t with
  A272727(t) = 2j+1 (a cardinality of a set of naturals, `Set.ncard`; it is finite in fact).
* A037988 ("Critical values in Conway's game of one-dimensional phutball", offset 0, data
  1, 3, 4, 7, 9, 10, 11, 15, ...) is NOT defined here through the game. As in the merged
  statement for A037988, it is taken through Eric Angelini's characterisation in the comments of
  that entry (Jun 15 2007): "A self-describing
  sequence. Pick any number n; this n says: There are n terms in the sequence which are <= 2n.
  This sequence is the slowest increasing one with this property." `critical c` says that
  c(0) = 0 is a sentinel, c(1), c(2), ... is strictly increasing with that counting property
  (for each term m = c(i), i >= 1, exactly m terms are <= 2m), and c is the lexicographically
  earliest such sequence. So c(i) = A037988(i-1) for i >= 1.
* The statement has two parts. The first says that a critical sequence exists, so that the second
  is not vacuous (the lexicographic minimality makes it unique). The second is the conjecture:
  for every critical c and every n >= 0, c(n+1) = c(n) + A272729(n+1). For n >= 1 these are the
  first differences A037988(n) - A037988(n-1) = A272729(n+1); the instance n = 0 is the first
  term, A037988(0) = A272729(1) (difference from the sentinel 0), which is how the sequence
  1, 2, 1, 3, ... is a difference sequence of 1, 3, 4, 7, ... from its first term on. Written
  additively, so no subtraction occurs.

Data checks (by `#eval`): `mirror 0 .. mirror 12` agree with the DATA of A272727, and a memoised
copy of the same rule reproduces all 82 DATA terms of A272727; the numbers of occurrences of
2j+1 for j = 0..95 among the first 600 terms of that memoised copy (whose odd-indexed terms are
nondecreasing and exceed 191 from index 383 on) reproduce all 96 DATA terms of A272729; their
partial sums reproduce all 59 DATA terms of A037988, and these 59 terms satisfy the counting
property c(c(i)) <= 2*c(i) < c(c(i)+1) for the 31 indices i >= 1 with c(i) + 1 <= 59.

Credit: @kristianstoyl
-/

namespace OMA.S_oeis_a272729

/-- A272727: the number of positions of the preceding initial segment that agree with its
reversal. -/
def mirror (n : ℕ) : ℕ :=
  ((Finset.univ : Finset (Fin n)).filter fun j : Fin n =>
    mirror (j : ℕ) = mirror (n-1-(j : ℕ))).card
termination_by n
decreasing_by all_goals have := (‹Fin n›).isLt; omega

/-- A272729(j+1): the number of occurrences of 2j+1 in A272727. -/
noncomputable def repetitions (j : ℕ) : ℕ := Set.ncard {t : ℕ | mirror t = 2*j+1}

/-- Positive terms are indexed from one, with a zero sentinel. For each term m there are
exactly m positive terms at most 2m. -/
def selfCounting (c : ℕ → ℕ) : Prop :=
  c 0 = 0 ∧ StrictMono c ∧ ∀ i : ℕ, 0 < i → c (c i) ≤ 2*c i ∧ 2*c i < c (c i+1)

/-- The lexicographically earliest increasing sequence with the counting property:
c(i) = A037988(i-1) for i ≥ 1. -/
def critical (c : ℕ → ℕ) : Prop :=
  selfCounting c ∧ ∀ f : ℕ → ℕ, selfCounting f →
    ∀ i : ℕ, (∀ j < i, c j = f j) → c i ≤ f i

/-- A272729 is the sequence of first differences of A037988. -/
theorem main :
    (∃ c : ℕ → ℕ, critical c) ∧
    ∀ c : ℕ → ℕ, critical c → ∀ n : ℕ, c (n + 1) = c n + repetitions n := by
  sorry

end OMA.S_oeis_a272729
