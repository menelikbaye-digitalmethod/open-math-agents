import Mathlib

/-!
# Two more counterexamples to a conjecture from 1975 about hamiltonicity of digraphs

Source: https://mathoverflow.net/questions/369168/two-more-counterexamples-to-a-conjecture-from-1975-about-hamiltonicity-of-digrap
Credit: @xor2k

The question (joro, MathOverflow 369168, 14 August 2020) reads:
  Question from 2013 [a link to MathOverflow 124217] gives one counterexample to Nash-Williams's
  conjecture 1975 about hamiltonicity of dense digraphs. [...]
  We found 2 more digraph counterexamples with directed edges:
  g1=[(0, 3), (0, 4), (1, 3), (1, 5), (2, 4), (2, 5), (3, 0), (3, 1), (3, 4), (3, 5), (4, 1),
      (4, 2), (4, 3), (4, 5), (5, 0), (5, 2), (5, 3), (5, 4)]
  g2=[(0, 2), (0, 3), (0, 4), (0, 5), (1, 3), (1, 4), (2, 0), (2, 4), (3, 0), (3, 1), (3, 4),
      (3, 5), (4, 0), (4, 3), (5, 0), (5, 1), (5, 2), (5, 3), (5, 4)]
  g3=[(0, 2), (0, 3), (0, 4), (0, 5), (1, 2), (1, 5), (2, 0), (2, 1), (2, 4), (2, 5), (3, 1),
      (3, 5), (4, 1), (4, 2), (5, 0), (5, 1), (5, 2), (5, 3)]
  Q1 Are these counterexamples true?
  Q2 Can we get infinitely many counterexamples from the small ones?
  All three counterexamples are planar.

What is stated: the answer YES to Q1 for all three listed digraphs g1, g2, g3 (the title and the
text say two, the list has three; all three are stated). Q2 is an open-ended question that the
page does not settle and it is not stated; the planarity remark is not stated either.

The conjecture. The question does not restate it; it refers to the linked question MathOverflow
124217 (same author), which quotes it from the paper of Kuehn, Osthus and Treglown, Hamiltonian
degree sequences in digraphs, as follows:
  The outdegree and indegree sequences of digraph G are d_1^+ <= ... <= d_n^+ and
  d_1^- <= ... <= d_n^-. Note that the terms d_i^+ and d_i^- do not necessarily corresponds to
  the degree of the same vertex of G.
  Conjecture 1 (Nash-Williams). Suppose that G is a strongly connected digraph on n >= 3
  vertices such that for all i < n/2
  (i) d_i^+ >= i + 1 or d_{n-i}^- >= n - i,
  (ii) d_i^- >= i + 1 or d_{n-i}^+ >= n - i,
  Then G contains a Hamilton cycle.
(A comment of Gabriel C. Drummond-Cole on that linked page says that the 1975 paper of
Nash-Williams, Conjecture 2, p. 327, has the same statement in other letters.) A counterexample
is therefore a digraph that is strongly connected, satisfies (i) and (ii) for all i < n/2, and
has no directed Hamilton cycle; that is what `IsCounterexample` says, and `main` asserts it for
g1, g2 and g3.

Where it is settled: the page has no answer post. The only comment (Louis D, score 0) says that
one can verify that the examples satisfy the Nash-Williams condition and have no Hamiltonian
cycle (it speaks of two examples and of the labels g2 and g3, apparently for an earlier version
of the list). The claim for the three digraphs exactly as listed above is a finite check; it was
confirmed by an independent brute-force computation (python: strong connectivity by transitive
closure, sorted degree sequences, all 120 cyclic orders of the 6 vertices) before formalizing:
  g1: 18 arcs, sorted out-degrees 2,2,2,4,4,4, sorted in-degrees 2,2,2,4,4,4, no Hamilton cycle;
  g2: 19 arcs, sorted out-degrees 2,2,2,4,4,5, sorted in-degrees 2,2,2,4,4,5, no Hamilton cycle;
  g3: 18 arcs, sorted out-degrees 2,2,2,4,4,4, sorted in-degrees 2,2,2,4,4,4, no Hamilton cycle.

Conventions:
* A digraph on the vertex set {0, ..., n-1} is its set of arcs, a `Finset (Fin n × Fin n)`; the
  pair (u, v) is the arc from u to v (g1, g2, g3 are the lists of the question, copied in order;
  they have no loops and no repeated arcs).
* Strongly connected: every vertex is reachable from every vertex along arcs
  (`Relation.ReflTransGen` of the arc relation).
* `outSeq E` and `inSeq E` are the lists of all out-degrees and of all in-degrees, sorted in
  nondecreasing order (`List.insertionSort`); `dPlus E i` and `dMinus E i` are their i-th
  entries with the 1-based index of the source, d_1 <= ... <= d_n.
* The index i of the condition ranges over the integers 1 <= i with i < n/2, written 2 * i < n.
  For n = 6 these are i = 1 and i = 2.
* A (directed) Hamilton cycle is a cyclic arrangement f 0, f 1, ..., f (n-1) of all vertices,
  each exactly once (f bijective), with an arc from each one to the next and from the last to
  the first: `finRotate n` sends i to i + 1 and n - 1 to 0.
-/

namespace OMA.S_mo_369168

/-- Every vertex can be reached from every vertex along arcs. -/
def StronglyConnected {n : ℕ} (E : Finset (Fin n × Fin n)) : Prop :=
  ∀ u v : Fin n, Relation.ReflTransGen (fun a b => (a, b) ∈ E) u v

/-- The out-degree of `v`: the number of arcs leaving `v`. -/
def outDeg {n : ℕ} (E : Finset (Fin n × Fin n)) (v : Fin n) : ℕ :=
  (Finset.univ.filter fun w : Fin n => (v, w) ∈ E).card

/-- The in-degree of `v`: the number of arcs entering `v`. -/
def inDeg {n : ℕ} (E : Finset (Fin n × Fin n)) (v : Fin n) : ℕ :=
  (Finset.univ.filter fun w : Fin n => (w, v) ∈ E).card

/-- The out-degrees of all vertices in nondecreasing order. -/
def outSeq {n : ℕ} (E : Finset (Fin n × Fin n)) : List ℕ :=
  List.insertionSort (· ≤ ·) ((List.finRange n).map (outDeg E))

/-- The in-degrees of all vertices in nondecreasing order. -/
def inSeq {n : ℕ} (E : Finset (Fin n × Fin n)) : List ℕ :=
  List.insertionSort (· ≤ ·) ((List.finRange n).map (inDeg E))

/-- `d_i^+` for `1 ≤ i ≤ n`: the `i`-th smallest out-degree. -/
def dPlus {n : ℕ} (E : Finset (Fin n × Fin n)) (i : ℕ) : ℕ := (outSeq E).getD (i - 1) 0

/-- `d_i^-` for `1 ≤ i ≤ n`: the `i`-th smallest in-degree. -/
def dMinus {n : ℕ} (E : Finset (Fin n × Fin n)) (i : ℕ) : ℕ := (inSeq E).getD (i - 1) 0

/-- The degree sequence condition of the conjecture of Nash-Williams: for all `i < n/2`,
(i) `d_i^+ ≥ i + 1` or `d_{n-i}^- ≥ n - i`, and (ii) `d_i^- ≥ i + 1` or `d_{n-i}^+ ≥ n - i`. -/
def NashWilliamsCondition {n : ℕ} (E : Finset (Fin n × Fin n)) : Prop :=
  ∀ i : ℕ, 1 ≤ i → 2 * i < n →
    (i + 1 ≤ dPlus E i ∨ n - i ≤ dMinus E (n - i)) ∧
    (i + 1 ≤ dMinus E i ∨ n - i ≤ dPlus E (n - i))

/-- The digraph has a directed Hamilton cycle `f 0 → f 1 → ... → f (n-1) → f 0`. -/
def HasHamiltonCycle {n : ℕ} (E : Finset (Fin n × Fin n)) : Prop :=
  ∃ f : Fin n → Fin n, Function.Bijective f ∧ ∀ i : Fin n, (f i, f (finRotate n i)) ∈ E

/-- A counterexample to the conjecture: at least 3 vertices, strongly connected, the degree
sequence condition holds, and there is no directed Hamilton cycle. -/
def IsCounterexample {n : ℕ} (E : Finset (Fin n × Fin n)) : Prop :=
  3 ≤ n ∧ StronglyConnected E ∧ NashWilliamsCondition E ∧ ¬ HasHamiltonCycle E

/-- The digraph g1 of the question. -/
def g1 : Finset (Fin 6 × Fin 6) :=
  {(0, 3), (0, 4), (1, 3), (1, 5), (2, 4), (2, 5), (3, 0), (3, 1), (3, 4), (3, 5), (4, 1),
   (4, 2), (4, 3), (4, 5), (5, 0), (5, 2), (5, 3), (5, 4)}

/-- The digraph g2 of the question. -/
def g2 : Finset (Fin 6 × Fin 6) :=
  {(0, 2), (0, 3), (0, 4), (0, 5), (1, 3), (1, 4), (2, 0), (2, 4), (3, 0), (3, 1), (3, 4),
   (3, 5), (4, 0), (4, 3), (5, 0), (5, 1), (5, 2), (5, 3), (5, 4)}

/-- The digraph g3 of the question. -/
def g3 : Finset (Fin 6 × Fin 6) :=
  {(0, 2), (0, 3), (0, 4), (0, 5), (1, 2), (1, 5), (2, 0), (2, 1), (2, 4), (2, 5), (3, 1),
   (3, 5), (4, 1), (4, 2), (5, 0), (5, 1), (5, 2), (5, 3)}

/-- Q1: the three digraphs listed in the question are counterexamples to the conjecture of
Nash-Williams. -/
theorem main : IsCounterexample g1 ∧ IsCounterexample g2 ∧ IsCounterexample g3 := by
  sorry

end OMA.S_mo_369168
