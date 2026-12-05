import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H1_R2
import Mathlib

/-! STATUS: KNOWN

A four-term-progression-free set of integers with doubling at most four has
bounded cardinality. The qualitative theorem follows from Freiman modeling
and Szemerédi. This file proves it directly by tetrahedron removal in a
vertex set of linear size, with that size controlled by Mathlib's
Plünnecke–Ruzsa inequality. A singleton model then suffices in the target
of PR 43735, whose additional interval bounds are unnecessary here.

Frankl and Rödl proved the tetrahedron removal theorem. The removal
formalization below is the shared unsolved repository team's prior Lean
implementation of Tao's argument. Its source and detailed attribution
are preserved below. The bounded-doubling application is the present proof.
-/

section
/-!
STATUS: KNOWN

# The tetrahedron removal lemma for 3-uniform hypergraphs (4-partite form)

This is a formalization of a known theorem; nothing here is mathematically new.

Sources. The removal lemma for the tetrahedron `K_4^{(3)}` is due to P. Frankl and V. Rödl,
*Extremal problems on set systems*, Random Structures Algorithms 20 (2002) 131–164 (who
deduced Szemerédi's theorem for progressions of length four from it). The hypergraph
removal lemma in general is due to W. T. Gowers (*Quasirandomness, counting and regularity
for 3-uniform hypergraphs*, Combin. Probab. Comput. 15 (2006) 143–184; *Hypergraph
regularity and the multidimensional Szemerédi theorem*, Ann. of Math. 166 (2007) 897–946)
and, independently, to B. Nagle, V. Rödl, M. Schacht and J. Skokan (V. Rödl and J. Skokan,
*Regularity lemma for k-uniform hypergraphs*, Random Structures Algorithms 25 (2004) 1–42;
B. Nagle, V. Rödl and M. Schacht, *The counting lemma for regular k-uniform hypergraphs*,
Random Structures Algorithms 28 (2006) 113–179). The proof formalized here is that of
T. Tao, *A variant of the hypergraph removal lemma*, J. Combin. Theory Ser. A 113 (2006)
1257–1280, arXiv:math/0503572v2.

Informal statement (`OMA.Tetra.tetra_removal`). For every `ε > 0` there is `δ > 0` such
that for every finite type `V` and all sets `E₁, E₂, E₃, E₄` of ordered triples of `V`: if
at most `δ |V|⁴` quadruples `(x, y, z, w)` satisfy `(y, z, w) ∈ E₁`, `(x, z, w) ∈ E₂`,
`(x, y, w) ∈ E₃` and `(x, y, z) ∈ E₄`, then there are subsets `Fᵢ ⊆ Eᵢ` with
`|E₁ ∖ F₁| + |E₂ ∖ F₂| + |E₃ ∖ F₃| + |E₄ ∖ F₄| ≤ ε |V|³` and with no such quadruple for the
`Fᵢ`. The four vertex classes are all equal to `V`, the faces are arbitrary sets of ordered
triples (no symmetry is assumed), and `δ` is only shown to exist: no bound is extracted.
Tao's Theorem 1.13 also bounds the complexity of the retained sets; that additional
conclusion (his variant) is not formalized, only the classical removal statement.
The statement is not an upstream formal-conjectures declaration; it is hypothesis H1 of a
reduction posted by another participant in the Left to Solve tree of Erdős problem 142
(recorded in this repository's TARGETS.md as Solymosi's derivation of Szemerédi's theorem
for four-term progressions; the reduction itself was not examined here), copied verbatim.
That reduction was closed without merging on 28 November 2026.

Proof (Tao's, specialised to four parts and 3-uniform). What was read: Tao's paper in TeX
source (arXiv v2, whose numbering is used throughout this file): Section 1 by the agent that
drafted the first version of the plan; Sections 2 to 4 completely by the lead and by the
first reviewer (Lemma 2.4 energy increment, Lemma 2.5 dichotomy, Lemma 2.6 preliminary
regularity, Lemma 2.9 full regularity, Definition 3.1 good atoms, Lemma 3.3 most atoms are
good, Lemma 3.4 counting lemma, the proof of Theorem 1.13, and Section 4, the counting
lemma through hypergraph bundles). Not read: the papers of Frankl–Rödl, Gowers, Nagle–Rödl–Schacht and Rödl–Skokan
(cited for credit only, bibliographic data checked against publisher pages). The route is
Tao's. The specialisation, the definitions, the decomposition into 46 lemmas and all Lean
proofs are this repository's own work, produced by a team of AI agents (a lead that wrote
and tested the statements, 28 lemma workers, two reviewers) on 28 and 29 November 2026; no
existing formalization was consulted. On a finite type Tao's sigma-algebras become
colourings into `ℕ`, and his growth function and hierarchy of constants become explicit
thresholds. The chain:

* Toolkit: the normalised mean `ex`, the conditional expectation `cexp` on colour classes,
  the energy `en`; Pythagoras (`en_pyth`) and the energy increment (`inc`, Tao Lemma 2.4).
* Abstract strong regularity (`dich`, `asr`: Tao Lemmas 2.5 and 2.6 for an abstract
  system of states with energies), instantiated twice: `sr3` (the four faces against pair
  colourings) and `sr2` (every pair colour class against vertex colourings), combined in
  `reg` (Tao Lemma 2.9; the levels 1 and 0 of his hierarchy are trivial here).
* Counting: at order 2 for an arbitrary directed graph without opposite edges (`cnt2`,
  where the Cauchy–Schwarz doubling is trivial), at order 3 for the tetrahedron (`cnt3`),
  where the one real Cauchy–Schwarz step (`cnt3_b`) produces the count of `K_4` with one
  vertex doubled (`dbl_hom`), estimated again by `cnt2` (`order2_est`).
* Good cells: `cost3`, `cost2`, `cost1`, `cost_face` (few triples lie over bad cells, Tao
  Lemma 3.3), `bridge2`, `bridge3` (a good cell has Tao's decomposition `1 = p + b + c`),
  `cell` (a good cell contains at least `τ₃⁴ τ₂⁶ τ₁⁴ / 4` of all quadruples as tetrahedra).
* `removal_fin` chooses the parameters (`τ₃ = ε/32`, `σ₃ = τ₃⁸/4096`, and so on) and
  `conv` translates to the statement above.

Checks. Before any proof was written, every lemma statement was tested by computer: the
index conventions exactly in Lean over `ℚ` on `Fin 2` and `Fin 3`, the inequalities by
randomized and adversarial search on vertex sets of size at most 4 (no violation; negative
controls fail as they should). An independent reviewer agent, given only the statements
and Tao's source, then tried to refute them with its own models (no false statement, no
gap; strongest objection: the orientation of the adjacency accessor for coordinates above
the doubled vertex could be reversed; settled by an exact check in which the reversed
variant fails). No worker reported a false statement, and no statement was changed after
the workers started. The scripts and the working files are not part of this repository
(they are in the working directory of the team, `open-math-agents/.oma/scratch/big/tetra`).
Final review (29 November 2026; internal: a fresh reviewer agent given only this file, the
statement and Tao's source). It rebuilt the file (no errors, no warnings, the three standard
axioms, also for fourteen intermediate lemmas), replayed the compiled file with `leanchecker`,
showed that the type of `tetra_removal` is syntactically equal to the required statement,
proved in a scratch copy that the statement is not vacuous (any `δ` serving `ε = 1/2` is
below `1`), scanned the environment (445 constants, no axiom, no opaque constant, no
instance, no notation or option), and spot-checked the chain against Tao. Verdict: the theorem
and its statement could not be falsified. Strongest objection: the references to Tao's
lemma and equation numbers in the header and docstrings disagreed with arXiv v2 (three
lemma numbers and seven equation citations, taken over unchecked from the first draft of
the plan), which undermined the traceability of the claim that the route is Tao's.
Disposition: accepted; all were recounted from the TeX source (one shared counter per
section; equations numbered consecutively) and corrected, in comments only, no Lean
declaration changed. Also accepted: the header now says that Tao's additional complexity
bound is not formalized and that Mathlib has a basic `Hypergraph` definition. Not checked
by the final reviewer: the proof bodies line by line (it relied on the kernel), the
process claims of this header (tests, numbers of agents, dates), the cited papers other
than Tao's, and the Left to Solve reduction. The corrected file was rebuilt after the
review; the comment corrections themselves were not reviewed again.

Prior formalizations (searched on 28 November 2026 by the agent that assessed feasibility
and again on 29 November 2026 with three web queries; a search, not an exhaustive audit of
repositories): none found for the hypergraph removal lemma, the tetrahedron removal lemma,
or regularity and counting for 3-uniform hypergraphs, in Lean, Isabelle, Coq or HOL.
Mathlib has Szemerédi's regularity lemma for graphs, the triangle removal lemma and a basic
`Hypergraph` definition; no hypergraph regularity, counting or removal.
Repeat the search before any public claim of a first formalization.

Axioms: `propext`, `Classical.choice`, `Quot.sound` (see the last line).
-/

namespace OMA.Tetra

open Finset

/-! ### Definitions -/

section Basic

variable {Ω : Type}

/-- The normalised mean of `f` over a finite type (`0` if the type is empty). -/
noncomputable def ex [Fintype Ω] (f : Ω → ℝ) : ℝ := (∑ x, f x) / (Fintype.card Ω : ℝ)

/-- Conditional expectation of `f` with respect to the partition into colour classes of `c`:
the mean of `f` over the class of `x`. The class of `x` contains `x`, so there is no division by
zero. -/
noncomputable def cexp [Fintype Ω] (c : Ω → ℕ) (f : Ω → ℝ) (x : Ω) : ℝ :=
  (∑ y ∈ univ.filter (fun y => c y = c x), f y) /
    ((univ.filter (fun y => c y = c x)).card : ℝ)

/-- The energy (index) of `f` with respect to the colouring `c`. -/
noncomputable def en [Fintype Ω] (c : Ω → ℕ) (f : Ω → ℝ) : ℝ := ex (fun x => (cexp c f x) ^ 2)

/-- The real-valued indicator of a finite set. -/
def ind [DecidableEq Ω] (S : Finset Ω) (x : Ω) : ℝ := if x ∈ S then 1 else 0

/-- The colour class `{x | c x = j}`. -/
def cls [Fintype Ω] (c : Ω → ℕ) (j : ℕ) : Finset Ω := univ.filter (fun x => c x = j)

end Basic

section Tetra

variable {V : Type}

/-- The colouring of pairs induced by two vertex colourings. -/
def pcol (q r : V → ℕ) (t : V × V) : ℕ := Nat.pair (q t.1) (r t.2)

/-- The colouring of triples `(u, v, w)` induced by colourings `p` of `(u, v)`, `q` of `(u, w)`
and `r` of `(v, w)`. -/
def tcol (p q r : V × V → ℕ) (t : V × V × V) : ℕ :=
  Nat.pair (p (t.1, t.2.1)) (Nat.pair (q (t.1, t.2.2)) (r (t.2.1, t.2.2)))

/-- The triple of face `i` of a point configuration: the coordinates other than `i`, in
increasing order. -/
def tr (i : Fin 4) (x : Fin 4 → V) : V × V × V :=
  (x (i.succAbove 0), x (i.succAbove 1), x (i.succAbove 2))

/-- The point configuration with the vertex `u` at coordinate `i` and the triple `t` on face
`i`. -/
def cfg (i : Fin 4) (u : V) (t : V × V × V) : Fin 4 → V :=
  Fin.insertNth (α := fun _ => V) i u ![t.1, t.2.1, t.2.2]

/-- The colouring of the triples of face `i` induced by the pair colourings `P`
(Tao: the join of the three `B_f`, `f` in the skeleton of `e`). -/
def tc (P : Fin 4 → Fin 4 → V × V → ℕ) (i : Fin 4) : V × V × V → ℕ :=
  tcol (P (i.succAbove 0) (i.succAbove 1)) (P (i.succAbove 0) (i.succAbove 2))
    (P (i.succAbove 1) (i.succAbove 2))

/-- The colouring of the pairs (coordinate `a`, coordinate `b`) induced by the vertex colourings
`Q`. -/
def pc (Q : Fin 4 → V → ℕ) (a b : Fin 4) : V × V → ℕ := pcol (Q a) (Q b)

/-- The cell colouring of the triples of face `i`: pair colours and vertex colours
(Tao: the join of all `B_f`, `f` a proper subset of `e`). -/
def cellc (P : Fin 4 → Fin 4 → V × V → ℕ) (Q : Fin 4 → V → ℕ) (i : Fin 4) (t : V × V × V) : ℕ :=
  Nat.pair (tc P i t)
    (Nat.pair (Q (i.succAbove 0) t.1) (Nat.pair (Q (i.succAbove 1) t.2.1) (Q (i.succAbove 2) t.2.2)))

variable [Fintype V] [DecidableEq V]

/-- Level 3 of the regularity lemma (Tao (22), (23) for `j = d = 3`): `P'` refines `P`, the
energies of the four faces grow by at most `gap` from `P` to `P'`, and each face is `η`-uniform
with respect to the fine pair colourings against arbitrary sets of pairs. -/
structure Reg3 (E : Fin 4 → Finset (V × V × V)) (P P' : Fin 4 → Fin 4 → V × V → ℕ)
    (gap η : ℝ) : Prop where
  refines : ∀ a b t t', P' a b t = P' a b t' → P a b t = P a b t'
  gap_le : ∀ i, en (tc P' i) (ind (E i)) ≤ en (tc P i) (ind (E i)) + gap
  disc_le : ∀ i (S₁ S₂ S₃ : Finset (V × V)),
    |ex (fun t : V × V × V => (ind (E i) t - cexp (tc P' i) (ind (E i)) t) *
      (ind S₁ (t.1, t.2.1) * ind S₂ (t.1, t.2.2) * ind S₃ (t.2.1, t.2.2)))| ≤ η

/-- Level 2 of the regularity lemma (Tao (22), (23) for `j = 2`): the same for every colour class
of every coarse pair colouring `P a b`, `a < b`, against the vertex colourings `Q` (coarse) and
`Q'` (fine). -/
structure Reg2 (P : Fin 4 → Fin 4 → V × V → ℕ) (Q Q' : Fin 4 → V → ℕ) (gap η : ℝ) : Prop where
  refines : ∀ a v v', Q' a v = Q' a v' → Q a v = Q a v'
  gap_le : ∀ a b, a < b → ∀ j : ℕ,
    en (pc Q' a b) (ind (cls (P a b) j)) ≤ en (pc Q a b) (ind (cls (P a b) j)) + gap
  disc_le : ∀ a b, a < b → ∀ (j : ℕ) (S₁ S₂ : Finset V),
    |ex (fun t : V × V => (ind (cls (P a b) j) t - cexp (pc Q' a b) (ind (cls (P a b) j)) t) *
      (ind S₁ t.1 * ind S₂ t.2))| ≤ η

/-- Tao's `b_e` for a face: fine minus coarse conditional expectation of `E i`. -/
noncomputable def b3 (E : Fin 4 → Finset (V × V × V)) (P P' : Fin 4 → Fin 4 → V × V → ℕ)
    (i : Fin 4) (t : V × V × V) : ℝ :=
  cexp (tc P' i) (ind (E i)) t - cexp (tc P i) (ind (E i)) t

/-- Tao's `b_e` for the colour class `j` of the pair colouring `P a b`. -/
noncomputable def b2 (P : Fin 4 → Fin 4 → V × V → ℕ) (Q Q' : Fin 4 → V → ℕ) (a b : Fin 4) (j : ℕ)
    (t : V × V) : ℝ :=
  cexp (pc Q' a b) (ind (cls (P a b) j)) t - cexp (pc Q a b) (ind (cls (P a b) j)) t

/-- The triple `t` of face `i` is good (Tao (28), (29) for `j = 3`): `E i` has density at least
`τ` on the triad of pair cells of `t`, and the mean of `b3 ^ 2` over the cell of `t` is at most
`σ`. -/
def Good3 (E : Fin 4 → Finset (V × V × V)) (P P' : Fin 4 → Fin 4 → V × V → ℕ) (Q : Fin 4 → V → ℕ)
    (τ σ : ℝ) (i : Fin 4) (t : V × V × V) : Prop :=
  τ ≤ cexp (tc P i) (ind (E i)) t ∧ cexp (cellc P Q i) (fun s => (b3 E P P' i s) ^ 2) t ≤ σ

/-- The pair `t` (coordinates `a < b`) is good (Tao (28), (29) for `j = 2`): its pair cell has
density at least `τ` on the product of the vertex cells of `t`, and the mean of `b2 ^ 2` over
that product is at most `σ`. -/
def Good2 (P : Fin 4 → Fin 4 → V × V → ℕ) (Q Q' : Fin 4 → V → ℕ) (τ σ : ℝ) (a b : Fin 4)
    (t : V × V) : Prop :=
  τ ≤ cexp (pc Q a b) (ind (cls (P a b) (P a b t))) t ∧
    cexp (pc Q a b) (fun s => (b2 P Q Q' a b (P a b t) s) ^ 2) t ≤ σ

/-- The vertex `v` (coordinate `a`) is good (Tao (28) for `j = 1`): its cell has density at
least `τ`. -/
def Good1 (Q : Fin 4 → V → ℕ) (τ : ℝ) (a : Fin 4) (v : V) : Prop :=
  τ ≤ ex (ind (cls (Q a) (Q a v)))

open Classical in
/-- The bad triples of `E i`. -/
noncomputable def Bad3 (E : Fin 4 → Finset (V × V × V)) (P P' : Fin 4 → Fin 4 → V × V → ℕ)
    (Q : Fin 4 → V → ℕ) (τ σ : ℝ) (i : Fin 4) : Finset (V × V × V) :=
  (E i).filter (fun t => ¬ Good3 E P P' Q τ σ i t)

open Classical in
/-- The bad pairs at the coordinates `a`, `b`. -/
noncomputable def Bad2 (P : Fin 4 → Fin 4 → V × V → ℕ) (Q Q' : Fin 4 → V → ℕ) (τ σ : ℝ)
    (a b : Fin 4) : Finset (V × V) :=
  univ.filter (fun t => ¬ Good2 P Q Q' τ σ a b t)

open Classical in
/-- The bad vertices at the coordinate `a`. -/
noncomputable def Bad1 (Q : Fin 4 → V → ℕ) (τ : ℝ) (a : Fin 4) : Finset V :=
  univ.filter (fun v => ¬ Good1 Q τ a v)

open Classical in
/-- The retained triples of face `i`: the triples of `E i` that are good, all of whose three pairs
are good and all of whose three vertices are good. -/
noncomputable def Fg (E : Fin 4 → Finset (V × V × V)) (P P' : Fin 4 → Fin 4 → V × V → ℕ)
    (Q Q' : Fin 4 → V → ℕ) (τ₁ τ₂ τ₃ σ₂ σ₃ : ℝ) (i : Fin 4) : Finset (V × V × V) :=
  (E i).filter (fun t => Good3 E P P' Q τ₃ σ₃ i t ∧
    (Good2 P Q Q' τ₂ σ₂ (i.succAbove 0) (i.succAbove 1) (t.1, t.2.1) ∧
      Good2 P Q Q' τ₂ σ₂ (i.succAbove 0) (i.succAbove 2) (t.1, t.2.2) ∧
      Good2 P Q Q' τ₂ σ₂ (i.succAbove 1) (i.succAbove 2) (t.2.1, t.2.2)) ∧
    (Good1 Q τ₁ (i.succAbove 0) t.1 ∧ Good1 Q τ₁ (i.succAbove 1) t.2.1 ∧
      Good1 Q τ₁ (i.succAbove 2) t.2.2))

/-- The vertex cells of a point configuration. -/
def Xc (Q : Fin 4 → V → ℕ) (x : Fin 4 → V) (a : Fin 4) : Finset V := cls (Q a) (Q a (x a))

/-- The pair cells of a point configuration (meaningful for `a < b`). -/
def Gc (P : Fin 4 → Fin 4 → V × V → ℕ) (x : Fin 4 → V) (a b : Fin 4) : Finset (V × V) :=
  cls (P a b) (P a b (x a, x b))

/-- Normalised number of homomorphic copies of the directed graph `Γ` on the index type `K` in
the vertex sets `X k` and the pair sets `G k l`. -/
noncomputable def hom2 {K : Type} [Fintype K] [DecidableEq K] (Γ : Finset (K × K))
    (X : K → Finset V) (G : K → K → Finset (V × V)) : ℝ :=
  ex (fun x : K → V => (∏ k, ind (X k) (x k)) * ∏ e ∈ Γ, ind (G e.1 e.2) (x e.1, x e.2))

/-- The graph on `K` pulled back from the complete graph on `Fin 4` along `φ`: `k` and `l` are
joined (as the ordered pair `(k, l)`) when `φ k < φ l`. -/
def KK {K : Type} [Fintype K] [DecidableEq K] (φ : K → Fin 4) : Finset (K × K) :=
  univ.filter (fun e => φ e.1 < φ e.2)

/-- `hom2` of the pulled back graph in the pulled back cells. -/
noncomputable def homp {K : Type} [Fintype K] [DecidableEq K] (φ : K → Fin 4)
    (X : Fin 4 → Finset V) (G : Fin 4 → Fin 4 → Finset (V × V)) : ℝ :=
  hom2 (KK φ) (fun k => X (φ k)) (fun k l => G (φ k) (φ l))

/-- The projection of the doubled vertex set: `none` is the second copy of the vertex `i`. -/
def dbl (i : Fin 4) (o : Option (Fin 4)) : Fin 4 := o.elim i id

/-- The weight of a point configuration in the cells `X`, `G`: all four vertex indicators and all
six pair indicators. `ex (w4 X G) = homp id X G` by definition. -/
def w4 (X : Fin 4 → Finset V) (G : Fin 4 → Fin 4 → Finset (V × V)) (x : Fin 4 → V) : ℝ :=
  (∏ k, ind (X k) (x k)) * ∏ e ∈ KK (id : Fin 4 → Fin 4), ind (G e.1 e.2) (x e.1, x e.2)

/-- The weight of a triple of face `i`: three vertex indicators and three pair indicators. -/
def triw (X : Fin 4 → Finset V) (G : Fin 4 → Fin 4 → Finset (V × V)) (i : Fin 4)
    (t : V × V × V) : ℝ :=
  ind (X (i.succAbove 0)) t.1 * ind (X (i.succAbove 1)) t.2.1 * ind (X (i.succAbove 2)) t.2.2 *
    (ind (G (i.succAbove 0) (i.succAbove 1)) (t.1, t.2.1) *
      ind (G (i.succAbove 0) (i.succAbove 2)) (t.1, t.2.2) *
      ind (G (i.succAbove 1) (i.succAbove 2)) (t.2.1, t.2.2))

/-- The indicator that `u` at coordinate `a` and `v` at coordinate `b` are joined in the pair
cells, whichever of `a`, `b` is smaller. -/
def adj (G : Fin 4 → Fin 4 → Finset (V × V)) (a b : Fin 4) (u v : V) : ℝ :=
  if a < b then ind (G a b) (u, v) else ind (G b a) (v, u)

/-- The normalised number of extensions of a triple of face `i` by a vertex at coordinate `i`. -/
noncomputable def lnk (X : Fin 4 → Finset V) (G : Fin 4 → Fin 4 → Finset (V × V)) (i : Fin 4)
    (t : V × V × V) : ℝ :=
  ex (fun u : V => ind (X i) u *
    (adj G (i.succAbove 0) i t.1 u * adj G (i.succAbove 1) i t.2.1 u *
      adj G (i.succAbove 2) i t.2.2 u))

/-- Tao's decomposition `1_A = p + b + c` (his (30) to (33)) for the pair cells `G a b`, `a < b`,
inside the vertex cells `X`: `b` is small in mean square on `X a × X b`, `c` is uniformly small
against products of sets. -/
structure Dec2 (X : Fin 4 → Finset V) (G : Fin 4 → Fin 4 → Finset (V × V)) (p : Fin 4 → Fin 4 → ℝ)
    (bf cf : Fin 4 → Fin 4 → V × V → ℝ) (σ η : ℝ) : Prop where
  p_nonneg : ∀ a b, a < b → 0 ≤ p a b
  p_le_one : ∀ a b, a < b → p a b ≤ 1
  dec : ∀ a b, a < b → ∀ u ∈ X a, ∀ v ∈ X b,
    ind (G a b) (u, v) = p a b + bf a b (u, v) + cf a b (u, v)
  bsmall : ∀ a b, a < b →
    ex (fun t : V × V => (bf a b t) ^ 2 * (ind (X a) t.1 * ind (X b) t.2)) ≤
      σ * (ex (ind (X a)) * ex (ind (X b)))
  csmall : ∀ a b, a < b → ∀ S₁ S₂ : Finset V,
    |ex (fun t : V × V => cf a b t * (ind S₁ t.1 * ind S₂ t.2))| ≤ η

/-- Tao's decomposition `1_E = p + b + c` for the four faces inside the cells `X`, `G`. -/
structure Dec3 (X : Fin 4 → Finset V) (G : Fin 4 → Fin 4 → Finset (V × V))
    (E : Fin 4 → Finset (V × V × V)) (p : Fin 4 → ℝ) (bf cf : Fin 4 → V × V × V → ℝ)
    (σ η : ℝ) : Prop where
  p_nonneg : ∀ i, 0 ≤ p i
  p_le_one : ∀ i, p i ≤ 1
  dec : ∀ i (t : V × V × V), (t.1, t.2.1) ∈ G (i.succAbove 0) (i.succAbove 1) →
    (t.1, t.2.2) ∈ G (i.succAbove 0) (i.succAbove 2) →
    (t.2.1, t.2.2) ∈ G (i.succAbove 1) (i.succAbove 2) →
    ind (E i) t = p i + bf i t + cf i t
  bsmall : ∀ i, ex (fun t => (bf i t) ^ 2 * triw X G i t) ≤ σ * ex (triw X G i)
  csmall : ∀ i (S₁ S₂ S₃ : Finset (V × V)),
    |ex (fun t : V × V × V => cf i t *
      (ind S₁ (t.1, t.2.1) * ind S₂ (t.1, t.2.2) * ind S₃ (t.2.1, t.2.2)))| ≤ η

end Tetra

/-- An abstract regularisation system (the setting of Tao's Lemmas 2.4 to 2.6): states `a : α`
(tuples of partitions) with a size `κ`, a refinement preorder `R`, finitely many energies `En s`
with values in `[0, 1]`, monotone under refinement, and a predicate `Bad s a δ` (the discrepancy
of test object `s` at state `a` exceeds `δ`) such that a bad state can be refined, at most
doubling `κ`, with an energy increment `δ ^ 2`. -/
structure RegSys {α ι : Type} (κ : α → ℕ) (R : α → α → Prop) (En : ι → α → ℝ)
    (Bad : ι → α → ℝ → Prop) : Prop where
  refl : ∀ a, R a a
  trans : ∀ a b c, R a b → R b c → R a c
  en_nonneg : ∀ s a, 0 ≤ En s a
  en_le_one : ∀ s a, En s a ≤ 1
  en_mono : ∀ s a b, R a b → En s a ≤ En s b
  incr : ∀ s a (δ : ℝ), 0 < δ → Bad s a δ → ∃ b, R a b ∧ κ b ≤ 2 * κ a ∧ En s a + δ ^ 2 ≤ En s b

/-- The removal lemma in the internal form: faces indexed by `Fin 4`, tetrahedra counted by
`ex`. -/
def RemovalFin : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (E : Fin 4 → Finset (V × V × V)),
      ex (fun y : Fin 4 → V => ∏ i, ind (E i) (tr i y)) ≤ δ →
        ∃ F : Fin 4 → Finset (V × V × V), (∀ i, F i ⊆ E i) ∧
          (∀ i, (((E i \ F i).card : ℕ) : ℝ) ≤ ε / 4 * (Fintype.card V : ℝ) ^ 3) ∧
          ∀ y : Fin 4 → V, ¬ ∀ i, tr i y ∈ F i

/-- The target statement. -/
def Target : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (E₁ E₂ E₃ E₄ : Finset (V × V × V)),
      ((univ.filter fun q : V × V × V × V =>
          (q.2.1, q.2.2.1, q.2.2.2) ∈ E₁ ∧ (q.1, q.2.2.1, q.2.2.2) ∈ E₂ ∧
            (q.1, q.2.1, q.2.2.2) ∈ E₃ ∧ (q.1, q.2.1, q.2.2.1) ∈ E₄).card : ℝ)
          ≤ δ * (Fintype.card V : ℝ) ^ 4 →
        ∃ F₁ ⊆ E₁, ∃ F₂ ⊆ E₂, ∃ F₃ ⊆ E₃, ∃ F₄ ⊆ E₄,
          (((E₁ \ F₁).card + (E₂ \ F₂).card + (E₃ \ F₃).card + (E₄ \ F₄).card : ℕ) : ℝ)
              ≤ ε * (Fintype.card V : ℝ) ^ 3 ∧
            ∀ x y z w : V, ¬ ((y, z, w) ∈ F₁ ∧ (x, z, w) ∈ F₂ ∧ (x, y, w) ∈ F₃ ∧ (x, y, z) ∈ F₄)

/-- The face `i` of `cfg i u t` is `t`. -/
theorem tr_cfg {V : Type} (i : Fin 4) (u : V) (t : V × V × V) : tr i (cfg i u t) = t := by
  simp [tr, cfg, Fin.insertNth_apply_succAbove]

/-- The coordinate `i` of `cfg i u t` is `u`. -/
theorem cfg_same {V : Type} (i : Fin 4) (u : V) (t : V × V × V) : cfg i u t i = u := by
  simp [cfg]

/-! ### Layer A: toolkit for `ex`, `cexp`, `en` -/

/-! `ex_equiv` (helpers `TEQ_*`). The mean is invariant under a bijection. -/
section TEQ

lemma ex_equiv {α β : Type} [Fintype α] [Fintype β] (e : α ≃ β) (f : β → ℝ) :
    ex (fun a => f (e a)) = ex f := by
  unfold ex
  rw [Equiv.sum_comp e f, Fintype.card_congr e]

end TEQ

/-! `ex_prod` (helpers `TPR_*`). Fubini for a product type. -/
section TPR

lemma ex_prod {α β : Type} [Fintype α] [Fintype β] (f : α × β → ℝ) :
    ex f = ex (fun a => ex (fun b => f (a, b))) := by
  unfold ex
  rw [Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul, ← Finset.sum_div, div_div,
    mul_comm (Fintype.card β : ℝ)]

end TPR

/-! `ex_pi_prod` (helpers `TPI_*`). The mean over `K → V` of a product of functions of single
coordinates is the product of the means. -/
section TPI

lemma ex_pi_prod {K V : Type} [Fintype K] [DecidableEq K] [Fintype V] (f : K → V → ℝ) :
    ex (fun x : K → V => ∏ k, f k (x k)) = ∏ k, ex (f k) := by
  unfold ex
  rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.prod_sum,
    Fintype.card_fun, Nat.cast_pow]

end TPI

/-! `ex_update_pair` (helpers `TUP_*`). Resampling two coordinates of a configuration does not
change the mean (true for `k = l` as well). -/
section TUP

/-- Resampling the coordinate `k` is a bijection of `(K → V) × V`. -/
def TUP_swap {K V : Type} [DecidableEq K] (k : K) : (K → V) × V ≃ (K → V) × V where
  toFun p := (Function.update p.1 k p.2, p.1 k)
  invFun p := (Function.update p.1 k p.2, p.1 k)
  left_inv p := by simp
  right_inv p := by simp

/-- One-coordinate version: resampling one coordinate does not change the mean. -/
lemma TUP_one {K V : Type} [Fintype K] [DecidableEq K] [Fintype V] (k : K)
    (G : (K → V) → ℝ) :
    ex G = ex (fun x : K → V => ex (fun u : V => G (Function.update x k u))) := by
  rw [← ex_prod (fun p : (K → V) × V => G (Function.update p.1 k p.2))]
  rcases isEmpty_or_nonempty V with hV | hV
  · have : IsEmpty (K → V) := ⟨fun x => hV.false (x k)⟩
    simp [ex]
  · have hsum : (∑ p : (K → V) × V, G (Function.update p.1 k p.2))
        = ∑ p : (K → V) × V, G p.1 :=
      Fintype.sum_equiv (TUP_swap k) _ _ (fun p => rfl)
    have hc : (Fintype.card V : ℝ) ≠ 0 := by
      exact_mod_cast (Fintype.card_pos (α := V)).ne'
    unfold ex
    rw [hsum, Fintype.sum_prod_type, Fintype.card_prod]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_mul]
    rw [← Finset.mul_sum, mul_comm (Fintype.card (K → V) : ℝ),
      mul_div_mul_left _ _ hc]

lemma ex_update_pair {K V : Type} [Fintype K] [DecidableEq K] [Fintype V] (k l : K)
    (F : (K → V) → ℝ) :
    ex F = ex (fun x : K → V =>
      ex (fun t : V × V => F (Function.update (Function.update x k t.1) l t.2))) := by
  have h1 : (fun x : K → V =>
      ex (fun t : V × V => F (Function.update (Function.update x k t.1) l t.2)))
      = fun x : K → V => ex (fun a : V =>
          (fun y : K → V => ex (fun b : V => F (Function.update y l b)))
            (Function.update x k a)) := by
    funext x
    exact ex_prod _
  rw [h1, ← TUP_one k (fun y : K → V => ex (fun b : V => F (Function.update y l b))),
    ← TUP_one l F]

end TUP

/-! `ex_cs` (helpers `TCS_*`). Cauchy-Schwarz for means. -/
section TCS

lemma ex_cs {Ω : Type} [Fintype Ω] (f g : Ω → ℝ) :
    (ex (fun x => f x * g x)) ^ 2 ≤ ex (fun x => (f x) ^ 2) * ex (fun x => (g x) ^ 2) := by
  unfold ex
  rw [div_pow, div_mul_div_comm, ← sq]
  exact div_le_div_of_nonneg_right (Finset.sum_mul_sq_le_sq_mul_sq _ _ _) (sq_nonneg _)

end TCS

/-! `cexp_congr` (helpers `TKA_*`). `cexp c f` is constant on colour classes. -/
section TKA

lemma cexp_congr {Ω : Type} [Fintype Ω] (c : Ω → ℕ) (f : Ω → ℝ) {x y : Ω} (h : c x = c y) :
    cexp c f x = cexp c f y := by
  unfold cexp
  rw [h]

end TKA

/-! `ex_cexp_mul` (helpers `TKB_*`). Conditional expectation is self-adjoint against functions that
are constant on colour classes: `E(E(f|c) g) = E(f g)`. -/
section TKB

lemma TKB_sum {Ω : Type} [Fintype Ω] (c : Ω → ℕ) (f g : Ω → ℝ)
    (hg : ∀ x y, c x = c y → g x = g y) :
    ∑ x, cexp c f x * g x = ∑ x, f x * g x := by
  classical
  set n : Ω → ℝ := fun x => ((univ.filter (fun y => c y = c x)).card : ℝ) with hn
  have hncongr : ∀ x y, c x = c y → n x = n y := by
    intro x y hxy
    simp only [hn, hxy]
  have hnpos : ∀ x, 0 < n x := by
    intro x
    simp only [hn]
    exact_mod_cast Finset.card_pos.mpr ⟨x, by simp⟩
  have key : ∀ x, cexp c f x * g x =
      ∑ y, if c x = c y then f y * g y / n y else 0 := by
    intro x
    unfold cexp
    rw [Finset.sum_div, Finset.sum_mul, Finset.sum_filter]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    by_cases hxy : c y = c x
    · rw [if_pos hxy, if_pos hxy.symm, hg x y hxy.symm]
      have e := hncongr x y hxy.symm
      simp only [hn] at e ⊢
      rw [← e]
      ring
    · rw [if_neg hxy, if_neg (fun e => hxy e.symm)]
  rw [Finset.sum_congr rfl (fun x _ => key x), Finset.sum_comm]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hcard : ((univ.filter (fun x => c x = c y)).card : ℝ) = n y := rfl
  rw [hcard]
  field_simp [(hnpos y).ne']

lemma ex_cexp_mul {Ω : Type} [Fintype Ω] (c : Ω → ℕ) (f g : Ω → ℝ)
    (hg : ∀ x y, c x = c y → g x = g y) :
    ex (fun x => cexp c f x * g x) = ex (fun x => f x * g x) := by
  unfold ex
  rw [TKB_sum c f g hg]

end TKB

/-! `cexp_mem_Icc` (helpers `TKC_*`). A mean of values in `[lo, hi]` lies in `[lo, hi]`. -/
section TKC

lemma cexp_mem_Icc {Ω : Type} [Fintype Ω] (c : Ω → ℕ) (f : Ω → ℝ) (lo hi : ℝ)
    (h : ∀ x, lo ≤ f x ∧ f x ≤ hi) (x : Ω) :
    lo ≤ cexp c f x ∧ cexp c f x ≤ hi := by
  unfold cexp
  set s := univ.filter (fun y => c y = c x) with hs
  have hx : x ∈ s := by simp [hs]
  have hpos : (0 : ℝ) < (s.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr ⟨x, hx⟩
  constructor
  · rw [le_div_iff₀ hpos]
    have h1 : ∑ y ∈ s, lo ≤ ∑ y ∈ s, f y := Finset.sum_le_sum (fun y _ => (h y).1)
    simpa [Finset.sum_const, nsmul_eq_mul, mul_comm] using h1
  · rw [div_le_iff₀ hpos]
    have h1 : ∑ y ∈ s, f y ≤ ∑ y ∈ s, hi := Finset.sum_le_sum (fun y _ => (h y).2)
    simpa [Finset.sum_const, nsmul_eq_mul, mul_comm] using h1

end TKC

/-! `cexp_nonneg` (helpers `TKJ_*`). A mean of non-negative values is non-negative (no upper bound
needed). -/
section TKJ

lemma cexp_nonneg {Ω : Type} [Fintype Ω] (c : Ω → ℕ) (f : Ω → ℝ) (h : ∀ x, 0 ≤ f x) (x : Ω) :
    0 ≤ cexp c f x := by
  unfold cexp
  exact div_nonneg (Finset.sum_nonneg (fun y _ => h y)) (Nat.cast_nonneg _)

end TKJ

/-! `en_pyth` (helpers `TKD_*`). Pythagoras (Tao (9)): if `c'` refines `c` then `en c' f = en c f +
E((E(f|c') - E(f|c))^2)`. -/
section TKD

lemma en_pyth {Ω : Type} [Fintype Ω] (c c' : Ω → ℕ) (f : Ω → ℝ)
    (href : ∀ x y, c' x = c' y → c x = c y) :
    en c' f = en c f + ex (fun x => (cexp c' f x - cexp c f x) ^ 2) := by
  have h1 := ex_cexp_mul c' f (cexp c f)
    (fun x y hxy => cexp_congr c f (href x y hxy))
  have h2 := ex_cexp_mul c f (cexp c f) (fun x y hxy => cexp_congr c f hxy)
  unfold en ex at *
  beta_reduce at *
  have hs : ∑ x, (cexp c' f x - cexp c f x) ^ 2 =
      ∑ x, cexp c' f x ^ 2 - 2 * ∑ x, cexp c' f x * cexp c f x +
        ∑ x, cexp c f x * cexp c f x := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun x _ => by ring)
  have hsq : ∑ x, cexp c f x ^ 2 = ∑ x, cexp c f x * cexp c f x :=
    Finset.sum_congr rfl (fun x _ => by ring)
  rw [hs, hsq, add_div, sub_div, mul_div_assoc, h1, h2]
  ring

end TKD

/-! `en_mem_Icc` (helpers `TKE_*`). The energy of a function with values in `[0, 1]` lies in `[0,
1]`. -/
section TKE

lemma en_mem_Icc {Ω : Type} [Fintype Ω] (c : Ω → ℕ) (f : Ω → ℝ) (h : ∀ x, 0 ≤ f x ∧ f x ≤ 1) :
    0 ≤ en c f ∧ en c f ≤ 1 := by
  have hb : ∀ x, 0 ≤ (cexp c f x) ^ 2 ∧ (cexp c f x) ^ 2 ≤ 1 := by
    intro x
    obtain ⟨h0, h1⟩ := cexp_mem_Icc c f 0 1 h x
    exact ⟨sq_nonneg _, pow_le_one₀ h0 h1⟩
  unfold en ex
  constructor
  · exact div_nonneg (Finset.sum_nonneg (fun x _ => (hb x).1)) (Nat.cast_nonneg _)
  · rcases isEmpty_or_nonempty Ω with hΩ | hΩ
    · simp
    · have hpos : (0 : ℝ) < (Fintype.card Ω : ℝ) := by exact_mod_cast Fintype.card_pos
      rw [div_le_iff₀ hpos, one_mul]
      calc ∑ x, (cexp c f x) ^ 2 ≤ ∑ _x : Ω, (1 : ℝ) := Finset.sum_le_sum (fun x _ => (hb x).2)
        _ = (Fintype.card Ω : ℝ) := by simp

end TKE

/-! `inc` (helpers `TKF_*`). Large discrepancy implies energy increment (Tao Lemma 2.4). -/
section TKF

lemma inc {Ω : Type} [Fintype Ω] (c c' : Ω → ℕ) (f g : Ω → ℝ) (δ : ℝ) (h0 : 0 ≤ δ)
    (href : ∀ x y, c' x = c' y → c x = c y) (hg : ∀ x y, c' x = c' y → g x = g y)
    (hg1 : ∀ x, |g x| ≤ 1) (hδ : δ ≤ |ex (fun x => (f x - cexp c f x) * g x)|) :
    en c f + δ ^ 2 ≤ en c' f := by
  have hmul := ex_cexp_mul c' f g hg
  have hcs := ex_cs (fun x => cexp c' f x - cexp c f x) g
  have hpy := en_pyth c c' f href
  -- the discrepancy only sees the increment `cexp c' f - cexp c f`
  have hsplit : ex (fun x => (f x - cexp c f x) * g x) =
      ex (fun x => (cexp c' f x - cexp c f x) * g x) := by
    unfold ex at *
    beta_reduce at *
    have e1 : ∑ x, (f x - cexp c f x) * g x =
        ∑ x, f x * g x - ∑ x, cexp c f x * g x := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl (fun x _ => by ring)
    have e2 : ∑ x, (cexp c' f x - cexp c f x) * g x =
        ∑ x, cexp c' f x * g x - ∑ x, cexp c f x * g x := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl (fun x _ => by ring)
    rw [e1, e2, sub_div, sub_div, hmul]
  -- `E(g^2) ≤ 1` and `E(h^2) ≥ 0`
  have hg2 : ex (fun x => (g x) ^ 2) ≤ 1 := by
    unfold ex
    rcases Nat.eq_zero_or_pos (Fintype.card Ω) with hc | hc
    · rw [hc]; simp
    · have hn : (0 : ℝ) < Fintype.card Ω := by exact_mod_cast hc
      rw [div_le_one hn]
      calc ∑ x, g x ^ 2 ≤ ∑ _x : Ω, (1 : ℝ) := by
            apply Finset.sum_le_sum
            intro x _
            have h1 := hg1 x
            have h2 := abs_nonneg (g x)
            have h' : |g x| ^ 2 ≤ 1 := by nlinarith
            rwa [sq_abs] at h'
        _ = Fintype.card Ω := by simp
  have hh2 : 0 ≤ ex (fun x => (cexp c' f x - cexp c f x) ^ 2) := by
    unfold ex
    exact div_nonneg (Finset.sum_nonneg (fun x _ => sq_nonneg _)) (Nat.cast_nonneg _)
  rw [hsplit] at hδ
  have hδ2 : δ ^ 2 ≤ (ex (fun x => (cexp c' f x - cexp c f x) * g x)) ^ 2 := by
    rw [← sq_abs (ex (fun x => (cexp c' f x - cexp c f x) * g x))]
    exact pow_le_pow_left₀ h0 hδ 2
  have hfin : δ ^ 2 ≤ ex (fun x => (cexp c' f x - cexp c f x) ^ 2) :=
    calc δ ^ 2 ≤ _ := hδ2
      _ ≤ _ := hcs
      _ ≤ ex (fun x => (cexp c' f x - cexp c f x) ^ 2) * 1 :=
          mul_le_mul_of_nonneg_left hg2 hh2
      _ = _ := mul_one _
  rw [hpy]
  linarith

end TKF

/-! `ex_mul_ind_cls` (helpers `TKG_*`). The mean of `g` over a colour class, unnormalised. -/
section TKG

lemma ex_mul_ind_cls {Ω : Type} [Fintype Ω] [DecidableEq Ω] (c : Ω → ℕ) (g : Ω → ℝ) (x : Ω) :
    ex (fun y => g y * ind (cls c (c x)) y) = cexp c g x * ex (ind (cls c (c x))) := by
  classical
  have hT : cls c (c x) = univ.filter (fun y => c y = c x) := rfl
  have hxT : x ∈ cls c (c x) := by simp [hT]
  have hne : ((cls c (c x)).card : ℝ) ≠ 0 := by
    exact_mod_cast (Finset.card_pos.mpr ⟨x, hxT⟩).ne'
  have hN : (Fintype.card Ω : ℝ) ≠ 0 := by
    have : 0 < Fintype.card Ω := Fintype.card_pos_iff.mpr ⟨x⟩
    exact_mod_cast this.ne'
  have h1 : ∑ y, g y * ind (cls c (c x)) y = ∑ y ∈ cls c (c x), g y := by
    simp only [ind, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_mem, univ_inter]
  have h2 : ∑ y, ind (cls c (c x)) y = ((cls c (c x)).card : ℝ) := by
    simp only [ind]
    rw [Finset.sum_ite_mem, univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one]
  unfold ex cexp
  rw [h1, h2, ← hT]
  field_simp

end TKG

/-! `low_density_card` (helpers `TKH_*`). The points of `S` lying in colour classes on which `S` has
density less than `τ` number at most `τ * card Ω` (first half of Tao Lemma 3.3). -/
section TKH

lemma low_density_card {Ω : Type} [Fintype Ω] [DecidableEq Ω] (c : Ω → ℕ) (S : Finset Ω) (τ : ℝ)
    (hτ : 0 ≤ τ) :
    ((S.filter (fun x => cexp c (ind S) x < τ)).card : ℝ) ≤ τ * (Fintype.card Ω : ℝ) := by
  classical
  set T := S.filter (fun x => cexp c (ind S) x < τ) with hT
  rcases Nat.eq_zero_or_pos (Fintype.card Ω) with h0 | hpos
  · have hc : T.card ≤ Fintype.card Ω :=
      (Finset.card_filter_le _ _).trans (Finset.card_le_univ S)
    have hT0 : T.card = 0 := by omega
    rw [hT0, h0]
    simp
  · have hN : (Fintype.card Ω : ℝ) ≠ 0 := by exact_mod_cast hpos.ne'
    set h : Ω → ℝ := fun x => if cexp c (ind S) x < τ then 1 else 0 with hh
    have hE := ex_cexp_mul c (ind S) h (fun x y hxy => by
      simp only [hh]
      rw [cexp_congr c (ind S) hxy])
    unfold ex at hE
    have hS : ∑ x, cexp c (ind S) x * h x = ∑ x, ind S x * h x := (div_left_inj' hN).mp hE
    have hpt : ∀ x, ind S x * h x = ind T x := by
      intro x
      by_cases a : x ∈ S <;> by_cases b : cexp c (ind S) x < τ <;> simp [ind, hh, hT, a, b]
    have hcard : ∑ x, ind S x * h x = (T.card : ℝ) := by
      rw [Finset.sum_congr rfl (fun x _ => hpt x)]
      unfold ind
      rw [Finset.sum_ite_mem, univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hle : ∀ x, cexp c (ind S) x * h x ≤ τ := by
      intro x
      by_cases b : cexp c (ind S) x < τ
      · simp only [hh, b, if_true, mul_one]
        exact b.le
      · simp only [hh, b, if_false, mul_zero]
        exact hτ
    rw [← hcard, ← hS]
    calc ∑ x, cexp c (ind S) x * h x ≤ ∑ _x : Ω, τ := Finset.sum_le_sum (fun x _ => hle x)
      _ = τ * (Fintype.card Ω : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]

end TKH

/-! `markov_card` (helpers `TKI_*`). Markov inequality for a conditional expectation (second half of
Tao Lemma 3.3). -/
section TKI

lemma markov_card {Ω : Type} [Fintype Ω] (c : Ω → ℕ) (g : Ω → ℝ) (hg : ∀ x, 0 ≤ g x) (σ : ℝ)
    (hσ : 0 < σ) :
    ((univ.filter (fun x => σ < cexp c g x)).card : ℝ) ≤ ex g / σ * (Fintype.card Ω : ℝ) := by
  classical
  set F := univ.filter (fun x => σ < cexp c g x) with hF
  rcases Nat.eq_zero_or_pos (Fintype.card Ω) with h0 | hpos
  · have hc : F.card ≤ Fintype.card Ω := by
      calc F.card ≤ (univ : Finset Ω).card := Finset.card_filter_le _ _
        _ = Fintype.card Ω := Finset.card_univ
    have hF0 : F.card = 0 := by omega
    rw [hF0, h0]
    simp
  · have hN : (Fintype.card Ω : ℝ) ≠ 0 := by exact_mod_cast hpos.ne'
    have hE := ex_cexp_mul c g (fun _ => (1 : ℝ)) (fun _ _ _ => rfl)
    simp only [mul_one] at hE
    unfold ex at hE
    have hS : ∑ x, cexp c g x = ∑ x, g x := (div_left_inj' hN).mp hE
    have hkey : σ * (F.card : ℝ) ≤ ∑ x, g x := by
      calc σ * (F.card : ℝ) = ∑ x ∈ F, σ := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
        _ ≤ ∑ x ∈ F, cexp c g x := by
            apply Finset.sum_le_sum
            intro x hx
            exact (Finset.mem_filter.mp hx).2.le
        _ ≤ ∑ x, cexp c g x := by
            apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            intro x _ _
            exact cexp_nonneg c g hg x
        _ = ∑ x, g x := hS
    unfold ex
    have hr : (∑ x, g x) / (Fintype.card Ω : ℝ) / σ * (Fintype.card Ω : ℝ)
        = (∑ x, g x) / σ := by
      field_simp
    rw [hr, le_div_iff₀ hσ, mul_comm]
    exact hkey

end TKI

/-! ### Layer B: abstract strong regularity -/

/-! `dich` (helpers `DI_*`). Dichotomy between randomness and structure (Tao Lemma 2.5), abstract
form. For a bound `N` on the number of test objects there is a number of steps `m`, depending
only on `N`, `gap`, `δ`, such that every state `a` has a refinement `b` of size at most `2 ^ m *
κ a` which either (randomness) has all energies within `gap` of those of `a` and no test object
bad at level `δ`, or (structure) has some energy larger by more than `gap`. -/
section DI

lemma DI_sum_step {ι : Type} [Fintype ι] (f g : ι → ℝ) (s : ι) (d : ℝ) (h : ∀ t, f t ≤ g t)
    (hs : f s + d ≤ g s) : ∑ t, f t + d ≤ ∑ t, g t := by
  classical
  have h1 : ∑ t, f t = f s + ∑ t ∈ univ.erase s, f t :=
    (Finset.add_sum_erase _ _ (mem_univ s)).symm
  have h2 : ∑ t, g t = g s + ∑ t ∈ univ.erase s, g t :=
    (Finset.add_sum_erase _ _ (mem_univ s)).symm
  have h3 : ∑ t ∈ univ.erase s, f t ≤ ∑ t ∈ univ.erase s, g t :=
    Finset.sum_le_sum (fun t _ => h t)
  linarith

lemma DI_iter {α ι : Type} [Fintype ι] (κ : α → ℕ) (R : α → α → Prop) (En : ι → α → ℝ)
    (Bad : ι → α → ℝ → Prop) (gap δ : ℝ) (hgap : 0 < gap) (hδ : 0 < δ)
    (h : RegSys κ R En Bad) (a : α) (j : ℕ) :
    (∃ b : α, R a b ∧ κ b ≤ 2 ^ j * κ a ∧
        (((∀ s, En s b ≤ En s a + gap) ∧ ∀ s, ¬ Bad s b δ) ∨ ∃ s, En s a + gap < En s b)) ∨
    (∃ b : α, R a b ∧ κ b ≤ 2 ^ j * κ a ∧ (∀ s, En s b ≤ En s a + gap) ∧
        ∑ s, En s a + (j : ℝ) * δ ^ 2 ≤ ∑ s, En s b) := by
  induction j with
  | zero =>
    right
    exact ⟨a, h.refl a, by simp, fun s => by linarith, by simp⟩
  | succ j ih =>
    have hpow : 2 ^ j * κ a ≤ 2 ^ (j + 1) * κ a :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ j))
    rcases ih with ⟨b, hab, hk, halt⟩ | ⟨b, hab, hk, hen, hsum⟩
    · left
      exact ⟨b, hab, hk.trans hpow, halt⟩
    · by_cases hbad : ∀ s, ¬ Bad s b δ
      · left
        exact ⟨b, hab, hk.trans hpow, Or.inl ⟨hen, hbad⟩⟩
      · obtain ⟨s, hs'⟩ := not_forall.mp hbad
        have hs : Bad s b δ := not_not.mp hs'
        obtain ⟨c, hbc, hkc, hinc⟩ := h.incr s b δ hδ hs
        have hac : R a c := h.trans a b c hab hbc
        have hkc' : κ c ≤ 2 ^ (j + 1) * κ a := by
          calc κ c ≤ 2 * κ b := hkc
            _ ≤ 2 * (2 ^ j * κ a) := Nat.mul_le_mul_left _ hk
            _ = 2 ^ (j + 1) * κ a := by ring
        by_cases hc : ∀ t, En t c ≤ En t a + gap
        · right
          refine ⟨c, hac, hkc', hc, ?_⟩
          have h1 := DI_sum_step (fun t => En t b) (fun t => En t c) s (δ ^ 2)
            (fun t => h.en_mono t b c hbc) hinc
          push_cast
          linarith
        · obtain ⟨t, ht⟩ := not_forall.mp hc
          left
          exact ⟨c, hac, hkc', Or.inr ⟨t, not_le.mp ht⟩⟩

lemma dich (N : ℕ) (gap δ : ℝ) (hgap : 0 < gap) (hδ : 0 < δ) :
    ∃ m : ℕ, ∀ (α ι : Type) [Fintype ι] (κ : α → ℕ) (R : α → α → Prop) (En : ι → α → ℝ)
      (Bad : ι → α → ℝ → Prop), Fintype.card ι ≤ N → RegSys κ R En Bad →
      ∀ a : α, ∃ b : α, R a b ∧ κ b ≤ 2 ^ m * κ a ∧
        (((∀ s, En s b ≤ En s a + gap) ∧ ∀ s, ¬ Bad s b δ) ∨ ∃ s, En s a + gap < En s b) := by
  refine ⟨⌈(N : ℝ) * gap / δ ^ 2⌉₊ + 1, ?_⟩
  intro α ι _ κ R En Bad hN h a
  rcases DI_iter κ R En Bad gap δ hgap hδ h a (⌈(N : ℝ) * gap / δ ^ 2⌉₊ + 1) with hdone | hbad
  · exact hdone
  · exfalso
    obtain ⟨b, -, -, hen, hsum⟩ := hbad
    have hδ2 : 0 < δ ^ 2 := by positivity
    have h1 : ∑ s, En s b ≤ ∑ s, (En s a + gap) := Finset.sum_le_sum (fun s _ => hen s)
    have h2 : ∑ s, (En s a + gap) = ∑ s, En s a + (Fintype.card ι : ℝ) * gap := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have h3 : (Fintype.card ι : ℝ) * gap ≤ (N : ℝ) * gap :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hN) hgap.le
    have h4 : (N : ℝ) * gap / δ ^ 2 ≤ (⌈(N : ℝ) * gap / δ ^ 2⌉₊ : ℝ) := Nat.le_ceil _
    have h5 : (N : ℝ) * gap ≤ (⌈(N : ℝ) * gap / δ ^ 2⌉₊ : ℝ) * δ ^ 2 :=
      (div_le_iff₀ hδ2).mp h4
    push_cast at hsum
    nlinarith

end DI

/-! `asr` (helpers `AS_*`). Abstract strong regularity lemma (Tao Lemma 2.6): for every tolerance
function `η` there is a bound `K` such that from every start state of size at most `k₀` one
reaches a coarse state `a` of size at most `K` and a refinement `b` of it, with all energies of
`b` within `gap` of those of `a`, and no test object bad for `b` at level `η (κ a)`. -/
section AS

/-- The largest size reachable in one application of `dich` from a state of size at most `k`,
when `m j` steps are allowed at size `j`. -/
def AS_B (m : ℕ → ℕ) (k : ℕ) : ℕ := (Finset.range (k + 1)).sup (fun j => 2 ^ m j * j)

/-- The size bounds along the outer iteration, starting from `k₀`. -/
def AS_K (m : ℕ → ℕ) (k₀ : ℕ) : ℕ → ℕ
  | 0 => k₀
  | t + 1 => max (AS_K m k₀ t) (AS_B m (AS_K m k₀ t))

lemma AS_B_le (m : ℕ → ℕ) {j k : ℕ} (h : j ≤ k) : 2 ^ m j * j ≤ AS_B m k :=
  Finset.le_sup (f := fun j => 2 ^ m j * j) (Finset.mem_range.mpr (Nat.lt_succ_of_le h))

lemma AS_K_mono (m : ℕ → ℕ) (k₀ t : ℕ) : AS_K m k₀ t ≤ AS_K m k₀ (t + 1) :=
  le_max_left _ _

lemma AS_K_step (m : ℕ → ℕ) (k₀ t : ℕ) : AS_B m (AS_K m k₀ t) ≤ AS_K m k₀ (t + 1) :=
  le_max_right _ _

lemma asr (N : ℕ) (gap : ℝ) (η : ℕ → ℝ) (hgap : 0 < gap) (hη : ∀ k, 0 < η k) (k₀ : ℕ) :
    ∃ K : ℕ, ∀ (α ι : Type) [Fintype ι] (κ : α → ℕ) (R : α → α → Prop) (En : ι → α → ℝ)
      (Bad : ι → α → ℝ → Prop), Fintype.card ι ≤ N → RegSys κ R En Bad →
      ∀ a₀ : α, κ a₀ ≤ k₀ → ∃ a b : α, R a₀ a ∧ R a b ∧ κ a ≤ K ∧
        (∀ s, En s b ≤ En s a + gap) ∧ ∀ s, ¬ Bad s b (η (κ a)) := by
  -- the numbers of steps, chosen for every size before the system is given
  choose m hm using fun k => dich N gap (η k) hgap (hη k)
  refine ⟨AS_K m k₀ (⌈(N : ℝ) / gap⌉₊ + 1), ?_⟩
  intro α ι _ κ R En Bad hN hsys a₀ ha₀
  -- the number of outer steps exceeds `N / gap`
  have hTgap : (N : ℝ) < ((⌈(N : ℝ) / gap⌉₊ + 1 : ℕ) : ℝ) * gap := by
    have h1 : (N : ℝ) / gap ≤ (⌈(N : ℝ) / gap⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (N : ℝ) ≤ (⌈(N : ℝ) / gap⌉₊ : ℝ) * gap := by
      rwa [div_le_iff₀ hgap] at h1
    push_cast
    linarith
  -- the total energy is at most `N`
  have hsum_le : ∀ a, ∑ s, En s a ≤ (N : ℝ) := by
    intro a
    calc ∑ s, En s a ≤ ∑ _s : ι, (1 : ℝ) := Finset.sum_le_sum (fun s _ => hsys.en_le_one s a)
      _ = (Fintype.card ι : ℝ) := by simp
      _ ≤ (N : ℝ) := by exact_mod_cast hN
  -- after `t` outer steps: finished, or the total energy is at least `t * gap`
  have key : ∀ t : ℕ, (∃ a b : α, R a₀ a ∧ R a b ∧ κ a ≤ AS_K m k₀ t ∧
        (∀ s, En s b ≤ En s a + gap) ∧ ∀ s, ¬ Bad s b (η (κ a))) ∨
      (∃ a : α, R a₀ a ∧ κ a ≤ AS_K m k₀ t ∧ (t : ℝ) * gap ≤ ∑ s, En s a) := by
    intro t
    induction t with
    | zero =>
      refine Or.inr ⟨a₀, hsys.refl a₀, ha₀, ?_⟩
      have h0 : 0 ≤ ∑ s, En s a₀ := Finset.sum_nonneg (fun s _ => hsys.en_nonneg s a₀)
      simpa using h0
    | succ t ih =>
      rcases ih with ⟨a, b, h1, h2, h3, h4, h5⟩ | ⟨a, h1, h2, h3⟩
      · exact Or.inl ⟨a, b, h1, h2, h3.trans (AS_K_mono m k₀ t), h4, h5⟩
      · obtain ⟨b, hb1, hb2, hb3⟩ := hm (κ a) α ι κ R En Bad hN hsys a
        rcases hb3 with ⟨h4, h5⟩ | ⟨s, hs⟩
        · exact Or.inl ⟨a, b, h1, hb1, h2.trans (AS_K_mono m k₀ t), h4, h5⟩
        · refine Or.inr ⟨b, hsys.trans _ _ _ h1 hb1, ?_, ?_⟩
          · exact hb2.trans ((AS_B_le m h2).trans (AS_K_step m k₀ t))
          · have hsingle : En s b - En s a ≤ ∑ s', (En s' b - En s' a) :=
              Finset.single_le_sum (f := fun s' => En s' b - En s' a)
                (fun s' _ => sub_nonneg.mpr (hsys.en_mono s' a b hb1)) (Finset.mem_univ s)
            rw [Finset.sum_sub_distrib] at hsingle
            push_cast
            linarith
  rcases key (⌈(N : ℝ) / gap⌉₊ + 1) with h | ⟨a, -, -, h3⟩
  · exact h
  · exact absurd (h3.trans (hsum_le a)) (not_le.mpr hTgap)

end AS

/-! ### Layer C: regularity for the tetrahedron -/

/-! `sr3` (helpers `S3_*`). Strong regularity of the four faces against pair colourings (Tao Lemma
2.6 for `d = 3`): coarse pair colourings `P` with fewer than `k ≤ K` colours each and fine ones
`P'` with `Reg3 E P P' gap (η k)`. -/
section S3

/-- Values of an indicator lie in `[0, 1]`. -/
lemma S3_ind_mem {Ω : Type} [DecidableEq Ω] (S : Finset Ω) (x : Ω) :
    0 ≤ ind S x ∧ ind S x ≤ 1 := by
  unfold ind
  split_ifs <;> norm_num

/-- Doubling a colour and adding a bit keeps both the colour and the bit. -/
lemma S3_bit (a b : ℕ) (p q : Prop) [Decidable p] [Decidable q]
    (h : 2 * a + (if p then 1 else 0) = 2 * b + (if q then 1 else 0)) : a = b ∧ (p ↔ q) := by
  split_ifs at h with hp hq hq
  · exact ⟨by omega, by simp [hp, hq]⟩
  · omega
  · omega
  · exact ⟨by omega, by simp [hp, hq]⟩

/-- The pair colourings `P` refined on the three pairs of face `i` by the sets `S₁ S₂ S₃`. -/
def S3_ref {V : Type} [DecidableEq V] (P : Fin 4 → Fin 4 → V × V → ℕ) (i : Fin 4)
    (S₁ S₂ S₃ : Finset (V × V)) : Fin 4 → Fin 4 → V × V → ℕ := fun x y t =>
  2 * P x y t +
    (if (x = i.succAbove 0 ∧ y = i.succAbove 1 ∧ t ∈ S₁) ∨
        (x = i.succAbove 0 ∧ y = i.succAbove 2 ∧ t ∈ S₂) ∨
        (x = i.succAbove 1 ∧ y = i.succAbove 2 ∧ t ∈ S₃) then 1 else 0)

lemma S3_ref_refines {V : Type} [DecidableEq V] (P : Fin 4 → Fin 4 → V × V → ℕ) (i : Fin 4)
    (S₁ S₂ S₃ : Finset (V × V)) (x y : Fin 4) (t t' : V × V)
    (h : S3_ref P i S₁ S₂ S₃ x y t = S3_ref P i S₁ S₂ S₃ x y t') : P x y t = P x y t' :=
  (S3_bit _ _ _ _ h).1

lemma S3_ref_lt {V : Type} [DecidableEq V] (P : Fin 4 → Fin 4 → V × V → ℕ) (i : Fin 4)
    (S₁ S₂ S₃ : Finset (V × V)) (k : ℕ) (hP : ∀ x y t, P x y t < k) (x y : Fin 4) (t : V × V) :
    S3_ref P i S₁ S₂ S₃ x y t < 2 * k := by
  have := hP x y t
  unfold S3_ref
  split_ifs <;> omega

lemma S3_ref_01 {V : Type} [DecidableEq V] (P : Fin 4 → Fin 4 → V × V → ℕ) (i : Fin 4)
    (S₁ S₂ S₃ : Finset (V × V)) (t : V × V) :
    S3_ref P i S₁ S₂ S₃ (i.succAbove 0) (i.succAbove 1) t =
      2 * P (i.succAbove 0) (i.succAbove 1) t + (if t ∈ S₁ then 1 else 0) := by
  simp [S3_ref]

lemma S3_ref_02 {V : Type} [DecidableEq V] (P : Fin 4 → Fin 4 → V × V → ℕ) (i : Fin 4)
    (S₁ S₂ S₃ : Finset (V × V)) (t : V × V) :
    S3_ref P i S₁ S₂ S₃ (i.succAbove 0) (i.succAbove 2) t =
      2 * P (i.succAbove 0) (i.succAbove 2) t + (if t ∈ S₂ then 1 else 0) := by
  simp [S3_ref]

lemma S3_ref_12 {V : Type} [DecidableEq V] (P : Fin 4 → Fin 4 → V × V → ℕ) (i : Fin 4)
    (S₁ S₂ S₃ : Finset (V × V)) (t : V × V) :
    S3_ref P i S₁ S₂ S₃ (i.succAbove 1) (i.succAbove 2) t =
      2 * P (i.succAbove 1) (i.succAbove 2) t + (if t ∈ S₃ then 1 else 0) := by
  simp [S3_ref]

/-- Refinement of the pair colourings gives refinement of the triple colouring of a face. -/
lemma S3_tc_refines {V : Type} (P P' : Fin 4 → Fin 4 → V × V → ℕ)
    (href : ∀ x y t t', P' x y t = P' x y t' → P x y t = P x y t') (i : Fin 4)
    (s s' : V × V × V) (h : tc P' i s = tc P' i s') : tc P i s = tc P i s' := by
  simp only [tc, tcol, Nat.pair_eq_pair] at h ⊢
  exact ⟨href _ _ _ _ h.1, href _ _ _ _ h.2.1, href _ _ _ _ h.2.2⟩

/-- The energy increment of one refinement step. -/
lemma S3_incr {V : Type} [Fintype V] [DecidableEq V] (E : Finset (V × V × V))
    (P : Fin 4 → Fin 4 → V × V → ℕ) (i : Fin 4) (S₁ S₂ S₃ : Finset (V × V)) (δ : ℝ)
    (h0 : 0 ≤ δ)
    (hδ : δ ≤ |ex (fun t : V × V × V => (ind E t - cexp (tc P i) (ind E) t) *
      (ind S₁ (t.1, t.2.1) * ind S₂ (t.1, t.2.2) * ind S₃ (t.2.1, t.2.2)))|) :
    en (tc P i) (ind E) + δ ^ 2 ≤ en (tc (S3_ref P i S₁ S₂ S₃) i) (ind E) := by
  refine inc (tc P i) (tc (S3_ref P i S₁ S₂ S₃) i) (ind E)
    (fun t : V × V × V => ind S₁ (t.1, t.2.1) * ind S₂ (t.1, t.2.2) * ind S₃ (t.2.1, t.2.2))
    δ h0 (S3_tc_refines P _ (S3_ref_refines P i S₁ S₂ S₃) i) ?_ ?_ hδ
  · intro s s' h
    simp only [tc, tcol, Nat.pair_eq_pair, S3_ref_01, S3_ref_02, S3_ref_12] at h
    have h1 := (S3_bit _ _ _ _ h.1).2
    have h2 := (S3_bit _ _ _ _ h.2.1).2
    have h3 := (S3_bit _ _ _ _ h.2.2).2
    simp only [ind, h1, h2, h3]
  · intro t
    have h1 := S3_ind_mem S₁ (t.1, t.2.1)
    have h2 := S3_ind_mem S₂ (t.1, t.2.2)
    have h3 := S3_ind_mem S₃ (t.2.1, t.2.2)
    rw [abs_of_nonneg (mul_nonneg (mul_nonneg h1.1 h2.1) h3.1)]
    exact mul_le_one₀ (mul_le_one₀ h1.2 h2.1 h2.2) h3.1 h3.2

/-- Monotonicity of the energy of a face under refinement of the pair colourings. -/
lemma S3_en_mono {V : Type} [Fintype V] [DecidableEq V] (E : Finset (V × V × V))
    (P P' : Fin 4 → Fin 4 → V × V → ℕ)
    (href : ∀ x y t t', P' x y t = P' x y t' → P x y t = P x y t') (i : Fin 4) :
    en (tc P i) (ind E) ≤ en (tc P' i) (ind E) := by
  have h := inc (tc P i) (tc P' i) (ind E) (fun _ => 0) 0 le_rfl
    (S3_tc_refines P P' href i) (fun _ _ _ => rfl) (fun _ => by simp) (abs_nonneg _)
  simpa using h

lemma sr3 (gap : ℝ) (η : ℕ → ℝ) (hgap : 0 < gap) (hη : ∀ k, 0 < η k) :
    ∃ K : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] (E : Fin 4 → Finset (V × V × V)),
      ∃ (k : ℕ) (P P' : Fin 4 → Fin 4 → V × V → ℕ), k ≤ K ∧ (∀ a b t, P a b t < k) ∧
        Reg3 E P P' gap (η k) := by
  obtain ⟨K, hK⟩ := asr 4 gap η hgap hη 1
  refine ⟨K, fun V _ _ E => ?_⟩
  let α := {a : ℕ × (Fin 4 → Fin 4 → V × V → ℕ) // ∀ x y t, a.2 x y t < a.1}
  let κ : α → ℕ := fun a => a.1.1
  let R : α → α → Prop := fun a b =>
    ∀ x y t t', b.1.2 x y t = b.1.2 x y t' → a.1.2 x y t = a.1.2 x y t'
  let En : Fin 4 → α → ℝ := fun i a => en (tc a.1.2 i) (ind (E i))
  let Bad : Fin 4 → α → ℝ → Prop := fun i a δ => ∃ S₁ S₂ S₃ : Finset (V × V),
    δ < |ex (fun t : V × V × V => (ind (E i) t - cexp (tc a.1.2 i) (ind (E i)) t) *
      (ind S₁ (t.1, t.2.1) * ind S₂ (t.1, t.2.2) * ind S₃ (t.2.1, t.2.2)))|
  have hsys : RegSys κ R En Bad := by
    refine ⟨fun a x y t t' h => h, fun a b c hab hbc x y t t' h => hab x y t t' (hbc x y t t' h),
      fun i a => (en_mem_Icc _ _ (S3_ind_mem (E i))).1,
      fun i a => (en_mem_Icc _ _ (S3_ind_mem (E i))).2,
      fun i a b hab => S3_en_mono (E i) a.1.2 b.1.2 hab i, ?_⟩
    rintro i a δ hδ ⟨S₁, S₂, S₃, hS⟩
    exact ⟨⟨(2 * a.1.1, S3_ref a.1.2 i S₁ S₂ S₃), S3_ref_lt a.1.2 i S₁ S₂ S₃ a.1.1 a.2⟩,
      S3_ref_refines a.1.2 i S₁ S₂ S₃, le_rfl,
      S3_incr (E i) a.1.2 i S₁ S₂ S₃ δ hδ.le hS.le⟩
  obtain ⟨a, b, -, hab, hκ, hen, hbad⟩ :=
    hK α (Fin 4) κ R En Bad (by simp) hsys ⟨(1, fun _ _ _ => 0), by simp⟩ (by simp [κ])
  refine ⟨a.1.1, a.1.2, b.1.2, hκ, a.2, ⟨hab, hen, ?_⟩⟩
  intro i S₁ S₂ S₃
  by_contra h
  exact hbad i ⟨S₁, S₂, S₃, not_le.mp h⟩

end S3

/-! `sr2` (helpers `S2_*`). Strong regularity of all colour classes of the pair colourings `P`
(fewer than `k₂` colours) against vertex colourings (Tao Lemma 2.6 for `d = 2`; in his Lemma 2.9
this is the inductive step). -/
section S2

lemma S2_ind_Icc {Ω : Type} [DecidableEq Ω] (S : Finset Ω) (x : Ω) :
    0 ≤ ind S x ∧ ind S x ≤ 1 := by
  unfold ind
  split_ifs <;> norm_num

lemma S2_ex_nonneg {Ω : Type} [Fintype Ω] (f : Ω → ℝ) (h : ∀ x, 0 ≤ f x) : 0 ≤ ex f := by
  unfold ex
  exact div_nonneg (Finset.sum_nonneg fun x _ => h x) (Nat.cast_nonneg _)

lemma S2_cexp_zero {Ω : Type} [Fintype Ω] (c : Ω → ℕ) (x : Ω) :
    cexp c (fun _ => (0 : ℝ)) x = 0 := by
  simp [cexp]

lemma S2_en_zero {Ω : Type} [Fintype Ω] (c : Ω → ℕ) : en c (fun _ => (0 : ℝ)) = 0 := by
  simp [en, ex, S2_cexp_zero]

lemma S2_ind_cls_empty {Ω : Type} [Fintype Ω] [DecidableEq Ω] (c : Ω → ℕ) (j : ℕ)
    (h : ∀ x, c x ≠ j) : ind (cls c j) = fun _ => (0 : ℝ) := by
  funext x
  simp [ind, cls, h]

/-- Refinement of the vertex colourings gives refinement of the induced pair colourings. -/
lemma S2_pc_ref {V : Type} (Q Q' : Fin 4 → V → ℕ)
    (h : ∀ a v v', Q' a v = Q' a v' → Q a v = Q a v') (x y : Fin 4) (t t' : V × V)
    (ht : pc Q' x y t = pc Q' x y t') : pc Q x y t = pc Q x y t' := by
  simp only [pc, pcol, Nat.pair_eq_pair] at ht ⊢
  exact ⟨h _ _ _ ht.1, h _ _ _ ht.2⟩

/-- The vertex colourings `Q x` and `Q y` refined by the sets `S₁` and `S₂`. -/
def S2_ref {V : Type} [DecidableEq V] (Q : Fin 4 → V → ℕ) (x y : Fin 4) (S₁ S₂ : Finset V) :
    Fin 4 → V → ℕ := fun z v =>
  if z = x then 2 * Q x v + (if v ∈ S₁ then 1 else 0)
  else if z = y then 2 * Q y v + (if v ∈ S₂ then 1 else 0) else Q z v

lemma S2_ref_lt {V : Type} [DecidableEq V] (Q : Fin 4 → V → ℕ) (x y : Fin 4) (S₁ S₂ : Finset V)
    (k : ℕ) (h : ∀ z v, Q z v < k) (z : Fin 4) (v : V) : S2_ref Q x y S₁ S₂ z v < 2 * k := by
  have h1 := h x v
  have h2 := h y v
  have h3 := h z v
  unfold S2_ref
  split_ifs <;> omega

lemma S2_ref_refines {V : Type} [DecidableEq V] (Q : Fin 4 → V → ℕ) (x y : Fin 4)
    (S₁ S₂ : Finset V) (z : Fin 4) (v v' : V)
    (h : S2_ref Q x y S₁ S₂ z v = S2_ref Q x y S₁ S₂ z v') : Q z v = Q z v' := by
  unfold S2_ref at h
  by_cases hx : z = x
  · subst hx
    simp only [if_true] at h
    split_ifs at h <;> omega
  · by_cases hy : z = y
    · subst hy
      simp only [hx, if_false, if_true] at h
      split_ifs at h <;> omega
    · simpa only [hx, hy, if_false] using h

lemma S2_ref_fst {V : Type} [DecidableEq V] (Q : Fin 4 → V → ℕ) (x y : Fin 4)
    (S₁ S₂ : Finset V) (v v' : V)
    (h : S2_ref Q x y S₁ S₂ x v = S2_ref Q x y S₁ S₂ x v') : (v ∈ S₁ ↔ v' ∈ S₁) := by
  unfold S2_ref at h
  simp only [if_true] at h
  split_ifs at h with h1 h2 h2
  · exact iff_of_true h1 h2
  · omega
  · omega
  · exact iff_of_false h1 h2

lemma S2_ref_snd {V : Type} [DecidableEq V] (Q : Fin 4 → V → ℕ) (x y : Fin 4) (hxy : x ≠ y)
    (S₁ S₂ : Finset V) (v v' : V)
    (h : S2_ref Q x y S₁ S₂ y v = S2_ref Q x y S₁ S₂ y v') : (v ∈ S₂ ↔ v' ∈ S₂) := by
  unfold S2_ref at h
  simp only [Ne.symm hxy, if_false, if_true] at h
  split_ifs at h with h1 h2 h2
  · exact iff_of_true h1 h2
  · omega
  · omega
  · exact iff_of_false h1 h2

/-- The increment step: a large discrepancy against `S₁ × S₂` gives an energy increment after
refining the two vertex colourings by `S₁` and `S₂`. -/
lemma S2_incr {V : Type} [Fintype V] [DecidableEq V] (Q : Fin 4 → V → ℕ) (x y : Fin 4)
    (hxy : x ≠ y) (f : V × V → ℝ) (S₁ S₂ : Finset V) (δ : ℝ) (h0 : 0 ≤ δ)
    (hδ : δ ≤ |ex (fun t : V × V => (f t - cexp (pc Q x y) f t) * (ind S₁ t.1 * ind S₂ t.2))|) :
    en (pc Q x y) f + δ ^ 2 ≤ en (pc (S2_ref Q x y S₁ S₂) x y) f := by
  refine inc (pc Q x y) (pc (S2_ref Q x y S₁ S₂) x y) f (fun t => ind S₁ t.1 * ind S₂ t.2) δ h0
    (fun t t' h => S2_pc_ref Q (S2_ref Q x y S₁ S₂) (S2_ref_refines Q x y S₁ S₂) x y t t' h)
    ?_ ?_ hδ
  · intro t t' h
    simp only [pc, pcol, Nat.pair_eq_pair] at h
    have h1 := S2_ref_fst Q x y S₁ S₂ _ _ h.1
    have h2 := S2_ref_snd Q x y hxy S₁ S₂ _ _ h.2
    simp only [ind, h1, h2]
  · intro t
    obtain ⟨a0, a1⟩ := S2_ind_Icc S₁ t.1
    obtain ⟨b0, b1⟩ := S2_ind_Icc S₂ t.2
    rw [abs_le]
    constructor <;> nlinarith

/-- The regularisation system of vertex colourings against the colour classes of `P`. -/
lemma S2_regsys {V : Type} [Fintype V] [DecidableEq V] (k₂ : ℕ)
    (P : Fin 4 → Fin 4 → V × V → ℕ) :
    RegSys (α := {a : ℕ × (Fin 4 → V → ℕ) // ∀ x v, a.2 x v < a.1})
      (ι := Fin 4 × Fin 4 × Fin k₂)
      (fun a => a.1.1)
      (fun a b => ∀ x v v', b.1.2 x v = b.1.2 x v' → a.1.2 x v = a.1.2 x v')
      (fun s a => en (pc a.1.2 s.1 s.2.1) (ind (cls (P s.1 s.2.1) s.2.2)))
      (fun s a δ => s.1 < s.2.1 ∧
        ∃ S₁ S₂ : Finset V, δ < |ex (fun t : V × V => (ind (cls (P s.1 s.2.1) s.2.2) t -
          cexp (pc a.1.2 s.1 s.2.1) (ind (cls (P s.1 s.2.1) s.2.2)) t) *
            (ind S₁ t.1 * ind S₂ t.2))|) := by
  refine ⟨fun a x v v' h => h, fun a b c hab hbc x v v' h => hab x v v' (hbc x v v' h),
    fun s a => (en_mem_Icc _ _ (S2_ind_Icc _)).1, fun s a => (en_mem_Icc _ _ (S2_ind_Icc _)).2,
    ?_, ?_⟩
  · intro s a b hab
    have hp := en_pyth (pc a.1.2 s.1 s.2.1) (pc b.1.2 s.1 s.2.1) (ind (cls (P s.1 s.2.1) s.2.2))
      (fun t t' h => S2_pc_ref a.1.2 b.1.2 hab s.1 s.2.1 t t' h)
    have hn := S2_ex_nonneg (fun t : V × V =>
      (cexp (pc b.1.2 s.1 s.2.1) (ind (cls (P s.1 s.2.1) s.2.2)) t -
        cexp (pc a.1.2 s.1 s.2.1) (ind (cls (P s.1 s.2.1) s.2.2)) t) ^ 2) (fun t => sq_nonneg _)
    show en (pc a.1.2 s.1 s.2.1) (ind (cls (P s.1 s.2.1) s.2.2)) ≤
      en (pc b.1.2 s.1 s.2.1) (ind (cls (P s.1 s.2.1) s.2.2))
    linarith
  · rintro s a δ hδ ⟨hlt, S₁, S₂, hbad⟩
    refine ⟨⟨(2 * a.1.1, S2_ref a.1.2 s.1 s.2.1 S₁ S₂),
      fun z v => S2_ref_lt a.1.2 s.1 s.2.1 S₁ S₂ a.1.1 a.2 z v⟩,
      fun z v v' h => S2_ref_refines a.1.2 s.1 s.2.1 S₁ S₂ z v v' h, le_refl _, ?_⟩
    exact S2_incr a.1.2 s.1 s.2.1 (ne_of_lt hlt) _ S₁ S₂ δ hδ.le hbad.le

lemma sr2 (k₂ : ℕ) (gap : ℝ) (η : ℕ → ℝ) (hgap : 0 < gap) (hη : ∀ k, 0 < η k) :
    ∃ K : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] (P : Fin 4 → Fin 4 → V × V → ℕ),
      (∀ a b t, P a b t < k₂) →
      ∃ (k : ℕ) (Q Q' : Fin 4 → V → ℕ), k ≤ K ∧ (∀ a v, Q a v < k) ∧
        Reg2 P Q Q' gap (η k) := by
  obtain ⟨K, hK⟩ := asr (16 * k₂) gap η hgap hη 1
  refine ⟨K, fun V _ _ P hP => ?_⟩
  obtain ⟨a, b, -, hab, hκ, hen, hbad⟩ :=
    hK {a : ℕ × (Fin 4 → V → ℕ) // ∀ x v, a.2 x v < a.1} (Fin 4 × Fin 4 × Fin k₂) _ _ _ _
      (by simp; omega) (S2_regsys k₂ P) ⟨(1, fun _ _ => 0), by simp⟩ (le_refl _)
  refine ⟨a.1.1, a.1.2, b.1.2, hκ, a.2, ⟨hab, ?_, ?_⟩⟩
  · intro x y _ j
    by_cases hj : j < k₂
    · exact hen (x, y, ⟨j, hj⟩)
    · rw [S2_ind_cls_empty (P x y) j (fun t h => hj (h ▸ hP x y t)), S2_en_zero, S2_en_zero]
      linarith
  · intro x y hxy j S₁ S₂
    by_cases hj : j < k₂
    · by_contra h
      exact hbad (x, y, ⟨j, hj⟩) ⟨hxy, S₁, S₂, not_le.mp h⟩
    · rw [S2_ind_cls_empty (P x y) j (fun t h => hj (h ▸ hP x y t))]
      simp only [S2_cexp_zero, sub_zero, zero_mul]
      have : ex (fun _ : V × V => (0 : ℝ)) = 0 := by simp [ex]
      rw [this, abs_zero]
      exact (hη _).le

end S2

/-! `reg` (helpers `RG_*`). The full regularity lemma for the tetrahedron (Tao Lemma 2.9 for `d =
3`). The tolerance `η` may depend on both the number `k₂` of pair colours and the number `k₁` of
vertex colours; the level 2 gap may depend on `k₂`. -/
section RG

lemma reg (gap₃ : ℝ) (gap₂ : ℕ → ℝ) (η : ℕ → ℕ → ℝ) (hgap₃ : 0 < gap₃) (hgap₂ : ∀ k, 0 < gap₂ k)
    (hη : ∀ k l, 0 < η k l) :
    ∃ K : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] (E : Fin 4 → Finset (V × V × V)),
      ∃ (k₂ k₁ : ℕ) (P P' : Fin 4 → Fin 4 → V × V → ℕ) (Q Q' : Fin 4 → V → ℕ),
        k₂ ≤ K ∧ k₁ ≤ K ∧ (∀ a b t, P a b t < k₂) ∧ (∀ a v, Q a v < k₁) ∧
        Reg3 E P P' gap₃ (η k₂ k₁) ∧ Reg2 P Q Q' (gap₂ k₂) (η k₂ k₁) := by
  choose K₁ hK₁ using fun k₂ => sr2 k₂ (gap₂ k₂) (η k₂) (hgap₂ k₂) (hη k₂)
  let η₃ : ℕ → ℝ := fun k₂ => (Finset.range (K₁ k₂ + 1)).inf' ⟨0, by simp⟩ (η k₂)
  have hη₃ : ∀ k, 0 < η₃ k := fun k =>
    (Finset.lt_inf'_iff _).mpr (fun l _ => hη k l)
  obtain ⟨K₂, hK₂⟩ := sr3 gap₃ η₃ hgap₃ hη₃
  refine ⟨max K₂ ((Finset.range (K₂ + 1)).sup K₁), fun V _ _ E => ?_⟩
  obtain ⟨k₂, P, P', hk₂, hP, h3⟩ := hK₂ V E
  obtain ⟨k₁, Q, Q', hk₁, hQ, h2⟩ := hK₁ k₂ V P hP
  refine ⟨k₂, k₁, P, P', Q, Q', le_max_of_le_left hk₂, ?_, hP, hQ,
    ⟨h3.refines, h3.gap_le, ?_⟩, h2⟩
  · exact le_max_of_le_right (hk₁.trans
      (Finset.le_sup (f := K₁) (Finset.mem_range.mpr (Nat.lt_succ_of_le hk₂))))
  · intro i S₁ S₂ S₃
    exact (h3.disc_le i S₁ S₂ S₃).trans
      (Finset.inf'_le _ (Finset.mem_range.mpr (Nat.lt_succ_of_le hk₁)))

end RG

/-! ### Layer D: counting -/

/-! `cnt2_b` (helpers `CA_*`). The `b` term at order 2: Cauchy-Schwarz on one pair of coordinates. -/
section CA

lemma CA_ex_const_mul {Ω : Type} [Fintype Ω] (c : ℝ) (f : Ω → ℝ) :
    ex (fun x => c * f x) = c * ex f := by
  unfold ex
  rw [← Finset.mul_sum, mul_div_assoc]

lemma CA_ex_mul_const {Ω : Type} [Fintype Ω] (c : ℝ) (f : Ω → ℝ) :
    ex (fun x => f x * c) = ex f * c := by
  unfold ex
  rw [← Finset.sum_mul, div_mul_eq_mul_div]

lemma CA_ex_nonneg {Ω : Type} [Fintype Ω] (f : Ω → ℝ) (hf : ∀ x, 0 ≤ f x) : 0 ≤ ex f := by
  unfold ex
  exact div_nonneg (Finset.sum_nonneg (fun x _ => hf x)) (Nat.cast_nonneg _)

lemma CA_ex_one {Ω : Type} [Fintype Ω] [Nonempty Ω] : ex (fun _ : Ω => (1 : ℝ)) = 1 := by
  unfold ex
  have h : (Fintype.card Ω : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp [h]

lemma CA_ind_nonneg {Ω : Type} [DecidableEq Ω] (S : Finset Ω) (x : Ω) : 0 ≤ ind S x := by
  unfold ind
  split_ifs <;> norm_num

lemma CA_ind_sq {Ω : Type} [DecidableEq Ω] (S : Finset Ω) (x : Ω) : ind S x ^ 2 = ind S x := by
  unfold ind
  split_ifs <;> norm_num

/-- Splitting the factors at two distinct indices off a product. -/
lemma CA_prod_split {K : Type} [Fintype K] [DecidableEq K] (k l : K) (hkl : k ≠ l) (a b : ℝ)
    (c : K → ℝ) :
    ∏ j, (if j = k then a else if j = l then b else c j) =
      (∏ j, if j = k ∨ j = l then 1 else c j) * (a * b) := by
  have h : ∀ j, (if j = k then a else if j = l then b else c j) =
      (if j = k ∨ j = l then 1 else c j) *
        ((if j = k then a else 1) * (if j = l then b else 1)) := by
    intro j
    by_cases h1 : j = k
    · subst h1
      simp [hkl]
    · by_cases h2 : j = l
      · subst h2
        simp [h1]
      · simp [h1, h2]
  simp_rw [h]
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_ite_eq',
    Finset.prod_ite_eq']
  simp

/-- The mean of a product of two indicators in separate coordinates. -/
lemma CA_ex_w {V : Type} [Fintype V] [DecidableEq V] (S T : Finset V) :
    ex (fun t : V × V => ind S t.1 * ind T t.2) = ex (ind S) * ex (ind T) := by
  rw [ex_prod]
  have h : ∀ a : V, ex (fun b : V => ind S a * ind T b) = ind S a * ex (ind T) :=
    fun a => CA_ex_const_mul _ _
  simp_rw [h]
  exact CA_ex_mul_const _ _

/-- Cauchy-Schwarz on the pair of coordinates. -/
lemma CA_pair {V : Type} [Fintype V] [DecidableEq V] (S T : Finset V) (bf : V × V → ℝ) (σ : ℝ)
    (hσ : 0 ≤ σ)
    (hb : ex (fun t : V × V => (bf t) ^ 2 * (ind S t.1 * ind T t.2)) ≤
      σ * (ex (ind S) * ex (ind T))) :
    ex (fun t : V × V => ind S t.1 * ind T t.2 * |bf t|) ≤
      Real.sqrt σ * (ex (ind S) * ex (ind T)) := by
  have hm : 0 ≤ ex (ind S) * ex (ind T) :=
    mul_nonneg (CA_ex_nonneg _ (fun x => CA_ind_nonneg _ _))
      (CA_ex_nonneg _ (fun x => CA_ind_nonneg _ _))
  have hcs := ex_cs (fun t : V × V => |bf t| * (ind S t.1 * ind T t.2))
    (fun t : V × V => ind S t.1 * ind T t.2)
  have e1 : (fun t : V × V => |bf t| * (ind S t.1 * ind T t.2) * (ind S t.1 * ind T t.2)) =
      (fun t : V × V => ind S t.1 * ind T t.2 * |bf t|) := by
    funext t
    have h1 := CA_ind_sq S t.1
    have h2 := CA_ind_sq T t.2
    calc |bf t| * (ind S t.1 * ind T t.2) * (ind S t.1 * ind T t.2)
        = |bf t| * (ind S t.1 ^ 2 * ind T t.2 ^ 2) := by ring
      _ = ind S t.1 * ind T t.2 * |bf t| := by rw [h1, h2]; ring
  have e2 : (fun t : V × V => (|bf t| * (ind S t.1 * ind T t.2)) ^ 2) =
      (fun t : V × V => (bf t) ^ 2 * (ind S t.1 * ind T t.2)) := by
    funext t
    have h1 := CA_ind_sq S t.1
    have h2 := CA_ind_sq T t.2
    calc (|bf t| * (ind S t.1 * ind T t.2)) ^ 2
        = |bf t| ^ 2 * (ind S t.1 ^ 2 * ind T t.2 ^ 2) := by ring
      _ = (bf t) ^ 2 * (ind S t.1 * ind T t.2) := by rw [h1, h2, sq_abs]
  have e3 : (fun t : V × V => (ind S t.1 * ind T t.2) ^ 2) =
      (fun t : V × V => ind S t.1 * ind T t.2) := by
    funext t
    have h1 := CA_ind_sq S t.1
    have h2 := CA_ind_sq T t.2
    calc (ind S t.1 * ind T t.2) ^ 2 = ind S t.1 ^ 2 * ind T t.2 ^ 2 := by ring
      _ = ind S t.1 * ind T t.2 := by rw [h1, h2]
  rw [e1, e2, e3, CA_ex_w] at hcs
  have h2 : (ex (fun t : V × V => ind S t.1 * ind T t.2 * |bf t|)) ^ 2 ≤
      σ * (ex (ind S) * ex (ind T)) ^ 2 := by
    calc (ex (fun t : V × V => ind S t.1 * ind T t.2 * |bf t|)) ^ 2
        ≤ ex (fun t : V × V => (bf t) ^ 2 * (ind S t.1 * ind T t.2)) *
            (ex (ind S) * ex (ind T)) := hcs
      _ ≤ σ * (ex (ind S) * ex (ind T)) * (ex (ind S) * ex (ind T)) :=
          mul_le_mul_of_nonneg_right hb hm
      _ = σ * (ex (ind S) * ex (ind T)) ^ 2 := by ring
  calc ex (fun t : V × V => ind S t.1 * ind T t.2 * |bf t|)
      ≤ |ex (fun t : V × V => ind S t.1 * ind T t.2 * |bf t|)| := le_abs_self _
    _ ≤ Real.sqrt (σ * (ex (ind S) * ex (ind T)) ^ 2) := Real.abs_le_sqrt h2
    _ = Real.sqrt σ * (ex (ind S) * ex (ind T)) := by
        rw [Real.sqrt_mul hσ, Real.sqrt_sq hm]

lemma cnt2_b {K V : Type} [Fintype K] [DecidableEq K] [Fintype V] [DecidableEq V]
    (X : K → Finset V) (k l : K) (hkl : k ≠ l) (bf : V × V → ℝ) (σ : ℝ) (hσ : 0 ≤ σ)
    (hb : ex (fun t : V × V => (bf t) ^ 2 * (ind (X k) t.1 * ind (X l) t.2)) ≤
      σ * (ex (ind (X k)) * ex (ind (X l)))) :
    ex (fun x : K → V => (∏ j, ind (X j) (x j)) * |bf (x k, x l)|) ≤
      Real.sqrt σ * ∏ j, ex (ind (X j)) := by
  have hμ : ∀ j, 0 ≤ ex (ind (X j)) := fun j => CA_ex_nonneg _ (fun x => CA_ind_nonneg _ _)
  rcases isEmpty_or_nonempty V with hV | hV
  · have hE : IsEmpty (K → V) := ⟨fun x => hV.elim (x k)⟩
    have h0 : ex (fun x : K → V => (∏ j, ind (X j) (x j)) * |bf (x k, x l)|) = 0 := by
      unfold ex
      simp
    rw [h0]
    exact mul_nonneg (Real.sqrt_nonneg _) (Finset.prod_nonneg (fun j _ => hμ j))
  · -- the factors away from `k`, `l`
    have hg1 : ∀ j, ex (fun v : V => if j = k ∨ j = l then (1 : ℝ) else ind (X j) v) =
        if j = k ∨ j = l then 1 else ex (ind (X j)) := by
      intro j
      split_ifs
      · exact CA_ex_one
      · rfl
    have hP : 0 ≤ ∏ j, (if j = k ∨ j = l then (1 : ℝ) else ex (ind (X j))) := by
      apply Finset.prod_nonneg
      intro j _
      split_ifs
      · exact zero_le_one
      · exact hμ j
    -- the inner mean over the pair of coordinates
    have hin : ∀ x : K → V,
        ex (fun t : V × V =>
          (∏ j, ind (X j) (Function.update (Function.update x k t.1) l t.2 j)) *
            |bf (Function.update (Function.update x k t.1) l t.2 k,
              Function.update (Function.update x k t.1) l t.2 l)|) =
        (∏ j, if j = k ∨ j = l then (1 : ℝ) else ind (X j) (x j)) *
          ex (fun t : V × V => ind (X k) t.1 * ind (X l) t.2 * |bf t|) := by
      intro x
      rw [← CA_ex_const_mul]
      congr 1
      funext t
      have h1 : ∀ j, ind (X j) (Function.update (Function.update x k t.1) l t.2 j) =
          if j = k then ind (X k) t.1 else if j = l then ind (X l) t.2
            else ind (X j) (x j) := by
        intro j
        by_cases h1 : j = l
        · subst h1
          simp [hkl.symm]
        · by_cases h2 : j = k
          · subst h2
            simp [hkl]
          · simp [h1, h2]
      simp_rw [h1]
      rw [CA_prod_split k l hkl]
      simp [Function.update_of_ne hkl, mul_assoc]
    rw [ex_update_pair k l]
    simp_rw [hin]
    rw [CA_ex_mul_const, ex_pi_prod (fun j v => if j = k ∨ j = l then (1 : ℝ) else ind (X j) v)]
    simp_rw [hg1]
    have hsplit : ∏ j, ex (ind (X j)) =
        (∏ j, if j = k ∨ j = l then (1 : ℝ) else ex (ind (X j))) *
          (ex (ind (X k)) * ex (ind (X l))) := by
      rw [← CA_prod_split k l hkl]
      apply Finset.prod_congr rfl
      intro j _
      by_cases h1 : j = k
      · subst h1
        simp
      · by_cases h2 : j = l
        · subst h2
          simp [h1]
        · simp [h1, h2]
    rw [hsplit]
    calc (∏ j, if j = k ∨ j = l then (1 : ℝ) else ex (ind (X j))) *
          ex (fun t : V × V => ind (X k) t.1 * ind (X l) t.2 * |bf t|)
        ≤ (∏ j, if j = k ∨ j = l then (1 : ℝ) else ex (ind (X j))) *
          (Real.sqrt σ * (ex (ind (X k)) * ex (ind (X l)))) :=
          mul_le_mul_of_nonneg_left (CA_pair (X k) (X l) bf σ hσ hb) hP
      _ = Real.sqrt σ * ((∏ j, if j = k ∨ j = l then (1 : ℝ) else ex (ind (X j))) *
          (ex (ind (X k)) * ex (ind (X l)))) := by ring

end CA

/-! `cnt2_c` (helpers `CD_*`). The `c` term at order 2: for fixed coordinates other than `k`, `l`
the remaining factors are a constant in `{0, 1}` times an indicator of `x k` times an indicator
of `x l`, because no edge of `Γ` joins `k` and `l`. -/
section CD

/-- A function of a pair is a *rectangle* if it is an indicator of the first coordinate times an
indicator of the second coordinate (the identically zero function is one, with empty sets). -/
def CD_rect {V : Type} [DecidableEq V] (W : V × V → ℝ) : Prop :=
  ∃ S₁ S₂ : Finset V, ∀ t : V × V, W t = ind S₁ t.1 * ind S₂ t.2

lemma CD_ind01 {Ω : Type} [DecidableEq Ω] (S : Finset Ω) (x : Ω) :
    ind S x = 0 ∨ ind S x = 1 := by
  unfold ind
  split_ifs
  · exact Or.inr rfl
  · exact Or.inl rfl

lemma CD_ind_inter {Ω : Type} [DecidableEq Ω] (S T : Finset Ω) (x : Ω) :
    ind (S ∩ T) x = ind S x * ind T x := by
  unfold ind
  by_cases hS : x ∈ S <;> by_cases hT : x ∈ T <;> simp [hS, hT]

lemma CD_rect_one {V : Type} [Fintype V] [DecidableEq V] :
    CD_rect (fun _ : V × V => (1 : ℝ)) :=
  ⟨univ, univ, fun t => by simp [ind]⟩

lemma CD_rect_mul {V : Type} [DecidableEq V] {W W' : V × V → ℝ} (h : CD_rect W)
    (h' : CD_rect W') : CD_rect (fun t => W t * W' t) := by
  obtain ⟨S₁, S₂, hS⟩ := h
  obtain ⟨T₁, T₂, hT⟩ := h'
  refine ⟨S₁ ∩ T₁, S₂ ∩ T₂, fun t => ?_⟩
  show W t * W' t = ind (S₁ ∩ T₁) t.1 * ind (S₂ ∩ T₂) t.2
  rw [CD_ind_inter, CD_ind_inter, hS, hT]
  ring

lemma CD_rect_prod {V ι : Type} [Fintype V] [DecidableEq V] (s : Finset ι)
    (f : ι → V × V → ℝ) (h : ∀ i ∈ s, CD_rect (f i)) :
    CD_rect (fun t => ∏ i ∈ s, f i t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (CD_rect_one (V := V))
  | insert a s ha ih =>
    have h3 := CD_rect_mul (h a (mem_insert_self a s))
      (ih (fun i hi => h i (mem_insert_of_mem hi)))
    have h4 : (fun t : V × V => ∏ i ∈ insert a s, f i t) =
        fun t => f a t * ∏ i ∈ s, f i t := by
      funext t
      rw [Finset.prod_insert ha]
    rw [h4]
    exact h3

/-- A `{0, 1}`-valued function of the first coordinate alone is a rectangle. -/
lemma CD_rect_fst {V : Type} [Fintype V] [DecidableEq V] (h : V × V → ℝ)
    (h01 : ∀ t, h t = 0 ∨ h t = 1) (hd : ∀ u v v', h (u, v) = h (u, v')) : CD_rect h := by
  classical
  refine ⟨univ.filter (fun u => ∃ v, h (u, v) = 1), univ, fun t => ?_⟩
  obtain ⟨u, v⟩ := t
  simp only [ind, mem_univ, if_true, mul_one, mem_filter, true_and]
  rcases h01 (u, v) with h0 | h1
  · rw [h0, if_neg]
    rintro ⟨v', hv'⟩
    rw [hd u v' v, h0] at hv'
    exact zero_ne_one hv'
  · rw [h1, if_pos ⟨v, h1⟩]

/-- A `{0, 1}`-valued function of the second coordinate alone is a rectangle. -/
lemma CD_rect_snd {V : Type} [Fintype V] [DecidableEq V] (h : V × V → ℝ)
    (h01 : ∀ t, h t = 0 ∨ h t = 1) (hd : ∀ u u' v, h (u, v) = h (u', v)) : CD_rect h := by
  classical
  refine ⟨univ, univ.filter (fun v => ∃ u, h (u, v) = 1), fun t => ?_⟩
  obtain ⟨u, v⟩ := t
  simp only [ind, mem_univ, if_true, one_mul, mem_filter, true_and]
  rcases h01 (u, v) with h0 | h1
  · rw [h0, if_neg]
    rintro ⟨u', hu'⟩
    rw [hd u' u v, h0] at hu'
    exact zero_ne_one hu'
  · rw [h1, if_pos ⟨u, h1⟩]

/-- A vertex indicator at the resampled configuration is a rectangle. -/
lemma CD_rect_vertex {K V : Type} [DecidableEq K] [Fintype V] [DecidableEq V]
    (S : Finset V) (k l a : K) (x : K → V) :
    CD_rect (fun t : V × V =>
      ind S (Function.update (Function.update x k t.1) l t.2 a)) := by
  by_cases hl : a = l
  · apply CD_rect_snd _ (fun t => CD_ind01 _ _)
    intro u u' v
    simp only [hl, Function.update_self]
  · apply CD_rect_fst _ (fun t => CD_ind01 _ _)
    intro u v v'
    simp only [Function.update_of_ne hl]

/-- An edge indicator at the resampled configuration is a rectangle, unless the edge joins the
two resampled coordinates. -/
lemma CD_rect_edge {K V : Type} [DecidableEq K] [Fintype V] [DecidableEq V]
    (S : Finset (V × V)) (k l a b : K) (hkl : k ≠ l) (hab : ¬ (a = k ∧ b = l))
    (hba : ¬ (a = l ∧ b = k)) (x : K → V) :
    CD_rect (fun t : V × V =>
      ind S (Function.update (Function.update x k t.1) l t.2 a,
        Function.update (Function.update x k t.1) l t.2 b)) := by
  by_cases hl : a ≠ l ∧ b ≠ l
  · apply CD_rect_fst _ (fun t => CD_ind01 _ _)
    intro u v v'
    simp only [Function.update_of_ne hl.1, Function.update_of_ne hl.2]
  · by_cases hk : a ≠ k ∧ b ≠ k
    · apply CD_rect_snd _ (fun t => CD_ind01 _ _)
      intro u u' v
      simp only [Function.update_apply, if_neg hk.1, if_neg hk.2]
    · exfalso
      by_cases ha : a = l
      · by_cases hb : b = k
        · exact hba ⟨ha, hb⟩
        · exact hk ⟨fun h => hkl (h.symm.trans ha), hb⟩
      · by_cases hb : b = l
        · by_cases ha' : a = k
          · exact hab ⟨ha', hb⟩
          · exact hk ⟨ha', fun h => hkl (h.symm.trans hb)⟩
        · exact hl ⟨ha, hb⟩

/-- A mean of a function bounded by `η ≥ 0` in absolute value is bounded by `η`. -/
lemma CD_abs_ex_le {Ω : Type} [Fintype Ω] (g : Ω → ℝ) (η : ℝ) (hη : 0 ≤ η)
    (h : ∀ x, |g x| ≤ η) : |ex g| ≤ η := by
  unfold ex
  rcases Nat.eq_zero_or_pos (Fintype.card Ω) with h0 | hpos
  · rw [h0]
    simpa using hη
  · have hc : (0 : ℝ) < (Fintype.card Ω : ℝ) := by exact_mod_cast hpos
    rw [abs_div, abs_of_pos hc, div_le_iff₀ hc]
    calc |∑ x, g x| ≤ ∑ x, |g x| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _x : Ω, η := Finset.sum_le_sum (fun x _ => h x)
      _ = η * (Fintype.card Ω : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]

lemma cnt2_c {K V : Type} [Fintype K] [DecidableEq K] [Fintype V] [DecidableEq V]
    (Γ : Finset (K × K)) (X : K → Finset V) (G : K → K → Finset (V × V)) (k l : K)
    (hkl : k ≠ l) (h1 : (k, l) ∉ Γ) (h2 : (l, k) ∉ Γ) (cf : V × V → ℝ) (η : ℝ)
    (hc : ∀ S₁ S₂ : Finset V, |ex (fun t : V × V => cf t * (ind S₁ t.1 * ind S₂ t.2))| ≤ η) :
    |ex (fun x : K → V => (∏ j, ind (X j) (x j)) *
      (∏ e ∈ Γ, ind (G e.1 e.2) (x e.1, x e.2)) * cf (x k, x l))| ≤ η := by
  have hη : 0 ≤ η := le_trans (abs_nonneg _) (hc ∅ ∅)
  rw [ex_update_pair k l]
  apply CD_abs_ex_le _ _ hη
  intro x
  have hW : CD_rect (fun t : V × V =>
      (∏ j, ind (X j) (Function.update (Function.update x k t.1) l t.2 j)) *
      ∏ e ∈ Γ, ind (G e.1 e.2) (Function.update (Function.update x k t.1) l t.2 e.1,
        Function.update (Function.update x k t.1) l t.2 e.2)) := by
    apply CD_rect_mul
    · exact CD_rect_prod _ _ (fun j _ => CD_rect_vertex (X j) k l j x)
    · refine CD_rect_prod _ _ (fun e he => CD_rect_edge (G e.1 e.2) k l e.1 e.2 hkl ?_ ?_ x)
      · rintro ⟨he1, he2⟩
        exact h1 (by rw [← he1, ← he2]; exact he)
      · rintro ⟨he1, he2⟩
        exact h2 (by rw [← he1, ← he2]; exact he)
  obtain ⟨S₁, S₂, hS⟩ := hW
  have hfun : (fun t : V × V =>
      (∏ j, ind (X j) (Function.update (Function.update x k t.1) l t.2 j)) *
      (∏ e ∈ Γ, ind (G e.1 e.2) (Function.update (Function.update x k t.1) l t.2 e.1,
        Function.update (Function.update x k t.1) l t.2 e.2)) *
      cf (Function.update (Function.update x k t.1) l t.2 k,
        Function.update (Function.update x k t.1) l t.2 l)) =
      fun t : V × V => cf t * (ind S₁ t.1 * ind S₂ t.2) := by
    funext t
    have hSt := hS t
    simp only at hSt
    rw [hSt, Function.update_self, Function.update_of_ne hkl, Function.update_self, mul_comm]
  rw [hfun]
  exact hc S₁ S₂

end CD

/-! `cnt2_step` (helpers `CE_*`). Adding one edge to the graph (Tao Lemma 4.3 for bundles of order
2, one step of the induction on `r`). -/
section CE

lemma CE_ind_nonneg {Ω : Type} [DecidableEq Ω] (S : Finset Ω) (x : Ω) : 0 ≤ ind S x := by
  unfold ind; split_ifs <;> norm_num

lemma CE_ind_le_one {Ω : Type} [DecidableEq Ω] (S : Finset Ω) (x : Ω) : ind S x ≤ 1 := by
  unfold ind; split_ifs <;> norm_num

lemma CE_ex_sub {Ω : Type} [Fintype Ω] (f g b c : Ω → ℝ) (p : ℝ)
    (h : ∀ x, f x - p * g x = b x + c x) : ex f - p * ex g = ex b + ex c := by
  unfold ex
  rw [mul_div_assoc', ← sub_div, ← add_div, Finset.mul_sum, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  exact congrArg (· / _) (Finset.sum_congr rfl fun x _ => h x)

lemma CE_abs_ex_le {Ω : Type} [Fintype Ω] (f g : Ω → ℝ) (h : ∀ x, |f x| ≤ g x) :
    |ex f| ≤ ex g := by
  unfold ex
  rw [abs_div, Nat.abs_cast]
  exact div_le_div_of_nonneg_right
    ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => h x)) (Nat.cast_nonneg _)

lemma cnt2_step {K V : Type} [Fintype K] [DecidableEq K] [Fintype V] [DecidableEq V]
    (Γ : Finset (K × K)) (X : K → Finset V) (G : K → K → Finset (V × V)) (k l : K)
    (hkl : k ≠ l) (h1 : (k, l) ∉ Γ) (h2 : (l, k) ∉ Γ) (p : ℝ) (bf cf : V × V → ℝ) (σ η : ℝ)
    (hσ : 0 ≤ σ)
    (hdec : ∀ u ∈ X k, ∀ v ∈ X l, ind (G k l) (u, v) = p + bf (u, v) + cf (u, v))
    (hb : ex (fun t : V × V => (bf t) ^ 2 * (ind (X k) t.1 * ind (X l) t.2)) ≤
      σ * (ex (ind (X k)) * ex (ind (X l))))
    (hc : ∀ S₁ S₂ : Finset V, |ex (fun t : V × V => cf t * (ind S₁ t.1 * ind S₂ t.2))| ≤ η) :
    |hom2 (insert (k, l) Γ) X G - p * hom2 Γ X G| ≤
      Real.sqrt σ * ∏ j, ex (ind (X j)) + η := by
  set vert : (K → V) → ℝ := fun x => ∏ j, ind (X j) (x j) with hvert
  set edg : (K → V) → ℝ := fun x => ∏ e ∈ Γ, ind (G e.1 e.2) (x e.1, x e.2) with hedg
  have hv0 : ∀ x, 0 ≤ vert x := fun x => Finset.prod_nonneg fun j _ => CE_ind_nonneg _ _
  have he0 : ∀ x, 0 ≤ edg x := fun x => Finset.prod_nonneg fun e _ => CE_ind_nonneg _ _
  have he1 : ∀ x, edg x ≤ 1 := fun x =>
    Finset.prod_le_one (fun e _ => CE_ind_nonneg _ _) (fun e _ => CE_ind_le_one _ _)
  have key : hom2 (insert (k, l) Γ) X G - p * hom2 Γ X G =
      ex (fun x => vert x * edg x * bf (x k, x l)) +
        ex (fun x => vert x * edg x * cf (x k, x l)) := by
    unfold hom2
    refine CE_ex_sub _ _ _ _ p fun x => ?_
    rw [Finset.prod_insert h1]
    change vert x * (ind (G k l) (x k, x l) * edg x) - p * (vert x * edg x) = _
    by_cases hx : x k ∈ X k ∧ x l ∈ X l
    · rw [hdec _ hx.1 _ hx.2]; ring
    · have h0 : vert x = 0 := by
        rcases not_and_or.mp hx with h | h
        · exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp [ind, h])
        · exact Finset.prod_eq_zero (Finset.mem_univ l) (by simp [ind, h])
      rw [h0]; ring
  rw [key]
  refine (abs_add_le _ _).trans (add_le_add ?_ (cnt2_c Γ X G k l hkl h1 h2 cf η hc))
  refine (CE_abs_ex_le _ (fun x => vert x * |bf (x k, x l)|) fun x => ?_).trans
    (cnt2_b X k l hkl bf σ hσ hb)
  rw [abs_mul, abs_mul, abs_of_nonneg (hv0 x), abs_of_nonneg (he0 x), mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_left (abs_nonneg _) (he1 x)) (hv0 x)

end CE

/-! `cnt2` (helpers `C2_*`). Counting lemma at order 2 (Tao Lemma 4.3 for bundles of order 2), for
an arbitrary directed graph `Γ` on `K` without loops and without a pair of opposite edges. -/
section C2

lemma cnt2 {K V : Type} [Fintype K] [DecidableEq K] [Fintype V] [DecidableEq V]
    (Γ : Finset (K × K)) (hΓ : ∀ e ∈ Γ, (e.2, e.1) ∉ Γ)
    (X : K → Finset V) (G : K → K → Finset (V × V)) (p : K → K → ℝ)
    (bf cf : K → K → V × V → ℝ) (σ η : ℝ) (hσ : 0 ≤ σ) (hη : 0 ≤ η)
    (hp : ∀ e ∈ Γ, 0 ≤ p e.1 e.2 ∧ p e.1 e.2 ≤ 1)
    (hdec : ∀ e ∈ Γ, ∀ u ∈ X e.1, ∀ v ∈ X e.2,
      ind (G e.1 e.2) (u, v) = p e.1 e.2 + bf e.1 e.2 (u, v) + cf e.1 e.2 (u, v))
    (hb : ∀ e ∈ Γ, ex (fun t : V × V => (bf e.1 e.2 t) ^ 2 * (ind (X e.1) t.1 * ind (X e.2) t.2)) ≤
      σ * (ex (ind (X e.1)) * ex (ind (X e.2))))
    (hc : ∀ e ∈ Γ, ∀ S₁ S₂ : Finset V,
      |ex (fun t : V × V => cf e.1 e.2 t * (ind S₁ t.1 * ind S₂ t.2))| ≤ η) :
    |hom2 Γ X G - (∏ k, ex (ind (X k))) * ∏ e ∈ Γ, p e.1 e.2| ≤
      (Γ.card : ℝ) * (Real.sqrt σ * ∏ k, ex (ind (X k)) + η) := by
  have _ : 0 ≤ η := hη
  revert hΓ hp hdec hb hc
  refine Finset.induction_on Γ ?_ ?_
  · intro _ _ _ _ _
    have h0 : hom2 (∅ : Finset (K × K)) X G = ∏ k, ex (ind (X k)) := by
      unfold hom2
      simp only [Finset.prod_empty, mul_one]
      exact ex_pi_prod (fun k => ind (X k))
    rw [h0, Finset.prod_empty, mul_one, sub_self, abs_zero, Finset.card_empty, Nat.cast_zero,
      zero_mul]
  · rintro ⟨k, l⟩ Γ he ih hΓ hp hdec hb hc
    have hm : ∀ e ∈ Γ, e ∈ insert (k, l) Γ := fun e h => Finset.mem_insert_of_mem h
    have h0 : (k, l) ∈ insert (k, l) Γ := Finset.mem_insert_self _ _
    have hlk : (l, k) ∉ insert (k, l) Γ := hΓ _ h0
    have hkl : k ≠ l := by
      rintro rfl
      exact hlk h0
    have h2 : (l, k) ∉ Γ := fun h => hlk (Finset.mem_insert_of_mem h)
    have ih' := ih (fun e h h' => hΓ e (hm e h) (hm _ h')) (fun e h => hp e (hm e h))
      (fun e h => hdec e (hm e h)) (fun e h => hb e (hm e h)) (fun e h => hc e (hm e h))
    have hs := cnt2_step Γ X G k l hkl he h2 (p k l) (bf k l) (cf k l) σ η hσ
      (hdec _ h0) (hb _ h0) (hc _ h0)
    obtain ⟨hp0, hp1⟩ := hp _ h0
    rw [Finset.prod_insert he, Finset.card_insert_of_notMem he, Nat.cast_add, Nat.cast_one]
    set M := ∏ k, ex (ind (X k))
    set A := Real.sqrt σ * M + η
    have hsplit : hom2 (insert (k, l) Γ) X G - M * (p k l * ∏ e ∈ Γ, p e.1 e.2) =
        (hom2 (insert (k, l) Γ) X G - p k l * hom2 Γ X G) +
          p k l * (hom2 Γ X G - M * ∏ e ∈ Γ, p e.1 e.2) := by ring
    have hpm : |p k l * (hom2 Γ X G - M * ∏ e ∈ Γ, p e.1 e.2)| ≤ (Γ.card : ℝ) * A := by
      rw [abs_mul, abs_of_nonneg hp0]
      exact (mul_le_of_le_one_left (abs_nonneg _) hp1).trans ih'
    rw [hsplit]
    calc _ ≤ A + (Γ.card : ℝ) * A := (abs_add_le _ _).trans (add_le_add hs hpm)
      _ = _ := by ring

end C2

/-! `homp_cnt` (helpers `HC_*`). The order 2 counting lemma for a pull-back of the complete graph on
`Fin 4`, from the decomposition `Dec2`. -/
section HC

lemma homp_cnt {K V : Type} [Fintype K] [DecidableEq K] [Fintype V] [DecidableEq V]
    (φ : K → Fin 4) (X : Fin 4 → Finset V) (G : Fin 4 → Fin 4 → Finset (V × V))
    (p : Fin 4 → Fin 4 → ℝ) (bf cf : Fin 4 → Fin 4 → V × V → ℝ) (σ η : ℝ)
    (hσ : 0 ≤ σ) (hη : 0 ≤ η) (hd : Dec2 X G p bf cf σ η) :
    |homp φ X G - (∏ k, ex (ind (X (φ k)))) * ∏ e ∈ KK φ, p (φ e.1) (φ e.2)| ≤
      ((KK φ).card : ℝ) * (Real.sqrt σ * ∏ k, ex (ind (X (φ k))) + η) := by
  have hlt : ∀ e ∈ KK φ, φ e.1 < φ e.2 := fun e he => (Finset.mem_filter.mp he).2
  have hasym : ∀ e ∈ KK φ, (e.2, e.1) ∉ KK φ := fun e he he' =>
    lt_asymm (hlt e he) (hlt _ he')
  exact cnt2 (KK φ) hasym
    (fun k => X (φ k)) (fun k l => G (φ k) (φ l)) (fun k l => p (φ k) (φ l))
    (fun k l => bf (φ k) (φ l)) (fun k l => cf (φ k) (φ l)) σ η hσ hη
    (fun e he => ⟨hd.p_nonneg _ _ (hlt e he), hd.p_le_one _ _ (hlt e he)⟩)
    (fun e he => hd.dec _ _ (hlt e he)) (fun e he => hd.bsmall _ _ (hlt e he))
    (fun e he => hd.csmall _ _ (hlt e he))

end HC

/-! `ex_cfg` (helpers `XC_*`). Fubini for a point configuration split into the coordinate `i` and
the triple of face `i`. -/
section XC

/-- The triple of face `i` of `x`, as a vector, is the removal of the coordinate `i`. -/
lemma XC_vec_tr {V : Type} (i : Fin 4) (x : Fin 4 → V) :
    (![(tr i x).1, (tr i x).2.1, (tr i x).2.2] : Fin 3 → V) = Fin.removeNth i x := by
  funext j
  fin_cases j <;> rfl

/-- A point configuration is rebuilt from its coordinate `i` and its face `i`. -/
lemma XC_cfg_tr {V : Type} (i : Fin 4) (x : Fin 4 → V) : cfg i (x i) (tr i x) = x := by
  unfold cfg
  rw [XC_vec_tr]
  exact Fin.insertNth_self_removeNth i x

/-- The bijection `(t, u) ↦ cfg i u t`, with inverse `x ↦ (tr i x, x i)`. -/
def XC_equiv {V : Type} (i : Fin 4) : (V × V × V) × V ≃ (Fin 4 → V) where
  toFun p := cfg i p.2 p.1
  invFun x := (tr i x, x i)
  left_inv p := by
    obtain ⟨t, u⟩ := p
    simp only [tr_cfg, cfg_same]
  right_inv x := XC_cfg_tr i x

lemma ex_cfg {V : Type} [Fintype V] (i : Fin 4) (F : (Fin 4 → V) → ℝ) :
    ex F = ex (fun t : V × V × V => ex (fun u : V => F (cfg i u t))) := by
  rw [← ex_equiv (XC_equiv (V := V) i) F]
  exact ex_prod (fun p : (V × V × V) × V => F (cfg i p.2 p.1))

end XC

/-! `w4_cfg` (helpers `WC_*`). The weight of the configuration `cfg i u t` factorises into the
weight of the triple `t` and the factors that involve the vertex `u` at the coordinate `i`. -/
section WC

/-- The six edges of `K_4`. -/
lemma WC_KK_id : KK (id : Fin 4 → Fin 4) = {(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)} := by
  decide

lemma WC_cfg0 {V : Type} (u a b c : V) : cfg 0 u (a, b, c) = ![u, a, b, c] := by
  funext j; fin_cases j <;> simp [cfg, Fin.insertNth, Fin.succAboveCases]

lemma WC_cfg1 {V : Type} (u a b c : V) : cfg 1 u (a, b, c) = ![a, u, b, c] := by
  funext j; fin_cases j <;> simp [cfg, Fin.insertNth, Fin.succAboveCases]

lemma WC_cfg2 {V : Type} (u a b c : V) : cfg 2 u (a, b, c) = ![a, b, u, c] := by
  funext j; fin_cases j <;> simp [cfg, Fin.insertNth, Fin.succAboveCases]

lemma WC_cfg3 {V : Type} (u a b c : V) : cfg 3 u (a, b, c) = ![a, b, c, u] := by
  funext j; fin_cases j <;> simp [cfg, Fin.insertNth, Fin.succAboveCases]
  rfl

lemma w4_cfg {V : Type} [Fintype V] [DecidableEq V] (X : Fin 4 → Finset V)
    (G : Fin 4 → Fin 4 → Finset (V × V)) (i : Fin 4) (u : V) (t : V × V × V) :
    w4 X G (cfg i u t) = triw X G i t * (ind (X i) u *
      (adj G (i.succAbove 0) i t.1 u * adj G (i.succAbove 1) i t.2.1 u *
        adj G (i.succAbove 2) i t.2.2 u)) := by
  obtain ⟨a, b, c⟩ := t
  unfold w4
  rw [WC_KK_id]
  fin_cases i
  · simp [WC_cfg0, triw, adj, Fin.prod_univ_four, Fin.succAbove]; ring
  · simp [WC_cfg1, triw, adj, Fin.prod_univ_four, Fin.succAbove]; ring
  · simp [WC_cfg2, triw, adj, Fin.prod_univ_four, Fin.succAbove]; ring
  · simp [WC_cfg3, triw, adj, Fin.prod_univ_four, Fin.succAbove]; ring

end WC

/-! `face_fubini` (helpers `FF_*`). Integrating out the coordinate `i`. -/
section FF

lemma face_fubini {V : Type} [Fintype V] [DecidableEq V] (X : Fin 4 → Finset V)
    (G : Fin 4 → Fin 4 → Finset (V × V)) (i : Fin 4) (h : V × V × V → ℝ) :
    ex (fun x : Fin 4 → V => w4 X G x * h (tr i x)) =
      ex (fun t : V × V × V => triw X G i t * lnk X G i t * h t) := by
  rw [ex_cfg i]
  congr 1
  funext t
  simp only [tr_cfg, w4_cfg, lnk, ex]
  rw [mul_assoc, mul_comm (_ / _) (h t), ← mul_assoc, mul_div_assoc', Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun u _ => by ring

end FF

/-! `triw_hom` (helpers `TH_*`). The mean of the face weight is the triangle count. -/
section TH

/-- The equivalence `(Fin 3 → V) ≃ V × V × V`, `x ↦ (x 0, x 1, x 2)`. -/
def TH_equiv {V : Type} : (Fin 3 → V) ≃ V × V × V where
  toFun x := (x 0, x 1, x 2)
  invFun t := ![t.1, t.2.1, t.2.2]
  left_inv x := by
    funext j
    fin_cases j <;> rfl
  right_inv t := rfl

/-- The pull-back of the complete graph along the face `i` is the triangle on `Fin 3`. -/
lemma TH_KK (i : Fin 4) :
    KK i.succAbove = ({(0, 1), (0, 2), (1, 2)} : Finset (Fin 3 × Fin 3)) := by
  revert i
  decide

lemma triw_hom {V : Type} [Fintype V] [DecidableEq V] (X : Fin 4 → Finset V)
    (G : Fin 4 → Fin 4 → Finset (V × V)) (i : Fin 4) :
    ex (triw X G i) = homp i.succAbove X G := by
  rw [homp, hom2, ← ex_equiv (TH_equiv (V := V)) (triw X G i), TH_KK i]
  congr 1
  funext x
  simp only [TH_equiv, Fin.prod_univ_three, triw]
  rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
  exact congrArg (_ * ·) (mul_assoc _ _ _)

end TH

/-! `dbl_hom` (helpers `DH_*`). The doubled count (Tao's bundle `K ⊕ K` glued along the face): the
mean of `triw * lnk ^ 2` is the count of `K_4` with the vertex `i` doubled, which is the
pull-back of the complete graph along `dbl i : Option (Fin 4) → Fin 4`. -/
section DH

/-- A constant factor comes out of a mean. -/
lemma DH_ex_mul {α : Type} [Fintype α] (c : ℝ) (g : α → ℝ) :
    ex (fun a => c * g a) = c * ex g := by
  unfold ex
  rw [← Finset.mul_sum, mul_div_assoc]

/-- The factor of an ordered pair of indices: `r` if the pair is an edge of the complete graph on
`Fin 4`, and `1` otherwise (keeps the decidability instances out of the computation). -/
def DH_sel (a b : Fin 4) (r : ℝ) : ℝ := if a < b then r else 1

lemma DH_sel_self (a : Fin 4) (r : ℝ) : DH_sel a a r = 1 := if_neg (lt_irrefl a)

/-- A product over the edges of a pulled back graph as a double product over the vertices. -/
lemma DH_kk {K : Type} [Fintype K] [DecidableEq K] (φ : K → Fin 4) (f : K × K → ℝ) :
    ∏ e ∈ KK φ, f e = ∏ a, ∏ b, DH_sel (φ a) (φ b) (f (a, b)) := by
  unfold KK DH_sel
  rw [Finset.prod_filter, Fintype.prod_prod_type]

/-- The edges between the second copy `none` of the vertex `i` and the vertices `some a`,
`a ≠ i`, are the three `adj` factors of `lnk`. -/
lemma DH_adj {V : Type} [DecidableEq V] (G : Fin 4 → Fin 4 → Finset (V × V)) (i : Fin 4)
    (x : Fin 4 → V) (u : V) :
    (∏ b : Fin 4, DH_sel i b (ind (G i b) (u, x b))) *
        (∏ a : Fin 4, DH_sel a i (ind (G a i) (x a, u))) =
      adj G (i.succAbove 0) i (x (i.succAbove 0)) u * adj G (i.succAbove 1) i (x (i.succAbove 1)) u *
        adj G (i.succAbove 2) i (x (i.succAbove 2)) u := by
  have h : ∀ k : Fin 3,
      DH_sel i (i.succAbove k) (ind (G i (i.succAbove k)) (u, x (i.succAbove k))) *
          DH_sel (i.succAbove k) i (ind (G (i.succAbove k) i) (x (i.succAbove k), u)) =
        adj G (i.succAbove k) i (x (i.succAbove k)) u := by
    intro k
    unfold adj DH_sel
    rcases lt_or_gt_of_ne (Fin.succAbove_ne i k) with hk | hk
    · rw [if_neg (not_lt.mpr hk.le), if_pos hk, if_pos hk, one_mul]
    · rw [if_pos hk, if_neg (not_lt.mpr hk.le), if_neg (not_lt.mpr hk.le), mul_one]
  rw [← Finset.prod_mul_distrib, Fin.prod_univ_succAbove _ i, Fin.prod_univ_three, h 0, h 1, h 2,
    DH_sel_self, DH_sel_self, one_mul, one_mul]

/-- The weight of a configuration of the doubled graph: the weight of the four original
vertices times the factors of `lnk` at the second copy of the vertex `i`. -/
lemma DH_point {V : Type} [Fintype V] [DecidableEq V] (X : Fin 4 → Finset V)
    (G : Fin 4 → Fin 4 → Finset (V × V)) (i : Fin 4) (y : Option (Fin 4) → V) :
    (∏ k, ind (X (dbl i k)) (y k)) *
        ∏ e ∈ KK (dbl i), ind (G (dbl i e.1) (dbl i e.2)) (y e.1, y e.2) =
      w4 X G (fun a => y (some a)) * (ind (X i) (y none) *
        (adj G (i.succAbove 0) i (y (some (i.succAbove 0))) (y none) *
          adj G (i.succAbove 1) i (y (some (i.succAbove 1))) (y none) *
          adj G (i.succAbove 2) i (y (some (i.succAbove 2))) (y none))) := by
  rw [← DH_adj G i (fun a => y (some a)) (y none)]
  unfold w4
  rw [DH_kk, DH_kk]
  simp only [Fintype.prod_option, dbl, Option.elim, id, DH_sel_self, one_mul,
    Finset.prod_mul_distrib]
  ring

lemma dbl_hom {V : Type} [Fintype V] [DecidableEq V] (X : Fin 4 → Finset V)
    (G : Fin 4 → Fin 4 → Finset (V × V)) (i : Fin 4) :
    ex (fun t => triw X G i t * (lnk X G i t) ^ 2) = homp (dbl i) X G := by
  have hL : ex (fun t => triw X G i t * (lnk X G i t) ^ 2) =
      ex (fun x : Fin 4 → V => w4 X G x * lnk X G i (tr i x)) := by
    rw [face_fubini X G i (lnk X G i)]
    exact congrArg ex (funext fun t => by ring)
  have hR : homp (dbl i) X G =
      ex (fun y : Option (Fin 4) → V => w4 X G (fun a => y (some a)) * (ind (X i) (y none) *
        (adj G (i.succAbove 0) i (y (some (i.succAbove 0))) (y none) *
          adj G (i.succAbove 1) i (y (some (i.succAbove 1))) (y none) *
          adj G (i.succAbove 2) i (y (some (i.succAbove 2))) (y none)))) :=
    congrArg ex (funext fun y => DH_point X G i y)
  rw [hL, hR,
    ← ex_equiv ((Equiv.piOptionEquivProd (β := fun _ : Option (Fin 4) => V)).trans
      (Equiv.prodComm V (Fin 4 → V))).symm, ex_prod]
  refine congrArg ex (funext fun x => ?_)
  exact (DH_ex_mul (w4 X G x) _).symm

end DH

/-! `cnt3_b` (helpers `CB_*`). The `b` term at order 3 (Tao (39), (40)): Cauchy-Schwarz. -/
section CB

lemma CB_ind_idem {Ω : Type} [DecidableEq Ω] (S : Finset Ω) (x : Ω) :
    ind S x * ind S x = ind S x := by
  unfold ind; split_ifs <;> norm_num

lemma CB_triw_idem {V : Type} [DecidableEq V] (X : Fin 4 → Finset V)
    (G : Fin 4 → Fin 4 → Finset (V × V)) (i : Fin 4) (t : V × V × V) :
    triw X G i t * triw X G i t = triw X G i t := by
  unfold triw
  set a := ind (X (i.succAbove 0)) t.1
  set b := ind (X (i.succAbove 1)) t.2.1
  set c := ind (X (i.succAbove 2)) t.2.2
  set d := ind (G (i.succAbove 0) (i.succAbove 1)) (t.1, t.2.1)
  set e := ind (G (i.succAbove 0) (i.succAbove 2)) (t.1, t.2.2)
  set f := ind (G (i.succAbove 1) (i.succAbove 2)) (t.2.1, t.2.2)
  have ha : a * a = a := CB_ind_idem _ _
  have hb : b * b = b := CB_ind_idem _ _
  have hc : c * c = c := CB_ind_idem _ _
  have hd : d * d = d := CB_ind_idem _ _
  have he : e * e = e := CB_ind_idem _ _
  have hf : f * f = f := CB_ind_idem _ _
  calc a * b * c * (d * e * f) * (a * b * c * (d * e * f))
      = (a * a) * (b * b) * (c * c) * ((d * d) * (e * e) * (f * f)) := by ring
    _ = a * b * c * (d * e * f) := by rw [ha, hb, hc, hd, he, hf]

lemma CB_ex_nonneg {Ω : Type} [Fintype Ω] (f : Ω → ℝ) (hf : ∀ x, 0 ≤ f x) : 0 ≤ ex f := by
  unfold ex
  exact div_nonneg (Finset.sum_nonneg (fun x _ => hf x)) (Nat.cast_nonneg _)

lemma cnt3_b {V : Type} [Fintype V] [DecidableEq V] (X : Fin 4 → Finset V)
    (G : Fin 4 → Fin 4 → Finset (V × V)) (i : Fin 4) (bf : V × V × V → ℝ) (σ : ℝ) (hσ : 0 ≤ σ)
    (hb : ex (fun t => (bf t) ^ 2 * triw X G i t) ≤ σ * ex (triw X G i)) :
    ex (fun x : Fin 4 → V => w4 X G x * |bf (tr i x)|) ≤
      Real.sqrt (σ * ex (triw X G i) * ex (fun t => triw X G i t * (lnk X G i t) ^ 2)) := by
  have _ : 0 ≤ σ := hσ
  have hT := CB_triw_idem X G i
  rw [face_fubini X G i (fun t => |bf t|)]
  have hcs := ex_cs (fun t => |bf t| * triw X G i t) (fun t => triw X G i t * lnk X G i t)
  have e1 : (fun t => |bf t| * triw X G i t * (triw X G i t * lnk X G i t)) =
      (fun t => triw X G i t * lnk X G i t * |bf t|) := by
    funext t
    calc |bf t| * triw X G i t * (triw X G i t * lnk X G i t)
        = (triw X G i t * triw X G i t) * lnk X G i t * |bf t| := by ring
      _ = triw X G i t * lnk X G i t * |bf t| := by rw [hT t]
  have e2 : (fun t => (|bf t| * triw X G i t) ^ 2) = (fun t => (bf t) ^ 2 * triw X G i t) := by
    funext t
    calc (|bf t| * triw X G i t) ^ 2 = |bf t| ^ 2 * (triw X G i t * triw X G i t) := by ring
      _ = (bf t) ^ 2 * triw X G i t := by rw [sq_abs, hT t]
  have e3 : (fun t => (triw X G i t * lnk X G i t) ^ 2) =
      (fun t => triw X G i t * (lnk X G i t) ^ 2) := by
    funext t
    calc (triw X G i t * lnk X G i t) ^ 2 = (triw X G i t * triw X G i t) * (lnk X G i t) ^ 2 := by
          ring
      _ = triw X G i t * (lnk X G i t) ^ 2 := by rw [hT t]
  rw [e1, e2, e3] at hcs
  have hB : 0 ≤ ex (fun t => triw X G i t * (lnk X G i t) ^ 2) := by
    apply CB_ex_nonneg
    intro t
    rw [← hT t]
    exact mul_nonneg (mul_self_nonneg _) (sq_nonneg _)
  have key : (ex (fun t => triw X G i t * lnk X G i t * |bf t|)) ^ 2 ≤
      σ * ex (triw X G i) * ex (fun t => triw X G i t * (lnk X G i t) ^ 2) :=
    le_trans hcs (mul_le_mul_of_nonneg_right hb hB)
  exact le_trans (le_abs_self _) (Real.abs_le_sqrt key)

end CB

/-! `cnt3_c` (helpers `CC_*`). The `c` term at order 3 (Tao (38)): for a fixed value of the
coordinate `i`, every remaining factor (vertex indicators, pair indicators, and the indicators
of the other faces `j ≠ i`) depends on at most two of the three coordinates of face `i`, so the
product is an indicator of a set of pairs for each of the three pairs of the face, and `hc`
applies; then average over the coordinate `i`. -/
section CC

/-- A function of a triple is triadic: a product of three indicators of sets of pairs, one for
each of the three pairs of the triple. -/
def CC_Tri {V : Type} [DecidableEq V] (W : V × V × V → ℝ) : Prop :=
  ∃ S₁ S₂ S₃ : Finset (V × V), ∀ t : V × V × V,
    W t = ind S₁ (t.1, t.2.1) * ind S₂ (t.1, t.2.2) * ind S₃ (t.2.1, t.2.2)

lemma CC_ind01 {Ω : Type} [DecidableEq Ω] (S : Finset Ω) (x : Ω) : ind S x = 0 ∨ ind S x = 1 := by
  unfold ind
  split_ifs
  · exact Or.inr rfl
  · exact Or.inl rfl

lemma CC_adj01 {V : Type} [DecidableEq V] (G : Fin 4 → Fin 4 → Finset (V × V)) (a b : Fin 4)
    (u v : V) : adj G a b u v = 0 ∨ adj G a b u v = 1 := by
  unfold adj
  split_ifs
  · exact CC_ind01 _ _
  · exact CC_ind01 _ _

lemma CC_ind_inter {Ω : Type} [DecidableEq Ω] (S T : Finset Ω) (x : Ω) :
    ind (S ∩ T) x = ind S x * ind T x := by
  unfold ind
  by_cases h1 : x ∈ S <;> by_cases h2 : x ∈ T <;> simp [h1, h2]

lemma CC_ind_univ {Ω : Type} [Fintype Ω] [DecidableEq Ω] (x : Ω) :
    ind (univ : Finset Ω) x = 1 := by
  simp [ind]

lemma CC_tri_one {V : Type} [Fintype V] [DecidableEq V] :
    CC_Tri (fun _ : V × V × V => (1 : ℝ)) :=
  ⟨univ, univ, univ, fun t => by rw [CC_ind_univ, CC_ind_univ, CC_ind_univ, mul_one, mul_one]⟩

lemma CC_tri_mul {V : Type} [DecidableEq V] {W W' : V × V × V → ℝ} (h : CC_Tri W)
    (h' : CC_Tri W') : CC_Tri (fun t => W t * W' t) := by
  obtain ⟨S₁, S₂, S₃, hS⟩ := h
  obtain ⟨T₁, T₂, T₃, hT⟩ := h'
  refine ⟨S₁ ∩ T₁, S₂ ∩ T₂, S₃ ∩ T₃, fun t => ?_⟩
  rw [CC_ind_inter, CC_ind_inter, CC_ind_inter]
  show W t * W' t = _
  rw [hS t, hT t]
  ring

lemma CC_tri_prod {V : Type} [Fintype V] [DecidableEq V] (I : Finset (Fin 4))
    (f : Fin 4 → V × V × V → ℝ) (h : ∀ j ∈ I, CC_Tri (f j)) :
    CC_Tri (fun t => ∏ j ∈ I, f j t) := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using (CC_tri_one (V := V))
  | insert a s ha ih =>
    have h1 : CC_Tri (f a) := h a (mem_insert_self a s)
    have h2 : CC_Tri (fun t => ∏ j ∈ s, f j t) := ih (fun j hj => h j (mem_insert_of_mem hj))
    have h3 := CC_tri_mul h1 h2
    have e : (fun t => ∏ j ∈ insert a s, f j t) = fun t => f a t * ∏ j ∈ s, f j t :=
      funext (fun t => Finset.prod_insert ha)
    rw [e]
    exact h3

/-- A `{0, 1}`-valued function that does not depend on the third coordinate is triadic. -/
lemma CC_tri_indep2 {V : Type} [Fintype V] [DecidableEq V] (W : V × V × V → ℝ)
    (h01 : ∀ t, W t = 0 ∨ W t = 1) (h : ∀ a b c c', W (a, b, c) = W (a, b, c')) : CC_Tri W := by
  classical
  refine ⟨univ.filter (fun p : V × V => ∃ c, W (p.1, p.2, c) = 1), univ, univ, ?_⟩
  rintro ⟨a, b, c⟩
  show W (a, b, c) = ind _ (a, b) * ind univ (a, c) * ind univ (b, c)
  rw [CC_ind_univ, CC_ind_univ, mul_one, mul_one]
  unfold ind
  by_cases hW : W (a, b, c) = 1
  · rw [if_pos (by simp only [mem_filter, mem_univ, true_and]; exact ⟨c, hW⟩), hW]
  · rw [if_neg]
    · exact (h01 (a, b, c)).resolve_right hW
    · simp only [mem_filter, mem_univ, true_and]
      rintro ⟨c', hc'⟩
      exact hW ((h a b c c').trans hc')

/-- A `{0, 1}`-valued function that does not depend on the second coordinate is triadic. -/
lemma CC_tri_indep1 {V : Type} [Fintype V] [DecidableEq V] (W : V × V × V → ℝ)
    (h01 : ∀ t, W t = 0 ∨ W t = 1) (h : ∀ a b b' c, W (a, b, c) = W (a, b', c)) : CC_Tri W := by
  classical
  refine ⟨univ, univ.filter (fun p : V × V => ∃ b, W (p.1, b, p.2) = 1), univ, ?_⟩
  rintro ⟨a, b, c⟩
  show W (a, b, c) = ind univ (a, b) * ind _ (a, c) * ind univ (b, c)
  rw [CC_ind_univ, CC_ind_univ, mul_one, one_mul]
  unfold ind
  by_cases hW : W (a, b, c) = 1
  · rw [if_pos (by simp only [mem_filter, mem_univ, true_and]; exact ⟨b, hW⟩), hW]
  · rw [if_neg]
    · exact (h01 (a, b, c)).resolve_right hW
    · simp only [mem_filter, mem_univ, true_and]
      rintro ⟨b', hb'⟩
      exact hW ((h a b b' c).trans hb')

/-- A `{0, 1}`-valued function that does not depend on the first coordinate is triadic. -/
lemma CC_tri_indep0 {V : Type} [Fintype V] [DecidableEq V] (W : V × V × V → ℝ)
    (h01 : ∀ t, W t = 0 ∨ W t = 1) (h : ∀ a a' b c, W (a, b, c) = W (a', b, c)) : CC_Tri W := by
  classical
  refine ⟨univ, univ, univ.filter (fun p : V × V => ∃ a, W (a, p.1, p.2) = 1), ?_⟩
  rintro ⟨a, b, c⟩
  show W (a, b, c) = ind univ (a, b) * ind univ (a, c) * ind _ (b, c)
  rw [CC_ind_univ, CC_ind_univ, one_mul, one_mul]
  unfold ind
  by_cases hW : W (a, b, c) = 1
  · rw [if_pos (by simp only [mem_filter, mem_univ, true_and]; exact ⟨a, hW⟩), hW]
  · rw [if_neg]
    · exact (h01 (a, b, c)).resolve_right hW
    · simp only [mem_filter, mem_univ, true_and]
      rintro ⟨a', ha'⟩
      exact hW ((h a a' b c).trans ha')

/-- The weight of a configuration with the coordinate `i` fixed is triadic on face `i`. -/
lemma CC_tri_w4 {V : Type} [Fintype V] [DecidableEq V] (X : Fin 4 → Finset V)
    (G : Fin 4 → Fin 4 → Finset (V × V)) (i : Fin 4) (u : V) :
    CC_Tri (fun t : V × V × V => w4 X G (cfg i u t)) := by
  have e : (fun t : V × V × V => w4 X G (cfg i u t)) = fun t => triw X G i t * (ind (X i) u *
      (adj G (i.succAbove 0) i t.1 u * adj G (i.succAbove 1) i t.2.1 u *
        adj G (i.succAbove 2) i t.2.2 u)) := funext (fun t => w4_cfg X G i u t)
  rw [e]
  unfold triw
  refine CC_tri_mul (CC_tri_mul (CC_tri_mul (CC_tri_mul ?_ ?_) ?_)
    (CC_tri_mul (CC_tri_mul ?_ ?_) ?_)) (CC_tri_mul ?_ (CC_tri_mul (CC_tri_mul ?_ ?_) ?_))
  · exact CC_tri_indep2 _ (fun _ => CC_ind01 _ _) (fun _ _ _ _ => rfl)
  · exact CC_tri_indep2 _ (fun _ => CC_ind01 _ _) (fun _ _ _ _ => rfl)
  · exact CC_tri_indep0 _ (fun _ => CC_ind01 _ _) (fun _ _ _ _ => rfl)
  · exact CC_tri_indep2 _ (fun _ => CC_ind01 _ _) (fun _ _ _ _ => rfl)
  · exact CC_tri_indep1 _ (fun _ => CC_ind01 _ _) (fun _ _ _ _ => rfl)
  · exact CC_tri_indep0 _ (fun _ => CC_ind01 _ _) (fun _ _ _ _ => rfl)
  · exact CC_tri_indep2 _ (fun _ => CC_ind01 _ _) (fun _ _ _ _ => rfl)
  · exact CC_tri_indep2 _ (fun _ => CC_adj01 _ _ _ _ _) (fun _ _ _ _ => rfl)
  · exact CC_tri_indep2 _ (fun _ => CC_adj01 _ _ _ _ _) (fun _ _ _ _ => rfl)
  · exact CC_tri_indep0 _ (fun _ => CC_adj01 _ _ _ _ _) (fun _ _ _ _ => rfl)

/-- The face `i.succAbove k` of a configuration does not see the `k`-th coordinate of the
face `i`. -/
lemma CC_face_indep {V : Type} (i : Fin 4) (k : Fin 3) (u : V) (τ : Fin 3 → V) (c : V) :
    tr (i.succAbove k) (Fin.insertNth (α := fun _ => V) i u (Function.update τ k c)) =
      tr (i.succAbove k) (Fin.insertNth (α := fun _ => V) i u τ) := by
  have key : ∀ p : Fin 4, p ≠ i.succAbove k →
      Fin.insertNth (α := fun _ => V) i u (Function.update τ k c) p =
        Fin.insertNth (α := fun _ => V) i u τ p := by
    intro p hp
    rcases Fin.eq_self_or_eq_succAbove i p with rfl | ⟨k', rfl⟩
    · rw [Fin.insertNth_apply_same, Fin.insertNth_apply_same]
    · rw [Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove]
      exact Function.update_of_ne (fun hk => hp (by rw [hk])) _ _
  unfold tr
  rw [key _ (Fin.succAbove_ne _ _), key _ (Fin.succAbove_ne _ _), key _ (Fin.succAbove_ne _ _)]

lemma CC_upd0 {V : Type} (a a' b c : V) : Function.update ![a, b, c] 0 a' = ![a', b, c] := by
  ext m
  fin_cases m <;> simp [Function.update]

lemma CC_upd1 {V : Type} (a b b' c : V) : Function.update ![a, b, c] 1 b' = ![a, b', c] := by
  ext m
  fin_cases m <;> simp [Function.update]

lemma CC_upd2 {V : Type} (a b c c' : V) : Function.update ![a, b, c] 2 c' = ![a, b, c'] := by
  ext m
  fin_cases m <;> simp [Function.update]

/-- The indicator of another face, with the coordinate `i` fixed, is triadic on face `i`. -/
lemma CC_tri_face {V : Type} [Fintype V] [DecidableEq V] (E : Finset (V × V × V)) (i j : Fin 4)
    (hj : j ≠ i) (u : V) : CC_Tri (fun t : V × V × V => ind E (tr j (cfg i u t))) := by
  obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
  have hk : ∀ m : Fin 3, m = 0 ∨ m = 1 ∨ m = 2 := by decide
  rcases hk k with rfl | rfl | rfl
  · refine CC_tri_indep0 _ (fun _ => CC_ind01 _ _) (fun a a' b c => ?_)
    have h := CC_face_indep i 0 u ![a, b, c] a'
    rw [CC_upd0] at h
    show ind E (tr (i.succAbove 0) (Fin.insertNth (α := fun _ => V) i u ![a, b, c])) =
      ind E (tr (i.succAbove 0) (Fin.insertNth (α := fun _ => V) i u ![a', b, c]))
    rw [h]
  · refine CC_tri_indep1 _ (fun _ => CC_ind01 _ _) (fun a b b' c => ?_)
    have h := CC_face_indep i 1 u ![a, b, c] b'
    rw [CC_upd1] at h
    show ind E (tr (i.succAbove 1) (Fin.insertNth (α := fun _ => V) i u ![a, b, c])) =
      ind E (tr (i.succAbove 1) (Fin.insertNth (α := fun _ => V) i u ![a, b', c]))
    rw [h]
  · refine CC_tri_indep2 _ (fun _ => CC_ind01 _ _) (fun a b c c' => ?_)
    have h := CC_face_indep i 2 u ![a, b, c] c'
    rw [CC_upd2] at h
    show ind E (tr (i.succAbove 2) (Fin.insertNth (α := fun _ => V) i u ![a, b, c])) =
      ind E (tr (i.succAbove 2) (Fin.insertNth (α := fun _ => V) i u ![a, b, c']))
    rw [h]

/-- Exchanging the mean over the vertex and the mean over the triple. -/
lemma CC_swap {V : Type} [Fintype V] (F : V → V × V × V → ℝ) :
    ex (fun t : V × V × V => ex (fun u : V => F u t)) =
      ex (fun u : V => ex (fun t : V × V × V => F u t)) := by
  have h1 := ex_prod (fun p : (V × V × V) × V => F p.2 p.1)
  have h2 := ex_prod (fun q : V × (V × V × V) => F q.1 q.2)
  have h3 := ex_equiv (Equiv.prodComm V (V × V × V)) (fun p : (V × V × V) × V => F p.2 p.1)
  exact h1.symm.trans (h3.symm.trans h2)

lemma CC_abs_ex_le {α : Type} [Fintype α] (g : α → ℝ) (η : ℝ) (h0 : 0 ≤ η)
    (h : ∀ a, |g a| ≤ η) : |ex g| ≤ η := by
  unfold ex
  rcases Nat.eq_zero_or_pos (Fintype.card α) with hz | hp
  · rw [hz, Nat.cast_zero, div_zero, abs_zero]
    exact h0
  · have hp' : (0 : ℝ) < (Fintype.card α : ℝ) := by exact_mod_cast hp
    rw [abs_div, abs_of_pos hp', div_le_iff₀ hp']
    calc |∑ x, g x| ≤ ∑ x, |g x| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _x : α, η := Finset.sum_le_sum (fun x _ => h x)
      _ = η * (Fintype.card α : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_comm, Finset.card_univ]

lemma cnt3_c {V : Type} [Fintype V] [DecidableEq V] (X : Fin 4 → Finset V)
    (G : Fin 4 → Fin 4 → Finset (V × V)) (E : Fin 4 → Finset (V × V × V)) (i : Fin 4)
    (cf : V × V × V → ℝ) (η : ℝ)
    (hc : ∀ S₁ S₂ S₃ : Finset (V × V), |ex (fun t : V × V × V => cf t *
      (ind S₁ (t.1, t.2.1) * ind S₂ (t.1, t.2.2) * ind S₃ (t.2.1, t.2.2)))| ≤ η)
    (I : Finset (Fin 4)) (hi : i ∉ I) :
    |ex (fun x : Fin 4 → V => w4 X G x * (∏ j ∈ I, ind (E j) (tr j x)) * cf (tr i x))| ≤ η := by
  have h0 : 0 ≤ η := le_trans (abs_nonneg _) (hc ∅ ∅ ∅)
  have hsw := (ex_cfg i (fun x : Fin 4 → V =>
      w4 X G x * (∏ j ∈ I, ind (E j) (tr j x)) * cf (tr i x))).trans
    (CC_swap (fun (u : V) (t : V × V × V) =>
      w4 X G (cfg i u t) * (∏ j ∈ I, ind (E j) (tr j (cfg i u t))) * cf (tr i (cfg i u t))))
  rw [hsw]
  refine CC_abs_ex_le _ η h0 (fun u => ?_)
  obtain ⟨S₁, S₂, S₃, hS⟩ := CC_tri_mul (CC_tri_w4 X G i u)
    (CC_tri_prod I (fun j t => ind (E j) (tr j (cfg i u t)))
      (fun j hj => CC_tri_face (E j) i j (fun hji => hi (hji ▸ hj)) u))
  have e : (fun t : V × V × V =>
      w4 X G (cfg i u t) * (∏ j ∈ I, ind (E j) (tr j (cfg i u t))) * cf (tr i (cfg i u t))) =
      fun t => cf t *
        (ind S₁ (t.1, t.2.1) * ind S₂ (t.1, t.2.2) * ind S₃ (t.2.1, t.2.2)) := by
    funext t
    rw [tr_cfg, ← hS t, mul_comm]
  rw [e]
  exact hc S₁ S₂ S₃

end CC

/-! `cnt3_step` (helpers `CS_*`). Adding the face `i` to the set `I` of faces already counted (Tao
Lemma 4.3 at order 3, one step of the induction on `r`). -/
section CS

lemma CS_ind_nonneg {Ω : Type} [DecidableEq Ω] (S : Finset Ω) (x : Ω) : 0 ≤ ind S x := by
  unfold ind; split_ifs <;> norm_num

lemma CS_ind_le_one {Ω : Type} [DecidableEq Ω] (S : Finset Ω) (x : Ω) : ind S x ≤ 1 := by
  unfold ind; split_ifs <;> norm_num

lemma CS_w4_nonneg {V : Type} [Fintype V] [DecidableEq V] (X : Fin 4 → Finset V)
    (G : Fin 4 → Fin 4 → Finset (V × V)) (x : Fin 4 → V) : 0 ≤ w4 X G x :=
  mul_nonneg (Finset.prod_nonneg fun _ _ => CS_ind_nonneg _ _)
    (Finset.prod_nonneg fun _ _ => CS_ind_nonneg _ _)

lemma CS_w4_mem {V : Type} [Fintype V] [DecidableEq V] (X : Fin 4 → Finset V)
    (G : Fin 4 → Fin 4 → Finset (V × V)) (x : Fin 4 → V) (a b : Fin 4) (hab : a < b)
    (hw : w4 X G x ≠ 0) : (x a, x b) ∈ G a b := by
  by_contra h
  apply hw
  unfold w4
  rw [Finset.prod_eq_zero (i := (a, b)) (by simp [KK, hab]) (by simp [ind, h]), mul_zero]

lemma CS_prod_nonneg {V : Type} [DecidableEq V] (E : Fin 4 → Finset (V × V × V))
    (I : Finset (Fin 4)) (x : Fin 4 → V) : 0 ≤ ∏ j ∈ I, ind (E j) (tr j x) :=
  Finset.prod_nonneg fun _ _ => CS_ind_nonneg _ _

lemma CS_prod_le_one {V : Type} [DecidableEq V] (E : Fin 4 → Finset (V × V × V))
    (I : Finset (Fin 4)) (x : Fin 4 → V) : ∏ j ∈ I, ind (E j) (tr j x) ≤ 1 :=
  Finset.prod_le_one (fun _ _ => CS_ind_nonneg _ _) (fun _ _ => CS_ind_le_one _ _)

lemma CS_ex_add {Ω : Type} [Fintype Ω] (f g : Ω → ℝ) :
    ex (fun x => f x + g x) = ex f + ex g := by
  unfold ex; rw [Finset.sum_add_distrib, add_div]

lemma CS_ex_mul {Ω : Type} [Fintype Ω] (c : ℝ) (f : Ω → ℝ) :
    ex (fun x => c * f x) = c * ex f := by
  unfold ex; rw [← Finset.mul_sum, mul_div_assoc]

lemma CS_abs_ex_le {Ω : Type} [Fintype Ω] (f g : Ω → ℝ) (h : ∀ x, |f x| ≤ g x) :
    |ex f| ≤ ex g := by
  unfold ex
  rw [abs_div, Nat.abs_cast]
  exact div_le_div_of_nonneg_right
    ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => h x)) (Nat.cast_nonneg _)

lemma cnt3_step {V : Type} [Fintype V] [DecidableEq V] (X : Fin 4 → Finset V)
    (G : Fin 4 → Fin 4 → Finset (V × V)) (E : Fin 4 → Finset (V × V × V)) (p : Fin 4 → ℝ)
    (bf cf : Fin 4 → V × V × V → ℝ) (σ η : ℝ) (hσ : 0 ≤ σ) (hd : Dec3 X G E p bf cf σ η)
    (I : Finset (Fin 4)) (i : Fin 4) (hi : i ∉ I) :
    |ex (fun x : Fin 4 → V => w4 X G x * ∏ j ∈ insert i I, ind (E j) (tr j x)) -
        p i * ex (fun x : Fin 4 → V => w4 X G x * ∏ j ∈ I, ind (E j) (tr j x))| ≤
      Real.sqrt (σ * ex (triw X G i) * ex (fun t => triw X G i t * (lnk X G i t) ^ 2)) + η := by
  have key : ∀ x : Fin 4 → V, w4 X G x * ∏ j ∈ insert i I, ind (E j) (tr j x) =
      (p i * (w4 X G x * ∏ j ∈ I, ind (E j) (tr j x)) +
        w4 X G x * (∏ j ∈ I, ind (E j) (tr j x)) * bf i (tr i x)) +
        w4 X G x * (∏ j ∈ I, ind (E j) (tr j x)) * cf i (tr i x) := by
    intro x
    rw [Finset.prod_insert hi]
    by_cases hw : w4 X G x = 0
    · simp [hw]
    have hm := Fin.strictMono_succAbove i
    have h01 := CS_w4_mem X G x _ _ (hm (show (0 : Fin 3) < 1 by decide)) hw
    have h02 := CS_w4_mem X G x _ _ (hm (show (0 : Fin 3) < 2 by decide)) hw
    have h12 := CS_w4_mem X G x _ _ (hm (show (1 : Fin 3) < 2 by decide)) hw
    rw [hd.dec i (tr i x) h01 h02 h12]
    ring
  simp_rw [key]
  rw [CS_ex_add, CS_ex_add, CS_ex_mul, add_assoc, add_sub_cancel_left]
  refine (abs_add_le _ _).trans (add_le_add ?_ (cnt3_c X G E i (cf i) η (hd.csmall i) I hi))
  refine (CS_abs_ex_le _ (fun x => w4 X G x * |bf i (tr i x)|) fun x => ?_).trans
    (cnt3_b X G i (bf i) σ hσ (hd.bsmall i))
  rw [abs_mul, abs_mul, abs_of_nonneg (CS_w4_nonneg X G x),
    abs_of_nonneg (CS_prod_nonneg E I x)]
  have h1 := CS_prod_le_one E I x
  have h2 := CS_w4_nonneg X G x
  have h3 := abs_nonneg (bf i (tr i x))
  have h4 := CS_prod_nonneg E I x
  nlinarith [mul_nonneg h2 h3]

end CS

/-! `cnt3` (helpers `C3_*`). Counting lemma at order 3 for the tetrahedron (Tao Lemma 3.4 / 4.3 for
`G = H`): the number of tetrahedra in a cell is the product of the four face densities times the
number of `K_4` in the cell, up to the `b` and `c` errors of the four faces. -/
section C3

lemma cnt3 {V : Type} [Fintype V] [DecidableEq V] (X : Fin 4 → Finset V)
    (G : Fin 4 → Fin 4 → Finset (V × V)) (E : Fin 4 → Finset (V × V × V)) (p : Fin 4 → ℝ)
    (bf cf : Fin 4 → V × V × V → ℝ) (σ η : ℝ) (hσ : 0 ≤ σ) (hd : Dec3 X G E p bf cf σ η) :
    |ex (fun x : Fin 4 → V => w4 X G x * ∏ i, ind (E i) (tr i x)) - (∏ i, p i) * ex (w4 X G)| ≤
      ∑ i : Fin 4, (Real.sqrt (σ * ex (triw X G i) *
        ex (fun t => triw X G i t * (lnk X G i t) ^ 2)) + η) := by
  have main : ∀ I : Finset (Fin 4),
      |ex (fun x : Fin 4 → V => w4 X G x * ∏ j ∈ I, ind (E j) (tr j x)) -
          (∏ j ∈ I, p j) * ex (fun x : Fin 4 → V => w4 X G x * ∏ j ∈ (∅ : Finset (Fin 4)),
            ind (E j) (tr j x))| ≤
        ∑ j ∈ I, (Real.sqrt (σ * ex (triw X G j) *
          ex (fun t => triw X G j t * (lnk X G j t) ^ 2)) + η) := by
    intro I
    induction I using Finset.induction_on with
    | empty => simp
    | insert i I hi ih =>
      rw [Finset.prod_insert hi, Finset.sum_insert hi]
      have hs := cnt3_step X G E p bf cf σ η hσ hd I i hi
      have h0 := hd.p_nonneg i
      have h1 := hd.p_le_one i
      set A := ex (fun x : Fin 4 → V => w4 X G x * ∏ j ∈ insert i I, ind (E j) (tr j x))
      set B := ex (fun x : Fin 4 → V => w4 X G x * ∏ j ∈ I, ind (E j) (tr j x))
      set C := ex (fun x : Fin 4 → V => w4 X G x * ∏ j ∈ (∅ : Finset (Fin 4)),
        ind (E j) (tr j x))
      have e : A - p i * (∏ j ∈ I, p j) * C = (A - p i * B) + p i * (B - (∏ j ∈ I, p j) * C) := by
        ring
      rw [e]
      refine (abs_add_le _ _).trans (add_le_add hs ?_)
      rw [abs_mul, abs_of_nonneg h0]
      exact (mul_le_of_le_one_left (abs_nonneg _) h1).trans ih
  have h := main univ
  simpa only [Finset.prod_empty, mul_one] using h

end C3

/-! ### Layer E: good points -/

/-! `cost3` (helpers `K3_*`). Few triples of a face are bad (Tao Lemma 3.3 for `j = 3`). -/
section K3

lemma cost3 {V : Type} [Fintype V] [DecidableEq V] (E : Fin 4 → Finset (V × V × V))
    (P P' : Fin 4 → Fin 4 → V × V → ℕ) (Q : Fin 4 → V → ℕ) (gap τ σ : ℝ) (i : Fin 4)
    (hτ : 0 ≤ τ) (hσ : 0 < σ)
    (href : ∀ a b t t', P' a b t = P' a b t' → P a b t = P a b t')
    (hgap : en (tc P' i) (ind (E i)) ≤ en (tc P i) (ind (E i)) + gap) :
    ((Bad3 E P P' Q τ σ i).card : ℝ) ≤ (τ + gap / σ) * (Fintype.card V : ℝ) ^ 3 := by
  classical
  have hN : (Fintype.card (V × V × V) : ℝ) = (Fintype.card V : ℝ) ^ 3 := by
    simp only [Fintype.card_prod, Nat.cast_mul]
    ring
  have hN0 : (0 : ℝ) ≤ (Fintype.card (V × V × V) : ℝ) := Nat.cast_nonneg _
  have hrefc : ∀ x y, tc P' i x = tc P' i y → tc P i x = tc P i y := by
    intro x y h
    simp only [tc, tcol, Nat.pair_eq_pair] at h ⊢
    obtain ⟨h1, h2, h3⟩ := h
    exact ⟨href _ _ _ _ h1, href _ _ _ _ h2, href _ _ _ _ h3⟩
  have hpyth := en_pyth (tc P i) (tc P' i) (ind (E i)) hrefc
  set g : V × V × V → ℝ := fun s => (b3 E P P' i s) ^ 2 with hg
  have hexg : ex g ≤ gap := by
    have : ex g = ex (fun x => (cexp (tc P' i) (ind (E i)) x - cexp (tc P i) (ind (E i)) x) ^ 2) :=
      rfl
    linarith
  have hA := low_density_card (tc P i) (E i) τ hτ
  have hB := markov_card (cellc P Q i) g (fun s => sq_nonneg _) σ hσ
  have hsub : Bad3 E P P' Q τ σ i ⊆ (E i).filter (fun x => cexp (tc P i) (ind (E i)) x < τ) ∪
      univ.filter (fun x => σ < cexp (cellc P Q i) g x) := by
    intro t ht
    unfold Bad3 at ht
    rw [Finset.mem_filter] at ht
    obtain ⟨htE, hbad⟩ := ht
    unfold Good3 at hbad
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    by_cases h1 : τ ≤ cexp (tc P i) (ind (E i)) t
    · right
      exact ⟨Finset.mem_univ _, lt_of_not_ge (fun h2 => hbad ⟨h1, h2⟩)⟩
    · left
      exact ⟨htE, lt_of_not_ge h1⟩
  have hcard : ((Bad3 E P P' Q τ σ i).card : ℝ) ≤
      (((E i).filter (fun x => cexp (tc P i) (ind (E i)) x < τ)).card : ℝ) +
      ((univ.filter (fun x => σ < cexp (cellc P Q i) g x)).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hB' : ex g / σ * (Fintype.card (V × V × V) : ℝ) ≤
      gap / σ * (Fintype.card (V × V × V) : ℝ) := by
    gcongr
  rw [← hN]
  linarith

end K3

/-! `cost2` (helpers `K2_*`). Few pairs are bad (Tao Lemma 3.3 for `j = 2`, summed over the atoms of
`B_f` as in the proof of Theorem 1.13). -/
section K2

lemma K2_low {V : Type} [Fintype V] [DecidableEq V] (P : Fin 4 → Fin 4 → V × V → ℕ)
    (Q : Fin 4 → V → ℕ) (τ : ℝ) (a b : Fin 4) (hτ : 0 ≤ τ) (j : ℕ) :
    (((cls (P a b) j).filter
      (fun t => cexp (pc Q a b) (ind (cls (P a b) j)) t < τ)).card : ℝ) ≤
      τ * (Fintype.card V : ℝ) ^ 2 := by
  have h := low_density_card (pc Q a b) (cls (P a b) j) τ hτ
  rw [Fintype.card_prod] at h
  push_cast at h
  linarith [h]

lemma K2_high {V : Type} [Fintype V] [DecidableEq V] (P : Fin 4 → Fin 4 → V × V → ℕ)
    (Q Q' : Fin 4 → V → ℕ) (gap σ : ℝ) (a b : Fin 4) (hσ : 0 < σ)
    (href : ∀ a v v', Q' a v = Q' a v' → Q a v = Q a v') (j : ℕ)
    (hgap : en (pc Q' a b) (ind (cls (P a b) j)) ≤
      en (pc Q a b) (ind (cls (P a b) j)) + gap) :
    ((univ.filter (fun t => σ < cexp (pc Q a b)
      (fun s => (b2 P Q Q' a b j s) ^ 2) t)).card : ℝ) ≤
      gap / σ * (Fintype.card V : ℝ) ^ 2 := by
  have hm := markov_card (pc Q a b) (fun s => (b2 P Q Q' a b j s) ^ 2)
    (fun s => sq_nonneg _) σ hσ
  have hr : ∀ x y, pc Q' a b x = pc Q' a b y → pc Q a b x = pc Q a b y := by
    intro x y hxy
    simp only [pc, pcol] at hxy ⊢
    rw [Nat.pair_eq_pair] at hxy
    rw [href a _ _ hxy.1, href b _ _ hxy.2]
  have hp := en_pyth (pc Q a b) (pc Q' a b) (ind (cls (P a b) j)) hr
  have hex : ex (fun s => (b2 P Q Q' a b j s) ^ 2) ≤ gap := by
    have : ex (fun s => (b2 P Q Q' a b j s) ^ 2) =
        ex (fun x => (cexp (pc Q' a b) (ind (cls (P a b) j)) x -
          cexp (pc Q a b) (ind (cls (P a b) j)) x) ^ 2) := rfl
    linarith
  have hc : (0 : ℝ) ≤ (Fintype.card V : ℝ) ^ 2 := by positivity
  rw [Fintype.card_prod] at hm
  push_cast at hm
  calc _ ≤ _ := hm
    _ ≤ gap / σ * (Fintype.card V : ℝ) ^ 2 := by
        rw [sq]
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact div_le_div_of_nonneg_right hex hσ.le

lemma cost2 {V : Type} [Fintype V] [DecidableEq V] (P : Fin 4 → Fin 4 → V × V → ℕ)
    (Q Q' : Fin 4 → V → ℕ) (k : ℕ) (gap τ σ : ℝ) (a b : Fin 4) (hτ : 0 ≤ τ) (hσ : 0 < σ)
    (hk : ∀ t, P a b t < k)
    (href : ∀ a v v', Q' a v = Q' a v' → Q a v = Q a v')
    (hgap : ∀ j : ℕ, en (pc Q' a b) (ind (cls (P a b) j)) ≤
      en (pc Q a b) (ind (cls (P a b) j)) + gap) :
    ((Bad2 P Q Q' τ σ a b).card : ℝ) ≤ (k : ℝ) * (τ + gap / σ) * (Fintype.card V : ℝ) ^ 2 := by
  set A : ℕ → Finset (V × V) := fun j => (cls (P a b) j).filter
      (fun t => cexp (pc Q a b) (ind (cls (P a b) j)) t < τ) with hA
  set B : ℕ → Finset (V × V) := fun j => univ.filter (fun t => σ < cexp (pc Q a b)
      (fun s => (b2 P Q Q' a b j s) ^ 2) t) with hB
  have hsub : Bad2 P Q Q' τ σ a b ⊆ (range k).biUnion (fun j => A j ∪ B j) := by
    intro t ht
    classical
    have ht' : ¬ Good2 P Q Q' τ σ a b t := by
      simp only [Bad2, Finset.mem_filter] at ht
      exact ht.2
    rw [Finset.mem_biUnion]
    refine ⟨P a b t, Finset.mem_range.mpr (hk t), ?_⟩
    rw [Finset.mem_union]
    unfold Good2 at ht'
    rw [not_and_or, not_le, not_le] at ht'
    rcases ht' with h | h
    · left
      refine Finset.mem_filter.mpr ⟨?_, h⟩
      simp only [cls, Finset.mem_filter, Finset.mem_univ, true_and]
    · right
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
  have h1 : ((Bad2 P Q Q' τ σ a b).card : ℝ) ≤
      (((range k).biUnion (fun j => A j ∪ B j)).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  have h2 : (((range k).biUnion (fun j => A j ∪ B j)).card : ℝ) ≤
      ∑ j ∈ range k, (((A j).card : ℝ) + ((B j).card : ℝ)) := by
    have e1 := Finset.card_biUnion_le (s := range k) (t := fun j => A j ∪ B j)
    have e2 : ∑ j ∈ range k, (A j ∪ B j).card ≤ ∑ j ∈ range k, ((A j).card + (B j).card) :=
      Finset.sum_le_sum (fun j _ => Finset.card_union_le _ _)
    have e3 := e1.trans e2
    exact_mod_cast e3
  have h3 : ∑ j ∈ range k, (((A j).card : ℝ) + ((B j).card : ℝ)) ≤
      ∑ j ∈ range k, (τ * (Fintype.card V : ℝ) ^ 2 + gap / σ * (Fintype.card V : ℝ) ^ 2) := by
    apply Finset.sum_le_sum
    intro j _
    exact add_le_add (K2_low P Q τ a b hτ j) (K2_high P Q Q' gap σ a b hσ href j (hgap j))
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h3
  calc _ ≤ _ := h1.trans (h2.trans h3)
    _ = (k : ℝ) * (τ + gap / σ) * (Fintype.card V : ℝ) ^ 2 := by ring

end K2

/-! `cost1` (helpers `K1_*`). Few vertices lie in small vertex cells. -/
section K1

lemma K1_ex_ind {Ω : Type} [Fintype Ω] [DecidableEq Ω] (S : Finset Ω) :
    ex (ind S) = (S.card : ℝ) / (Fintype.card Ω : ℝ) := by
  unfold ex ind
  congr 1
  rw [Finset.sum_boole]
  simp

lemma cost1 {V : Type} [Fintype V] [DecidableEq V] (Q : Fin 4 → V → ℕ) (k : ℕ) (τ : ℝ)
    (a : Fin 4) (hτ : 0 ≤ τ) (hk : ∀ v, Q a v < k) :
    ((Bad1 Q τ a).card : ℝ) ≤ (k : ℝ) * τ * (Fintype.card V : ℝ) := by
  classical
  set B := Bad1 Q τ a with hB
  have hmaps : ∀ v ∈ B, Q a v ∈ range k := fun v _ => Finset.mem_range.mpr (hk v)
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  push_cast
  calc ∑ j ∈ range k, ((B.filter (fun v => Q a v = j)).card : ℝ)
      ≤ ∑ _j ∈ range k, τ * (Fintype.card V : ℝ) := by
        apply Finset.sum_le_sum
        intro j _
        by_cases h : (B.filter (fun v => Q a v = j)).Nonempty
        · obtain ⟨v, hv⟩ := h
          rw [Finset.mem_filter] at hv
          have hbad : ex (ind (cls (Q a) (Q a v))) < τ := by
            have h1 : v ∈ Bad1 Q τ a := hv.1
            unfold Bad1 at h1
            rw [Finset.mem_filter] at h1
            exact lt_of_not_ge h1.2
          rw [K1_ex_ind] at hbad
          have hn : (0 : ℝ) < (Fintype.card V : ℝ) := by
            exact_mod_cast Fintype.card_pos_iff.mpr ⟨v⟩
          have hlt : ((cls (Q a) (Q a v)).card : ℝ) < τ * (Fintype.card V : ℝ) := by
            rwa [div_lt_iff₀ hn] at hbad
          have hsub : B.filter (fun w => Q a w = j) ⊆ cls (Q a) (Q a v) := by
            intro w hw
            rw [Finset.mem_filter] at hw
            simp only [cls, Finset.mem_filter, Finset.mem_univ, true_and]
            rw [hw.2, hv.2]
          calc ((B.filter (fun w => Q a w = j)).card : ℝ)
              ≤ ((cls (Q a) (Q a v)).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
            _ ≤ τ * (Fintype.card V : ℝ) := hlt.le
        · rw [Finset.not_nonempty_iff_eq_empty.mp h]
          simp only [Finset.card_empty, Nat.cast_zero]
          positivity
    _ = (k : ℝ) * τ * (Fintype.card V : ℝ) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        ring

end K1

/-! `cost_face` (helpers `KF_*`). The cost of passing from `E i` to the retained triples `Fg i`. -/
section KF

/-- `i.succAbove` is strictly increasing. -/
lemma KF_lt (i : Fin 4) {k l : Fin 3} (h : k < l) : i.succAbove k < i.succAbove l :=
  Fin.strictMono_succAbove i h

/-- A set mapped injectively into `B × γ` has at most `card B * card γ` elements. -/
lemma KF_card_pre {α β γ : Type} [Fintype γ] (e : α → β × γ) (he : Function.Injective e)
    (B : Finset β) (S : Finset α) (hS : ∀ t ∈ S, (e t).1 ∈ B) :
    S.card ≤ B.card * Fintype.card γ := by
  classical
  have h := Finset.card_le_card_of_injOn (s := S) (t := B ×ˢ (univ : Finset γ)) e
    (fun t ht => by
      simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_univ, and_true]
      exact hS t ht)
    (fun x _ y _ hxy => he hxy)
  rwa [Finset.card_product, Finset.card_univ] at h

/-- The triples of `S` whose pair `(t.1, t.2.1)` lies in `B`. -/
lemma KF_pair01 {V : Type} [Fintype V] (B : Finset (V × V)) (S : Finset (V × V × V))
    (hS : ∀ t ∈ S, (t.1, t.2.1) ∈ B) :
    (S.card : ℝ) ≤ (B.card : ℝ) * (Fintype.card V : ℝ) := by
  have h := KF_card_pre (fun t : V × V × V => ((t.1, t.2.1), t.2.2))
    (fun x y hxy => by
      simp only [Prod.mk.injEq] at hxy
      exact Prod.ext hxy.1.1 (Prod.ext hxy.1.2 hxy.2)) B S hS
  exact_mod_cast h

/-- The triples of `S` whose pair `(t.1, t.2.2)` lies in `B`. -/
lemma KF_pair02 {V : Type} [Fintype V] (B : Finset (V × V)) (S : Finset (V × V × V))
    (hS : ∀ t ∈ S, (t.1, t.2.2) ∈ B) :
    (S.card : ℝ) ≤ (B.card : ℝ) * (Fintype.card V : ℝ) := by
  have h := KF_card_pre (fun t : V × V × V => ((t.1, t.2.2), t.2.1))
    (fun x y hxy => by
      simp only [Prod.mk.injEq] at hxy
      exact Prod.ext hxy.1.1 (Prod.ext hxy.2 hxy.1.2)) B S hS
  exact_mod_cast h

/-- The triples of `S` whose pair `(t.2.1, t.2.2)` lies in `B`. -/
lemma KF_pair12 {V : Type} [Fintype V] (B : Finset (V × V)) (S : Finset (V × V × V))
    (hS : ∀ t ∈ S, (t.2.1, t.2.2) ∈ B) :
    (S.card : ℝ) ≤ (B.card : ℝ) * (Fintype.card V : ℝ) := by
  have h := KF_card_pre (fun t : V × V × V => ((t.2.1, t.2.2), t.1))
    (fun x y hxy => by
      simp only [Prod.mk.injEq] at hxy
      exact Prod.ext hxy.2 (Prod.ext hxy.1.1 hxy.1.2)) B S hS
  exact_mod_cast h

/-- The triples of `S` whose vertex `g t` lies in `B`, for an injective pairing `t ↦ (g t, r t)`
with `r t` a pair. -/
lemma KF_vert {V : Type} [Fintype V] (g : V × V × V → V) (r : V × V × V → V × V)
    (hinj : Function.Injective (fun t => (g t, r t))) (B : Finset V) (S : Finset (V × V × V))
    (hS : ∀ t ∈ S, g t ∈ B) :
    (S.card : ℝ) ≤ (B.card : ℝ) * (Fintype.card V : ℝ) ^ 2 := by
  have h := KF_card_pre (fun t : V × V × V => (g t, r t)) hinj B S hS
  rw [Fintype.card_prod] at h
  have h' : (S.card : ℝ) ≤ (B.card : ℝ) * ((Fintype.card V : ℝ) * (Fintype.card V : ℝ)) := by
    exact_mod_cast h
  rw [pow_two]
  exact h'

/-- The three vertex pairings are injective. -/
lemma KF_inj0 {V : Type} :
    Function.Injective (fun t : V × V × V => (t.1, (t.2.1, t.2.2))) := fun _ _ hxy => hxy

lemma KF_inj1 {V : Type} :
    Function.Injective (fun t : V × V × V => (t.2.1, (t.1, t.2.2))) := fun x y hxy => by
  simp only [Prod.mk.injEq] at hxy
  exact Prod.ext hxy.2.1 (Prod.ext hxy.1 hxy.2.2)

lemma KF_inj2 {V : Type} :
    Function.Injective (fun t : V × V × V => (t.2.2, (t.1, t.2.1))) := fun x y hxy => by
  simp only [Prod.mk.injEq] at hxy
  exact Prod.ext hxy.2.1 (Prod.ext hxy.2.2 hxy.1)

/-- A finite set covered by seven properties is at most as large as the seven parts together. -/
lemma KF_cover {α : Type} (S : Finset α) (p₁ p₂ p₃ p₄ p₅ p₆ p₇ : α → Prop)
    [DecidablePred p₁] [DecidablePred p₂] [DecidablePred p₃] [DecidablePred p₄]
    [DecidablePred p₅] [DecidablePred p₆] [DecidablePred p₇]
    (h : ∀ t ∈ S, p₁ t ∨ p₂ t ∨ p₃ t ∨ p₄ t ∨ p₅ t ∨ p₆ t ∨ p₇ t) :
    (S.card : ℝ) ≤ ((S.filter p₁).card : ℝ) + (S.filter p₂).card + (S.filter p₃).card +
      (S.filter p₄).card + (S.filter p₅).card + (S.filter p₆).card + (S.filter p₇).card := by
  classical
  have hsub : S ⊆ S.filter p₁ ∪ S.filter p₂ ∪ S.filter p₃ ∪ S.filter p₄ ∪ S.filter p₅ ∪
      S.filter p₆ ∪ S.filter p₇ := by
    intro t ht
    simp only [Finset.mem_union, Finset.mem_filter]
    rcases h t ht with h | h | h | h | h | h | h
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨ht, h⟩)))))
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨ht, h⟩)))))
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨ht, h⟩))))
    · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨ht, h⟩)))
    · exact Or.inl (Or.inl (Or.inr ⟨ht, h⟩))
    · exact Or.inl (Or.inr ⟨ht, h⟩)
    · exact Or.inr ⟨ht, h⟩
  have h1 := Finset.card_le_card hsub
  have h2 : (S.filter p₁ ∪ S.filter p₂ ∪ S.filter p₃ ∪ S.filter p₄ ∪ S.filter p₅ ∪
      S.filter p₆ ∪ S.filter p₇).card ≤ (S.filter p₁).card + (S.filter p₂).card +
      (S.filter p₃).card + (S.filter p₄).card + (S.filter p₅).card + (S.filter p₆).card +
      (S.filter p₇).card := by
    refine (Finset.card_union_le _ _).trans (Nat.add_le_add_right ?_ _)
    refine (Finset.card_union_le _ _).trans (Nat.add_le_add_right ?_ _)
    refine (Finset.card_union_le _ _).trans (Nat.add_le_add_right ?_ _)
    refine (Finset.card_union_le _ _).trans (Nat.add_le_add_right ?_ _)
    refine (Finset.card_union_le _ _).trans (Nat.add_le_add_right ?_ _)
    exact Finset.card_union_le _ _
  exact_mod_cast h1.trans h2

lemma cost_face {V : Type} [Fintype V] [DecidableEq V] (E : Fin 4 → Finset (V × V × V))
    (P P' : Fin 4 → Fin 4 → V × V → ℕ) (Q Q' : Fin 4 → V → ℕ) (k₂ k₁ : ℕ)
    (gap₃ gap₂ η τ₁ τ₂ τ₃ σ₂ σ₃ : ℝ)
    (h3 : Reg3 E P P' gap₃ η) (h2 : Reg2 P Q Q' gap₂ η)
    (hP : ∀ a b t, P a b t < k₂) (hQ : ∀ a v, Q a v < k₁)
    (hτ₁ : 0 ≤ τ₁) (hτ₂ : 0 ≤ τ₂) (hτ₃ : 0 ≤ τ₃) (hσ₂ : 0 < σ₂) (hσ₃ : 0 < σ₃) (i : Fin 4) :
    (((E i \ Fg E P P' Q Q' τ₁ τ₂ τ₃ σ₂ σ₃ i).card : ℕ) : ℝ) ≤
      (τ₃ + gap₃ / σ₃ + 3 * ((k₂ : ℝ) * (τ₂ + gap₂ / σ₂)) + 3 * ((k₁ : ℝ) * τ₁)) *
        (Fintype.card V : ℝ) ^ 3 := by
  classical
  set n : ℝ := (Fintype.card V : ℝ) with hn
  have hn0 : 0 ≤ n := Nat.cast_nonneg _
  set S : Finset (V × V × V) := E i \ Fg E P P' Q Q' τ₁ τ₂ τ₃ σ₂ σ₃ i with hS
  -- the bad sets
  set B3 := Bad3 E P P' Q τ₃ σ₃ i with hB3
  set B01 := Bad2 P Q Q' τ₂ σ₂ (i.succAbove 0) (i.succAbove 1) with hB01
  set B02 := Bad2 P Q Q' τ₂ σ₂ (i.succAbove 0) (i.succAbove 2) with hB02
  set B12 := Bad2 P Q Q' τ₂ σ₂ (i.succAbove 1) (i.succAbove 2) with hB12
  set A0 := Bad1 Q τ₁ (i.succAbove 0) with hA0
  set A1 := Bad1 Q τ₁ (i.succAbove 1) with hA1
  set A2 := Bad1 Q τ₁ (i.succAbove 2) with hA2
  -- every triple that is not retained is bad in one of seven ways
  have hcov : ∀ t ∈ S, t ∈ B3 ∨ (t.1, t.2.1) ∈ B01 ∨ (t.1, t.2.2) ∈ B02 ∨ (t.2.1, t.2.2) ∈ B12 ∨
      t.1 ∈ A0 ∨ t.2.1 ∈ A1 ∨ t.2.2 ∈ A2 := by
    intro t ht
    rw [hS, Finset.mem_sdiff] at ht
    obtain ⟨htE, htF⟩ := ht
    simp only [hB3, hB01, hB02, hB12, hA0, hA1, hA2, Bad3, Bad2, Bad1, Finset.mem_filter,
      Finset.mem_univ, true_and]
    by_contra hcon
    simp only [not_or, not_and, not_not] at hcon
    obtain ⟨c3, c01, c02, c12, c0, c1, c2⟩ := hcon
    apply htF
    simp only [Fg, Finset.mem_filter]
    exact ⟨htE, c3 htE, ⟨c01, c02, c12⟩, ⟨c0, c1, c2⟩⟩
  have hcard := KF_cover S _ _ _ _ _ _ _ hcov
  -- the seven parts
  have e3 : ((S.filter (fun t => t ∈ B3)).card : ℝ) ≤ (τ₃ + gap₃ / σ₃) * n ^ 3 := by
    have hsub : S.filter (fun t => t ∈ B3) ⊆ B3 := fun t ht => (Finset.mem_filter.mp ht).2
    have hc : ((S.filter (fun t => t ∈ B3)).card : ℝ) ≤ (B3.card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    exact hc.trans (cost3 E P P' Q gap₃ τ₃ σ₃ i hτ₃ hσ₃ h3.refines (h3.gap_le i))
  have hc2 : ∀ a b : Fin 4, a < b →
      ((Bad2 P Q Q' τ₂ σ₂ a b).card : ℝ) * n ≤ (k₂ : ℝ) * (τ₂ + gap₂ / σ₂) * n ^ 3 := by
    intro a b hab
    have h := cost2 P Q Q' k₂ gap₂ τ₂ σ₂ a b hτ₂ hσ₂ (hP a b) h2.refines (h2.gap_le a b hab)
    have h' := mul_le_mul_of_nonneg_right h hn0
    calc ((Bad2 P Q Q' τ₂ σ₂ a b).card : ℝ) * n
        ≤ (k₂ : ℝ) * (τ₂ + gap₂ / σ₂) * n ^ 2 * n := h'
      _ = (k₂ : ℝ) * (τ₂ + gap₂ / σ₂) * n ^ 3 := by ring
  have hc1 : ∀ a : Fin 4, ((Bad1 Q τ₁ a).card : ℝ) * n ^ 2 ≤ (k₁ : ℝ) * τ₁ * n ^ 3 := by
    intro a
    have h := cost1 Q k₁ τ₁ a hτ₁ (hQ a)
    have h' := mul_le_mul_of_nonneg_right h (pow_nonneg hn0 2)
    calc ((Bad1 Q τ₁ a).card : ℝ) * n ^ 2 ≤ (k₁ : ℝ) * τ₁ * n * n ^ 2 := h'
      _ = (k₁ : ℝ) * τ₁ * n ^ 3 := by ring
  have e01 := (KF_pair01 B01 (S.filter (fun t => (t.1, t.2.1) ∈ B01))
    (fun t ht => (Finset.mem_filter.mp ht).2)).trans (hc2 _ _ (KF_lt i (by decide)))
  have e02 := (KF_pair02 B02 (S.filter (fun t => (t.1, t.2.2) ∈ B02))
    (fun t ht => (Finset.mem_filter.mp ht).2)).trans (hc2 _ _ (KF_lt i (by decide)))
  have e12 := (KF_pair12 B12 (S.filter (fun t => (t.2.1, t.2.2) ∈ B12))
    (fun t ht => (Finset.mem_filter.mp ht).2)).trans (hc2 _ _ (KF_lt i (by decide)))
  have e0 := (KF_vert (fun t => t.1) (fun t => (t.2.1, t.2.2)) KF_inj0 A0
    (S.filter (fun t => t.1 ∈ A0)) (fun t ht => (Finset.mem_filter.mp ht).2)).trans (hc1 _)
  have e1 := (KF_vert (fun t => t.2.1) (fun t => (t.1, t.2.2)) KF_inj1 A1
    (S.filter (fun t => t.2.1 ∈ A1)) (fun t ht => (Finset.mem_filter.mp ht).2)).trans (hc1 _)
  have e2 := (KF_vert (fun t => t.2.2) (fun t => (t.1, t.2.1)) KF_inj2 A2
    (S.filter (fun t => t.2.2 ∈ A2)) (fun t ht => (Finset.mem_filter.mp ht).2)).trans (hc1 _)
  have hR : (τ₃ + gap₃ / σ₃ + 3 * ((k₂ : ℝ) * (τ₂ + gap₂ / σ₂)) + 3 * ((k₁ : ℝ) * τ₁)) * n ^ 3 =
      (τ₃ + gap₃ / σ₃) * n ^ 3 + 3 * ((k₂ : ℝ) * (τ₂ + gap₂ / σ₂) * n ^ 3) +
        3 * ((k₁ : ℝ) * τ₁ * n ^ 3) := by ring
  rw [hR]
  linarith

end KF

/-! `bridge2` (helpers `B2_*`). At a point configuration all of whose pairs are good, the pair cells
have Tao's decomposition (his (30) to (33) for `j = 2`). -/
section B2

lemma B2_ex_nonneg_ind {Ω : Type} [Fintype Ω] [DecidableEq Ω] (S : Finset Ω) :
    0 ≤ ex (ind S) := by
  unfold ex
  apply div_nonneg _ (Nat.cast_nonneg _)
  apply Finset.sum_nonneg
  intro y _
  unfold ind
  split_ifs <;> norm_num

lemma B2_ex_const_mul {Ω : Type} [Fintype Ω] (c : ℝ) (g : Ω → ℝ) :
    ex (fun y => c * g y) = c * ex g := by
  unfold ex
  rw [← Finset.mul_sum, mul_div_assoc]

lemma B2_ex_mul_const {Ω : Type} [Fintype Ω] (c : ℝ) (g : Ω → ℝ) :
    ex (fun y => g y * c) = ex g * c := by
  rw [show (fun y => g y * c) = (fun y => c * g y) from funext fun y => mul_comm _ _,
    B2_ex_const_mul, mul_comm]

lemma B2_ind_prod {V : Type} [Fintype V] [DecidableEq V] (Q : Fin 4 → V → ℕ) (x : Fin 4 → V)
    (a b : Fin 4) (t : V × V) :
    ind (Xc Q x a) t.1 * ind (Xc Q x b) t.2 =
      ind (cls (pc Q a b) (pc Q a b (x a, x b))) t := by
  simp only [ind, Xc, cls, pc, pcol, Finset.mem_filter, Finset.mem_univ, true_and,
    Nat.pair_eq_pair]
  split_ifs <;> simp_all

lemma B2_ex_ind_prod {V : Type} [Fintype V] [DecidableEq V] (Q : Fin 4 → V → ℕ)
    (x : Fin 4 → V) (a b : Fin 4) :
    ex (ind (cls (pc Q a b) (pc Q a b (x a, x b)))) =
      ex (ind (Xc Q x a)) * ex (ind (Xc Q x b)) := by
  have h : ind (cls (pc Q a b) (pc Q a b (x a, x b))) =
      fun t : V × V => ind (Xc Q x a) t.1 * ind (Xc Q x b) t.2 :=
    funext fun t => (B2_ind_prod Q x a b t).symm
  rw [h, ex_prod]
  simp only [B2_ex_const_mul]
  exact B2_ex_mul_const _ _

lemma bridge2 {V : Type} [Fintype V] [DecidableEq V] (P : Fin 4 → Fin 4 → V × V → ℕ)
    (Q Q' : Fin 4 → V → ℕ) (gap η τ σ : ℝ)
    (h2 : Reg2 P Q Q' gap η) (x : Fin 4 → V)
    (g2 : ∀ a b, a < b → Good2 P Q Q' τ σ a b (x a, x b)) :
    ∃ (p : Fin 4 → Fin 4 → ℝ) (bf cf : Fin 4 → Fin 4 → V × V → ℝ),
      Dec2 (Xc Q x) (Gc P x) p bf cf σ η ∧ ∀ a b, a < b → τ ≤ p a b := by
  refine ⟨fun a b => cexp (pc Q a b) (ind (Gc P x a b)) (x a, x b),
    fun a b => b2 P Q Q' a b (P a b (x a, x b)),
    fun a b t => ind (Gc P x a b) t - cexp (pc Q' a b) (ind (Gc P x a b)) t, ⟨?_, ?_, ?_, ?_, ?_⟩,
    fun a b hab => (g2 a b hab).1⟩
  · intro a b _
    refine (cexp_mem_Icc _ _ 0 1 (fun t => ?_) _).1
    unfold ind
    split_ifs <;> norm_num
  · intro a b _
    refine (cexp_mem_Icc _ _ 0 1 (fun t => ?_) _).2
    unfold ind
    split_ifs <;> norm_num
  · intro a b _ u hu v hv
    have hc : pc Q a b (u, v) = pc Q a b (x a, x b) := by
      simp only [Xc, cls, Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
      simp only [pc, pcol, hu, hv]
    have hp := cexp_congr (pc Q a b) (ind (Gc P x a b)) hc
    simp only [b2, Gc] at hp ⊢
    rw [hp]
    ring
  · intro a b hab
    have hg := (g2 a b hab).2
    have h1 := ex_mul_ind_cls (pc Q a b)
      (fun s => (b2 P Q Q' a b (P a b (x a, x b)) s) ^ 2) (x a, x b)
    have hfun : (fun t : V × V => (b2 P Q Q' a b (P a b (x a, x b)) t) ^ 2 *
        (ind (Xc Q x a) t.1 * ind (Xc Q x b) t.2)) =
        fun y => (b2 P Q Q' a b (P a b (x a, x b)) y) ^ 2 *
          ind (cls (pc Q a b) (pc Q a b (x a, x b))) y :=
      funext fun t => by rw [B2_ind_prod]
    show ex (fun t : V × V => (b2 P Q Q' a b (P a b (x a, x b)) t) ^ 2 *
        (ind (Xc Q x a) t.1 * ind (Xc Q x b) t.2)) ≤ _
    rw [hfun, h1, B2_ex_ind_prod]
    exact mul_le_mul_of_nonneg_right hg
      (mul_nonneg (B2_ex_nonneg_ind _) (B2_ex_nonneg_ind _))
  · intro a b hab S₁ S₂
    exact h2.disc_le a b hab (P a b (x a, x b)) S₁ S₂

end B2

/-! `bridge3` (helpers `B3_*`). At a point configuration all of whose faces are good, the faces have
Tao's decomposition (his (30) to (33) for `j = 3`). -/
section B3

/-- The triad weight of the cells of `x` is the indicator of the `cellc`-class of `tr i x`. -/
lemma B3_triw_eq {V : Type} [Fintype V] [DecidableEq V] (P : Fin 4 → Fin 4 → V × V → ℕ)
    (Q : Fin 4 → V → ℕ) (x : Fin 4 → V) (i : Fin 4) (t : V × V × V) :
    triw (Xc Q x) (Gc P x) i t = ind (cls (cellc P Q i) (cellc P Q i (tr i x))) t := by
  obtain ⟨t1, t2, t3⟩ := t
  simp only [triw, Xc, Gc, cls, cellc, tc, tcol, tr, ind, Finset.mem_filter, Finset.mem_univ,
    true_and, Nat.pair_eq_pair]
  simp only [ite_zero_mul_ite_zero, mul_one]
  exact if_congr (by tauto) rfl rfl

lemma B3_ex_nonneg {Ω : Type} [Fintype Ω] (f : Ω → ℝ) (h : ∀ y, 0 ≤ f y) : 0 ≤ ex f := by
  unfold ex
  exact div_nonneg (Finset.sum_nonneg (fun y _ => h y)) (Nat.cast_nonneg _)

lemma bridge3 {V : Type} [Fintype V] [DecidableEq V] (E : Fin 4 → Finset (V × V × V))
    (P P' : Fin 4 → Fin 4 → V × V → ℕ) (Q : Fin 4 → V → ℕ) (gap η τ σ : ℝ)
    (h3 : Reg3 E P P' gap η) (x : Fin 4 → V)
    (g3 : ∀ i, Good3 E P P' Q τ σ i (tr i x)) :
    ∃ (p : Fin 4 → ℝ) (bf cf : Fin 4 → V × V × V → ℝ),
      Dec3 (Xc Q x) (Gc P x) E p bf cf σ η ∧ ∀ i, τ ≤ p i := by
  have hf : ∀ i (t : V × V × V), 0 ≤ ind (E i) t ∧ ind (E i) t ≤ 1 := by
    intro i t
    unfold ind
    split_ifs <;> norm_num
  refine ⟨fun i => cexp (tc P i) (ind (E i)) (tr i x), fun i => b3 E P P' i,
    fun i t => ind (E i) t - cexp (tc P' i) (ind (E i)) t, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro i
    exact (cexp_mem_Icc _ _ 0 1 (hf i) _).1
  · intro i
    exact (cexp_mem_Icc _ _ 0 1 (hf i) _).2
  · intro i t ht1 ht2 ht3
    have hc : tc P i t = tc P i (tr i x) := by
      simp only [Gc, cls, Finset.mem_filter, Finset.mem_univ, true_and] at ht1 ht2 ht3
      simp only [tc, tcol, tr, ht1, ht2, ht3]
    have hp := cexp_congr (tc P i) (ind (E i)) hc
    simp only [b3]
    rw [hp]
    ring
  · intro i
    have hw : (fun t => (b3 E P P' i t) ^ 2 * triw (Xc Q x) (Gc P x) i t) =
        (fun t => (b3 E P P' i t) ^ 2 * ind (cls (cellc P Q i) (cellc P Q i (tr i x))) t) := by
      funext t
      rw [B3_triw_eq]
    have hw' : triw (Xc Q x) (Gc P x) i =
        ind (cls (cellc P Q i) (cellc P Q i (tr i x))) := by
      funext t
      rw [B3_triw_eq]
    rw [hw, hw', ex_mul_ind_cls]
    have hnn : 0 ≤ ex (ind (cls (cellc P Q i) (cellc P Q i (tr i x)))) :=
      B3_ex_nonneg _ (fun y => by unfold ind; split_ifs <;> norm_num)
    exact mul_le_mul_of_nonneg_right (g3 i).2 hnn
  · intro i S₁ S₂ S₃
    exact h3.disc_le i S₁ S₂ S₃
  · intro i
    exact (g3 i).1

end B3

/-! `kk_facts` (helpers `KKF_*`). The three pulled back graphs: numbers of edges, and the product
identity `(triangle of face i) * (K_4 with i doubled) = (K_4) ^ 2` for arbitrary vertex weights
`μ` and pair weights `p`. -/
section KKF

/-- The six edges of `K_4`. -/
lemma KKF_KK_id : KK (id : Fin 4 → Fin 4) = {(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)} := by
  decide

/-- The three edges of a face. -/
lemma KKF_KK_sa (i : Fin 4) : KK i.succAbove = {(0, 1), (0, 2), (1, 2)} := by
  revert i; decide

lemma KKF_KK_dbl0 : KK (dbl 0) = {(some 0, some 1), (some 0, some 2), (some 0, some 3),
    (some 1, some 2), (some 1, some 3), (some 2, some 3), (none, some 1), (none, some 2),
    (none, some 3)} := by
  decide

lemma KKF_KK_dbl1 : KK (dbl 1) = {(some 0, some 1), (some 0, some 2), (some 0, some 3),
    (some 1, some 2), (some 1, some 3), (some 2, some 3), (some 0, none), (none, some 2),
    (none, some 3)} := by
  decide

lemma KKF_KK_dbl2 : KK (dbl 2) = {(some 0, some 1), (some 0, some 2), (some 0, some 3),
    (some 1, some 2), (some 1, some 3), (some 2, some 3), (some 0, none), (some 1, none),
    (none, some 3)} := by
  decide

lemma KKF_KK_dbl3 : KK (dbl 3) = {(some 0, some 1), (some 0, some 2), (some 0, some 3),
    (some 1, some 2), (some 1, some 3), (some 2, some 3), (some 0, none), (some 1, none),
    (some 2, none)} := by
  decide

lemma kk_facts (i : Fin 4) (μ : Fin 4 → ℝ) (p : Fin 4 → Fin 4 → ℝ) :
    (KK (id : Fin 4 → Fin 4)).card = 6 ∧ (KK i.succAbove).card = 3 ∧ (KK (dbl i)).card = 9 ∧
    ((∏ k : Fin 3, μ (i.succAbove k)) * ∏ e ∈ KK i.succAbove, p (i.succAbove e.1) (i.succAbove e.2)) *
      ((∏ o : Option (Fin 4), μ (dbl i o)) * ∏ e ∈ KK (dbl i), p (dbl i e.1) (dbl i e.2)) =
      ((∏ a, μ a) * ∏ e ∈ KK (id : Fin 4 → Fin 4), p e.1 e.2) ^ 2 := by
  refine ⟨by rw [KKF_KK_id]; rfl, by rw [KKF_KK_sa i]; rfl, ?_, ?_⟩
  · revert i; decide
  rw [KKF_KK_id, KKF_KK_sa i]
  fin_cases i
  · simp only [Fin.zero_eta, KKF_KK_dbl0]
    simp [Fin.prod_univ_three, Fin.prod_univ_four, Fintype.prod_option, dbl, Fin.succAbove]
    ring
  · simp only [Fin.mk_one, KKF_KK_dbl1]
    simp [Fin.prod_univ_three, Fin.prod_univ_four, Fintype.prod_option, dbl, Fin.succAbove]
    ring
  · simp only [Fin.reduceFinMk, KKF_KK_dbl2]
    simp [Fin.prod_univ_three, Fin.prod_univ_four, Fintype.prod_option, dbl, Fin.succAbove]
    ring
  · simp only [Fin.reduceFinMk, KKF_KK_dbl3]
    simp [Fin.prod_univ_three, Fin.prod_univ_four, Fintype.prod_option, dbl, Fin.succAbove]
    ring

end KKF

/-! `order2_est` (helpers `O2_*`). The three graph counts in a good cell: `K_4` is at least `4/5` of
its expected value `Π`, and for each face the triangle count times the doubled count is at most
`3/2 * Π ^ 2`. -/
section O2

/-- The mean of an indicator is at most `1`. -/
lemma O2_ex_ind_le_one {V : Type} [Fintype V] [DecidableEq V] (S : Finset V) :
    ex (ind S) ≤ 1 := by
  unfold ex
  refine div_le_one_of_le₀ ?_ (Nat.cast_nonneg _)
  calc ∑ x, ind S x ≤ ∑ _x : V, (1 : ℝ) :=
        Finset.sum_le_sum (fun x _ => by unfold ind; split_ifs <;> norm_num)
    _ = (Fintype.card V : ℝ) := by simp

/-- The order 2 count of a pull-back with at most `5` vertices and at most `9` edges, as a
relative error band around its expected value, together with the lower bound for the expected
value. -/
lemma O2_gen {K V : Type} [Fintype K] [DecidableEq K] [Fintype V] [DecidableEq V]
    (φ : K → Fin 4) (X : Fin 4 → Finset V) (G : Fin 4 → Fin 4 → Finset (V × V))
    (p : Fin 4 → Fin 4 → ℝ) (bf cf : Fin 4 → Fin 4 → V × V → ℝ) (σ η τ₁ τ₂ : ℝ)
    (hd : Dec2 X G p bf cf σ η) (hτ₁ : 0 < τ₁) (hτ₂ : 0 < τ₂) (hσ : 0 ≤ σ) (hη0 : 0 ≤ η)
    (hμ : ∀ a, τ₁ ≤ ex (ind (X a))) (hp : ∀ a b, a < b → τ₂ ≤ p a b)
    (hs : 64 * Real.sqrt σ ≤ τ₂ ^ 9) (hη : 100 * η ≤ τ₂ ^ 9 * τ₁ ^ 5)
    (hm : Fintype.card K ≤ 5) (hc : (KK φ).card ≤ 9) :
    τ₁ ^ Fintype.card K * τ₂ ^ (KK φ).card ≤
      (∏ k, ex (ind (X (φ k)))) * ∏ e ∈ KK φ, p (φ e.1) (φ e.2) ∧
    |homp φ X G - (∏ k, ex (ind (X (φ k)))) * ∏ e ∈ KK φ, p (φ e.1) (φ e.2)| ≤
      ((KK φ).card : ℝ) * (1 / 64 + 1 / 100) *
        ((∏ k, ex (ind (X (φ k)))) * ∏ e ∈ KK φ, p (φ e.1) (φ e.2)) := by
  have h1 : τ₁ ≤ 1 := (hμ 0).trans (O2_ex_ind_le_one _)
  have h2 : τ₂ ≤ 1 := (hp 0 1 (by decide)).trans (hd.p_le_one 0 1 (by decide))
  have hM : τ₁ ^ Fintype.card K ≤ ∏ k, ex (ind (X (φ k))) := by
    calc τ₁ ^ Fintype.card K = ∏ _k : K, τ₁ := by
          rw [Finset.prod_const, Finset.card_univ]
      _ ≤ ∏ k, ex (ind (X (φ k))) :=
          Finset.prod_le_prod (fun _ _ => hτ₁.le) (fun k _ => hμ (φ k))
  have hP : τ₂ ^ (KK φ).card ≤ ∏ e ∈ KK φ, p (φ e.1) (φ e.2) := by
    calc τ₂ ^ (KK φ).card = ∏ _e ∈ KK φ, τ₂ := by rw [Finset.prod_const]
      _ ≤ ∏ e ∈ KK φ, p (φ e.1) (φ e.2) :=
          Finset.prod_le_prod (fun _ _ => hτ₂.le)
            (fun e he => hp _ _ (Finset.mem_filter.mp he).2)
  have hM5 : τ₁ ^ 5 ≤ τ₁ ^ Fintype.card K := pow_le_pow_of_le_one hτ₁.le h1 hm
  have hP9 : τ₂ ^ 9 ≤ τ₂ ^ (KK φ).card := pow_le_pow_of_le_one hτ₂.le h2 hc
  have hM0 : 0 < τ₁ ^ 5 := pow_pos hτ₁ 5
  have hP0 : 0 < τ₂ ^ 9 := pow_pos hτ₂ 9
  have hcnt := homp_cnt φ X G p bf cf σ η hσ hη0 hd
  generalize (∏ k, ex (ind (X (φ k)))) = M at hM hcnt ⊢
  generalize (∏ e ∈ KK φ, p (φ e.1) (φ e.2)) = P at hP hcnt ⊢
  refine ⟨mul_le_mul hM hP (pow_nonneg hτ₂.le _) (by linarith), hcnt.trans ?_⟩
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  have a1 : Real.sqrt σ * M ≤ P / 64 * M :=
    mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have a2 : τ₂ ^ 9 * τ₁ ^ 5 ≤ P * M :=
    mul_le_mul (by linarith) (by linarith) hM0.le (by linarith)
  linarith

lemma order2_est {V : Type} [Fintype V] [DecidableEq V] (X : Fin 4 → Finset V)
    (G : Fin 4 → Fin 4 → Finset (V × V))
    (p : Fin 4 → Fin 4 → ℝ) (bf cf : Fin 4 → Fin 4 → V × V → ℝ) (σ η τ₁ τ₂ : ℝ)
    (hd : Dec2 X G p bf cf σ η) (hτ₁ : 0 < τ₁) (hτ₂ : 0 < τ₂) (hσ : 0 ≤ σ) (hη0 : 0 ≤ η)
    (hμ : ∀ a, τ₁ ≤ ex (ind (X a))) (hp : ∀ a b, a < b → τ₂ ≤ p a b)
    (hs : 64 * Real.sqrt σ ≤ τ₂ ^ 9) (hη : 100 * η ≤ τ₂ ^ 9 * τ₁ ^ 5) :
    τ₁ ^ 4 * τ₂ ^ 6 ≤ (∏ a, ex (ind (X a))) * ∏ e ∈ KK (id : Fin 4 → Fin 4), p e.1 e.2 ∧
    4 / 5 * ((∏ a, ex (ind (X a))) * ∏ e ∈ KK (id : Fin 4 → Fin 4), p e.1 e.2) ≤ ex (w4 X G) ∧
    ∀ i : Fin 4, ex (triw X G i) * ex (fun t => triw X G i t * (lnk X G i t) ^ 2) ≤
      3 / 2 * ((∏ a, ex (ind (X a))) * ∏ e ∈ KK (id : Fin 4 → Fin 4), p e.1 e.2) ^ 2 := by
  obtain ⟨k6, -, -, -⟩ := kk_facts 0 (fun _ => 0) (fun _ _ => 0)
  have hid := O2_gen (id : Fin 4 → Fin 4) X G p bf cf σ η τ₁ τ₂ hd hτ₁ hτ₂ hσ hη0 hμ hp hs hη
    (by rw [Fintype.card_fin]; norm_num) (by rw [k6]; norm_num)
  simp only [id_eq, Fintype.card_fin, k6, Nat.cast_ofNat] at hid
  have hw : ex (w4 X G) = homp (id : Fin 4 → Fin 4) X G := rfl
  rw [hw]
  generalize hPi : ((∏ a, ex (ind (X a))) * ∏ e ∈ KK (id : Fin 4 → Fin 4), p e.1 e.2) = Pi at hid ⊢
  obtain ⟨hlow, habs⟩ := hid
  have hPi0 : 0 < Pi := lt_of_lt_of_le (mul_pos (pow_pos hτ₁ 4) (pow_pos hτ₂ 6)) hlow
  refine ⟨hlow, by linarith [(abs_le.mp habs).1], fun i => ?_⟩
  obtain ⟨-, k3, k9, hprod⟩ := kk_facts i (fun a => ex (ind (X a))) p
  rw [hPi] at hprod
  have hT := (O2_gen i.succAbove X G p bf cf σ η τ₁ τ₂ hd hτ₁ hτ₂ hσ hη0 hμ hp hs hη
    (by rw [Fintype.card_fin]; norm_num) (by rw [k3]; norm_num))
  have hD := (O2_gen (dbl i) X G p bf cf σ η τ₁ τ₂ hd hτ₁ hτ₂ hσ hη0 hμ hp hs hη
    (by rw [Fintype.card_option, Fintype.card_fin]) (by rw [k9]))
  rw [k3] at hT
  rw [k9] at hD
  rw [triw_hom, dbl_hom]
  generalize ((∏ k : Fin 3, ex (ind (X (i.succAbove k)))) *
    ∏ e ∈ KK i.succAbove, p (i.succAbove e.1) (i.succAbove e.2)) = A at hT hprod
  generalize ((∏ o : Option (Fin 4), ex (ind (X (dbl i o)))) *
    ∏ e ∈ KK (dbl i), p (dbl i e.1) (dbl i e.2)) = B at hD hprod
  obtain ⟨hA, hTa⟩ := hT
  obtain ⟨hB, hDa⟩ := hD
  have hA0 : 0 < A := lt_of_lt_of_le (mul_pos (pow_pos hτ₁ _) (pow_pos hτ₂ _)) hA
  have hB0 : 0 < B := lt_of_lt_of_le (mul_pos (pow_pos hτ₁ _) (pow_pos hτ₂ _)) hB
  push_cast at hTa hDa
  have hT1 : homp i.succAbove X G ≤ 11 / 10 * A := by linarith [(abs_le.mp hTa).2]
  have hD1 : homp (dbl i) X G ≤ 5 / 4 * B := by linarith [(abs_le.mp hDa).2]
  have hD0 : 0 ≤ homp (dbl i) X G := by linarith [(abs_le.mp hDa).1]
  calc homp i.succAbove X G * homp (dbl i) X G
      ≤ (11 / 10 * A) * (5 / 4 * B) := mul_le_mul hT1 hD1 hD0 (by linarith)
    _ = 11 / 8 * (A * B) := by ring
    _ = 11 / 8 * Pi ^ 2 := by rw [hprod]
    _ ≤ 3 / 2 * Pi ^ 2 := mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)

end O2

/-! `cell` (helpers `CL_*`). A good point configuration lies in a cell with many tetrahedra (Tao
Lemma 3.4 as used in the proof of Theorem 1.13): explicit lower bound. -/
section CL

/-- Indicators are non-negative. -/
lemma CL_ind_nonneg {Ω : Type} [DecidableEq Ω] (S : Finset Ω) (x : Ω) : 0 ≤ ind S x := by
  unfold ind
  split_ifs <;> norm_num

/-- Indicators are at most one. -/
lemma CL_ind_le_one {Ω : Type} [DecidableEq Ω] (S : Finset Ω) (x : Ω) : ind S x ≤ 1 := by
  unfold ind
  split_ifs <;> norm_num

/-- The mean is monotone. -/
lemma CL_ex_mono {Ω : Type} [Fintype Ω] (f g : Ω → ℝ) (h : ∀ x, f x ≤ g x) : ex f ≤ ex g := by
  unfold ex
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ => h x) (Nat.cast_nonneg _)

/-- The density of a set is at most one. -/
lemma CL_ex_ind_le_one {Ω : Type} [Fintype Ω] [DecidableEq Ω] (S : Finset Ω) :
    ex (ind S) ≤ 1 := by
  unfold ex
  have h : ∑ x, ind S x ≤ (Fintype.card Ω : ℝ) := by
    calc ∑ x, ind S x ≤ ∑ _x : Ω, (1 : ℝ) := Finset.sum_le_sum fun x _ => CL_ind_le_one S x
      _ = (Fintype.card Ω : ℝ) := by simp
  exact div_le_one_of_le₀ h (Nat.cast_nonneg _)

/-- The weight `w4` is at most one. -/
lemma CL_w4_le_one {V : Type} [DecidableEq V] (X : Fin 4 → Finset V)
    (G : Fin 4 → Fin 4 → Finset (V × V)) (x : Fin 4 → V) : w4 X G x ≤ 1 := by
  unfold w4
  exact mul_le_one₀
    (Finset.prod_le_one (fun k _ => CL_ind_nonneg _ _) (fun k _ => CL_ind_le_one _ _))
    (Finset.prod_nonneg fun e _ => CL_ind_nonneg _ _)
    (Finset.prod_le_one (fun e _ => CL_ind_nonneg _ _) (fun e _ => CL_ind_le_one _ _))

/-- One error term of `cnt3`, bounded with `sqrt (3 / 2) ≤ 5 / 4`. -/
lemma CL_sqrt_bound (σ M T D : ℝ) (hσ : 0 ≤ σ) (hM : 0 ≤ M) (hTD : T * D ≤ 3 / 2 * M ^ 2) :
    Real.sqrt (σ * T * D) ≤ Real.sqrt σ * (5 / 4) * M := by
  have h1 : σ * T * D ≤ σ * (5 / 4 * M) ^ 2 := by
    have h2 : T * D ≤ (5 / 4 * M) ^ 2 := by nlinarith [sq_nonneg M]
    calc σ * T * D = σ * (T * D) := by ring
      _ ≤ σ * (5 / 4 * M) ^ 2 := mul_le_mul_of_nonneg_left h2 hσ
  calc Real.sqrt (σ * T * D) ≤ Real.sqrt (σ * (5 / 4 * M) ^ 2) := Real.sqrt_le_sqrt h1
    _ = Real.sqrt σ * (5 / 4 * M) := by
        rw [Real.sqrt_mul hσ, Real.sqrt_sq (by positivity)]
    _ = Real.sqrt σ * (5 / 4) * M := by ring

/-- The numeric chain of `cell`, over the reals. -/
lemma CL_arith (τ₁ τ₂ τ₃ η s M N A pp : ℝ) (hτ₁ : 0 < τ₁) (hτ₁1 : τ₁ ≤ 1) (hτ₂ : 0 < τ₂)
    (hτ₂1 : τ₂ ≤ 1) (hτ₃ : 0 < τ₃) (hM : τ₁ ^ 4 * τ₂ ^ 6 ≤ M) (hN : 4 / 5 * M ≤ N)
    (hpp : τ₃ ^ 4 ≤ pp) (hs : 64 * s ≤ τ₃ ^ 4) (hη : 100 * η ≤ τ₃ ^ 4 * τ₂ ^ 9 * τ₁ ^ 5)
    (hc : |A - pp * N| ≤ 4 * (s * (5 / 4) * M + η)) :
    τ₃ ^ 4 * τ₂ ^ 6 * τ₁ ^ 4 / 4 ≤ A := by
  have ht : 0 < τ₃ ^ 4 := by positivity
  have hm : 0 < τ₁ ^ 4 * τ₂ ^ 6 := by positivity
  have hM0 : 0 ≤ M := hm.le.trans hM
  have e2 : τ₂ ^ 9 ≤ τ₂ ^ 6 := pow_le_pow_of_le_one hτ₂.le hτ₂1 (by norm_num)
  have e1 : τ₁ ^ 5 ≤ τ₁ ^ 4 := pow_le_pow_of_le_one hτ₁.le hτ₁1 (by norm_num)
  have h1 : τ₂ ^ 9 * τ₁ ^ 5 ≤ τ₂ ^ 6 * τ₁ ^ 4 :=
    mul_le_mul e2 e1 (by positivity) (by positivity)
  have h1' : τ₃ ^ 4 * (τ₂ ^ 9 * τ₁ ^ 5) ≤ τ₃ ^ 4 * (τ₂ ^ 6 * τ₁ ^ 4) :=
    mul_le_mul_of_nonneg_left h1 ht.le
  have h5 : τ₃ ^ 4 * (τ₁ ^ 4 * τ₂ ^ 6) ≤ τ₃ ^ 4 * M := mul_le_mul_of_nonneg_left hM ht.le
  have h3 : τ₃ ^ 4 * (4 / 5 * M) ≤ pp * N :=
    mul_le_mul hpp hN (by positivity) (ht.le.trans hpp)
  have h4 : 64 * s * M ≤ τ₃ ^ 4 * M := mul_le_mul_of_nonneg_right hs hM0
  have h6 := (abs_le.mp hc).1
  -- names for the products, so that the last step is linear
  have a1 : τ₃ ^ 4 * (τ₂ ^ 9 * τ₁ ^ 5) = τ₃ ^ 4 * τ₂ ^ 9 * τ₁ ^ 5 := by ring
  have a2 : τ₃ ^ 4 * (τ₂ ^ 6 * τ₁ ^ 4) = τ₃ ^ 4 * τ₂ ^ 6 * τ₁ ^ 4 := by ring
  have a3 : τ₃ ^ 4 * (τ₁ ^ 4 * τ₂ ^ 6) = τ₃ ^ 4 * τ₂ ^ 6 * τ₁ ^ 4 := by ring
  have a4 : τ₃ ^ 4 * (4 / 5 * M) = 4 / 5 * (τ₃ ^ 4 * M) := by ring
  have a5 : 4 * (s * (5 / 4) * M + η) = 5 * (s * M) + 4 * η := by ring
  have a6 : 64 * s * M = 64 * (s * M) := by ring
  rw [a1, a2] at h1'
  rw [a3] at h5
  rw [a4] at h3
  rw [a5] at h6
  rw [a6] at h4
  have hX : 0 ≤ τ₃ ^ 4 * M := by positivity
  linarith

lemma cell {V : Type} [Fintype V] [DecidableEq V] (E : Fin 4 → Finset (V × V × V))
    (P P' : Fin 4 → Fin 4 → V × V → ℕ)
    (Q Q' : Fin 4 → V → ℕ) (gap₃ gap₂ η τ₁ τ₂ τ₃ σ₂ σ₃ : ℝ)
    (h3 : Reg3 E P P' gap₃ η) (h2 : Reg2 P Q Q' gap₂ η)
    (hτ₁ : 0 < τ₁) (hτ₂ : 0 < τ₂) (hτ₃ : 0 < τ₃)
    (hs₂ : 64 * Real.sqrt σ₂ ≤ τ₂ ^ 9) (hs₃ : 64 * Real.sqrt σ₃ ≤ τ₃ ^ 4)
    (hη : 100 * η ≤ τ₃ ^ 4 * τ₂ ^ 9 * τ₁ ^ 5)
    (x : Fin 4 → V) (g1 : ∀ a, Good1 Q τ₁ a (x a))
    (g2 : ∀ a b, a < b → Good2 P Q Q' τ₂ σ₂ a b (x a, x b))
    (g3 : ∀ i, Good3 E P P' Q τ₃ σ₃ i (tr i x)) :
    τ₃ ^ 4 * τ₂ ^ 6 * τ₁ ^ 4 / 4 ≤ ex (fun y : Fin 4 → V => ∏ i, ind (E i) (tr i y)) := by
  obtain ⟨p₂, bf₂, cf₂, hd2, hp2⟩ := bridge2 P Q Q' gap₂ η τ₂ σ₂ h2 x g2
  obtain ⟨p₃, bf₃, cf₃, hd3, hp3⟩ := bridge3 E P P' Q gap₃ η τ₃ σ₃ h3 x g3
  have hσ₂ : 0 ≤ σ₂ :=
    (cexp_nonneg _ _ (fun s => sq_nonneg _) _).trans (g2 0 1 (by decide)).2
  have hσ₃ : 0 ≤ σ₃ := (cexp_nonneg _ _ (fun s => sq_nonneg _) _).trans (g3 0).2
  have hη0 : 0 ≤ η := (abs_nonneg _).trans (h3.disc_le 0 ∅ ∅ ∅)
  have hτ₃1 : τ₃ ≤ 1 := (hp3 0).trans (hd3.p_le_one 0)
  have hτ₂1 : τ₂ ≤ 1 := (hp2 0 1 (by decide)).trans (hd2.p_le_one 0 1 (by decide))
  have hτ₁1 : τ₁ ≤ 1 := (g1 0).trans (CL_ex_ind_le_one _)
  have hη2 : 100 * η ≤ τ₂ ^ 9 * τ₁ ^ 5 := by
    have h4 : τ₃ ^ 4 ≤ 1 := pow_le_one₀ hτ₃.le hτ₃1
    have hpos : 0 ≤ τ₂ ^ 9 * τ₁ ^ 5 := by positivity
    calc 100 * η ≤ τ₃ ^ 4 * τ₂ ^ 9 * τ₁ ^ 5 := hη
      _ = τ₃ ^ 4 * (τ₂ ^ 9 * τ₁ ^ 5) := by ring
      _ ≤ 1 * (τ₂ ^ 9 * τ₁ ^ 5) := mul_le_mul_of_nonneg_right h4 hpos
      _ = τ₂ ^ 9 * τ₁ ^ 5 := one_mul _
  obtain ⟨hPi, hN, hTD⟩ := order2_est (Xc Q x) (Gc P x) p₂ bf₂ cf₂ σ₂ η τ₁ τ₂ hd2 hτ₁ hτ₂ hσ₂ hη0
    g1 hp2 hs₂ hη2
  have hc := cnt3 (Xc Q x) (Gc P x) E p₃ bf₃ cf₃ σ₃ η hσ₃ hd3
  generalize (∏ a, ex (ind (Xc Q x a))) * ∏ e ∈ KK (id : Fin 4 → Fin 4), p₂ e.1 e.2 = M
    at hPi hN hTD
  have hM0 : 0 ≤ M := le_trans (by positivity) hPi
  have hsum : ∑ i : Fin 4, (Real.sqrt (σ₃ * ex (triw (Xc Q x) (Gc P x) i) *
        ex (fun t => triw (Xc Q x) (Gc P x) i t * (lnk (Xc Q x) (Gc P x) i t) ^ 2)) + η) ≤
      4 * (Real.sqrt σ₃ * (5 / 4) * M + η) := by
    calc ∑ i : Fin 4, (Real.sqrt (σ₃ * ex (triw (Xc Q x) (Gc P x) i) *
          ex (fun t => triw (Xc Q x) (Gc P x) i t * (lnk (Xc Q x) (Gc P x) i t) ^ 2)) + η)
        ≤ ∑ _i : Fin 4, (Real.sqrt σ₃ * (5 / 4) * M + η) :=
          Finset.sum_le_sum fun i _ =>
            add_le_add (CL_sqrt_bound σ₃ M _ _ hσ₃ hM0 (hTD i)) le_rfl
      _ = 4 * (Real.sqrt σ₃ * (5 / 4) * M + η) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          norm_num
  have hpp : τ₃ ^ 4 ≤ ∏ i, p₃ i := by
    calc τ₃ ^ 4 = ∏ _i : Fin 4, τ₃ := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ ≤ ∏ i, p₃ i := Finset.prod_le_prod (fun i _ => hτ₃.le) (fun i _ => hp3 i)
  have hA := CL_arith τ₁ τ₂ τ₃ η (Real.sqrt σ₃) M (ex (w4 (Xc Q x) (Gc P x)))
    (ex (fun y : Fin 4 → V => w4 (Xc Q x) (Gc P x) y * ∏ i, ind (E i) (tr i y))) (∏ i, p₃ i)
    hτ₁ hτ₁1 hτ₂ hτ₂1 hτ₃ hPi hN hpp hs₃ hη (hc.trans hsum)
  refine hA.trans (CL_ex_mono _ _ fun y => ?_)
  have hq : 0 ≤ ∏ i, ind (E i) (tr i y) := Finset.prod_nonneg fun i _ => CL_ind_nonneg _ _
  calc w4 (Xc Q x) (Gc P x) y * ∏ i, ind (E i) (tr i y)
      ≤ 1 * ∏ i, ind (E i) (tr i y) := mul_le_mul_of_nonneg_right (CL_w4_le_one _ _ y) hq
    _ = ∏ i, ind (E i) (tr i y) := one_mul _

end CL

/-! `good_of_mem` (helpers `GM_*`). A point configuration all of whose faces are retained is good at
every vertex, every pair and every face. -/
section GM

lemma good_of_mem {V : Type} [Fintype V] [DecidableEq V] (E : Fin 4 → Finset (V × V × V))
    (P P' : Fin 4 → Fin 4 → V × V → ℕ) (Q Q' : Fin 4 → V → ℕ) (τ₁ τ₂ τ₃ σ₂ σ₃ : ℝ)
    (y : Fin 4 → V) (h : ∀ i, tr i y ∈ Fg E P P' Q Q' τ₁ τ₂ τ₃ σ₂ σ₃ i) :
    (∀ a, Good1 Q τ₁ a (y a)) ∧ (∀ a b, a < b → Good2 P Q Q' τ₂ σ₂ a b (y a, y b)) ∧
      ∀ i, Good3 E P P' Q τ₃ σ₃ i (tr i y) := by
  classical
  have H := fun i => (Finset.mem_filter.mp (h i)).2
  refine ⟨?_, ?_, fun i => (H i).1⟩
  · intro a
    fin_cases a
    exacts [(H 1).2.2.1, (H 0).2.2.1, (H 0).2.2.2.1, (H 0).2.2.2.2]
  · intro a b hab
    fin_cases a <;> fin_cases b <;> first
      | exact absurd hab (by decide)
      | skip
    exacts [(H 3).2.1.1, (H 3).2.1.2.1, (H 1).2.1.2.1, (H 3).2.1.2.2, (H 0).2.1.2.1,
      (H 0).2.1.2.2]

end GM

/-! ### Layer F: assembly -/

/-! `removal_fin` (helpers `RF_*`). The removal lemma in the internal form (Tao, proof of Theorem
1.13). -/
section RF

/-- The level 3 density threshold. -/
noncomputable def RF_t3 (ε : ℝ) : ℝ := ε / 32

/-- The level 3 mean square threshold. -/
noncomputable def RF_s3 (ε : ℝ) : ℝ := RF_t3 ε ^ 8 / 4096

/-- The level 3 energy gap. -/
noncomputable def RF_g3 (ε : ℝ) : ℝ := RF_s3 ε * ε / 32

/-- The level 2 density threshold for `k` pair colours. -/
noncomputable def RF_t2 (ε : ℝ) (k : ℕ) : ℝ := ε / (96 * ((k : ℝ) + 1))

/-- The level 2 mean square threshold. -/
noncomputable def RF_s2 (ε : ℝ) (k : ℕ) : ℝ := RF_t2 ε k ^ 18 / 4096

/-- The level 2 energy gap. -/
noncomputable def RF_g2 (ε : ℝ) (k : ℕ) : ℝ := RF_s2 ε k * RF_t2 ε k

/-- The level 1 density threshold for `l` vertex colours. -/
noncomputable def RF_t1 (ε : ℝ) (l : ℕ) : ℝ := ε / (48 * ((l : ℝ) + 1))

/-- The uniformity tolerance. -/
noncomputable def RF_eta (ε : ℝ) (k l : ℕ) : ℝ :=
  RF_t3 ε ^ 4 * RF_t2 ε k ^ 9 * RF_t1 ε l ^ 5 / 100

lemma RF_frac_pos (ε c : ℝ) (hε : 0 < ε) (hc : 0 < c) (k : ℕ) :
    0 < ε / (c * ((k : ℝ) + 1)) := by
  have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  exact div_pos hε (mul_pos hc hk)

lemma RF_frac_anti (ε c : ℝ) (hε : 0 < ε) (hc : 0 < c) (k K : ℕ) (h : k ≤ K) :
    ε / (c * ((K : ℝ) + 1)) ≤ ε / (c * ((k : ℝ) + 1)) := by
  have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hkK : (k : ℝ) + 1 ≤ (K : ℝ) + 1 := by
    have : (k : ℝ) ≤ (K : ℝ) := Nat.cast_le.mpr h
    linarith
  exact div_le_div_of_nonneg_left hε.le (mul_pos hc hk) (mul_le_mul_of_nonneg_left hkK hc.le)

lemma RF_mul_frac_le (ε c : ℝ) (hε : 0 < ε) (hc : 0 < c) (k : ℕ) :
    (k : ℝ) * (ε / (c * ((k : ℝ) + 1))) ≤ ε / c := by
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  rw [← mul_div_assoc, div_le_div_iff₀ (mul_pos hc hk) hc]
  nlinarith [mul_pos hε hc]

lemma RF_t3_pos (ε : ℝ) (hε : 0 < ε) : 0 < RF_t3 ε := by
  unfold RF_t3; positivity

lemma RF_s3_pos (ε : ℝ) (hε : 0 < ε) : 0 < RF_s3 ε := by
  have := RF_t3_pos ε hε
  unfold RF_s3; positivity

lemma RF_g3_pos (ε : ℝ) (hε : 0 < ε) : 0 < RF_g3 ε := by
  have := RF_s3_pos ε hε
  unfold RF_g3; positivity

lemma RF_t2_pos (ε : ℝ) (hε : 0 < ε) (k : ℕ) : 0 < RF_t2 ε k :=
  RF_frac_pos ε 96 hε (by norm_num) k

lemma RF_s2_pos (ε : ℝ) (hε : 0 < ε) (k : ℕ) : 0 < RF_s2 ε k := by
  have := RF_t2_pos ε hε k
  unfold RF_s2; positivity

lemma RF_g2_pos (ε : ℝ) (hε : 0 < ε) (k : ℕ) : 0 < RF_g2 ε k :=
  mul_pos (RF_s2_pos ε hε k) (RF_t2_pos ε hε k)

lemma RF_t1_pos (ε : ℝ) (hε : 0 < ε) (l : ℕ) : 0 < RF_t1 ε l :=
  RF_frac_pos ε 48 hε (by norm_num) l

lemma RF_eta_pos (ε : ℝ) (hε : 0 < ε) (k l : ℕ) : 0 < RF_eta ε k l := by
  have h3 := RF_t3_pos ε hε
  have h2 := RF_t2_pos ε hε k
  have h1 := RF_t1_pos ε hε l
  unfold RF_eta; positivity

lemma RF_sqrt4 (t : ℝ) : 64 * Real.sqrt (t ^ 8 / 4096) = t ^ 4 := by
  have h : t ^ 8 / 4096 = (t ^ 4 / 64) ^ 2 := by ring
  rw [h, Real.sqrt_sq (by positivity)]
  ring

lemma RF_sqrt9 (t : ℝ) (ht : 0 ≤ t) : 64 * Real.sqrt (t ^ 18 / 4096) = t ^ 9 := by
  have h : t ^ 18 / 4096 = (t ^ 9 / 64) ^ 2 := by ring
  rw [h, Real.sqrt_sq (by positivity)]
  ring

lemma RF_s3_sqrt (ε : ℝ) : 64 * Real.sqrt (RF_s3 ε) ≤ RF_t3 ε ^ 4 :=
  le_of_eq (RF_sqrt4 (RF_t3 ε))

lemma RF_s2_sqrt (ε : ℝ) (hε : 0 < ε) (k : ℕ) : 64 * Real.sqrt (RF_s2 ε k) ≤ RF_t2 ε k ^ 9 :=
  le_of_eq (RF_sqrt9 (RF_t2 ε k) (RF_t2_pos ε hε k).le)

lemma RF_eta_le (ε : ℝ) (k l : ℕ) :
    100 * RF_eta ε k l ≤ RF_t3 ε ^ 4 * RF_t2 ε k ^ 9 * RF_t1 ε l ^ 5 := by
  unfold RF_eta
  exact le_of_eq (by ring)

/-- The cost of the four kinds of deleted triples adds up to at most `ε / 4`. -/
lemma RF_cost (ε : ℝ) (hε : 0 < ε) (k₂ k₁ : ℕ) :
    RF_t3 ε + RF_g3 ε / RF_s3 ε + 3 * ((k₂ : ℝ) * (RF_t2 ε k₂ + RF_g2 ε k₂ / RF_s2 ε k₂)) +
      3 * ((k₁ : ℝ) * RF_t1 ε k₁) ≤ ε / 4 := by
  have e3 : RF_g3 ε / RF_s3 ε = ε / 32 := by
    unfold RF_g3
    rw [mul_div_assoc, mul_div_cancel_left₀ _ (RF_s3_pos ε hε).ne']
  have e2 : RF_g2 ε k₂ / RF_s2 ε k₂ = RF_t2 ε k₂ := by
    unfold RF_g2
    rw [mul_div_cancel_left₀ _ (RF_s2_pos ε hε k₂).ne']
  have b2 : (k₂ : ℝ) * RF_t2 ε k₂ ≤ ε / 96 := RF_mul_frac_le ε 96 hε (by norm_num) k₂
  have b1 : (k₁ : ℝ) * RF_t1 ε k₁ ≤ ε / 48 := RF_mul_frac_le ε 48 hε (by norm_num) k₁
  have e0 : RF_t3 ε = ε / 32 := rfl
  rw [e3, e2, e0]
  linarith

/-- The tetrahedron density threshold is below the lower bound of every cell. -/
lemma RF_delta_lt (c a a' b b' : ℝ) (hc : 0 < c) (ha : 0 < a) (haa : a ≤ a') (hb : 0 < b)
    (hbb : b ≤ b') : c * a ^ 6 * b ^ 4 / 8 < c * a' ^ 6 * b' ^ 4 / 4 := by
  have h6 : a ^ 6 ≤ a' ^ 6 := pow_le_pow_left₀ ha.le haa 6
  have h4 : b ^ 4 ≤ b' ^ 4 := pow_le_pow_left₀ hb.le hbb 4
  have hpos : 0 < c * a ^ 6 * b ^ 4 := by positivity
  have hle : c * a ^ 6 * b ^ 4 ≤ c * a' ^ 6 * b' ^ 4 := by
    have h1 : c * a ^ 6 ≤ c * a' ^ 6 := mul_le_mul_of_nonneg_left h6 hc.le
    have h2 : 0 ≤ c * a' ^ 6 := by positivity
    have h3 : (0 : ℝ) ≤ b ^ 4 := by positivity
    exact mul_le_mul h1 h4 h3 h2
  linarith

lemma removal_fin : RemovalFin := by
  intro ε hε
  obtain ⟨K, hK⟩ := reg (RF_g3 ε) (RF_g2 ε) (RF_eta ε) (RF_g3_pos ε hε) (RF_g2_pos ε hε)
    (RF_eta_pos ε hε)
  have ht3 := RF_t3_pos ε hε
  refine ⟨RF_t3 ε ^ 4 * RF_t2 ε K ^ 6 * RF_t1 ε K ^ 4 / 8, ?_, fun V _ _ E hE => ?_⟩
  · have h2 := RF_t2_pos ε hε K
    have h1 := RF_t1_pos ε hε K
    positivity
  obtain ⟨k₂, k₁, P, P', Q, Q', hk₂, hk₁, hP, hQ, h3, h2⟩ := hK V E
  have ht2 := RF_t2_pos ε hε k₂
  have ht1 := RF_t1_pos ε hε k₁
  refine ⟨fun i => Fg E P P' Q Q' (RF_t1 ε k₁) (RF_t2 ε k₂) (RF_t3 ε) (RF_s2 ε k₂) (RF_s3 ε) i,
    fun i => ?_, fun i => ?_, fun y hy => ?_⟩
  · classical
    unfold Fg
    exact Finset.filter_subset _ _
  · have hc := cost_face E P P' Q Q' k₂ k₁ (RF_g3 ε) (RF_g2 ε k₂) (RF_eta ε k₂ k₁) (RF_t1 ε k₁)
      (RF_t2 ε k₂) (RF_t3 ε) (RF_s2 ε k₂) (RF_s3 ε) h3 h2 hP hQ ht1.le ht2.le ht3.le
      (RF_s2_pos ε hε k₂) (RF_s3_pos ε hε) i
    refine hc.trans ?_
    exact mul_le_mul_of_nonneg_right (RF_cost ε hε k₂ k₁) (by positivity)
  · obtain ⟨g1, g2, g3⟩ := good_of_mem E P P' Q Q' (RF_t1 ε k₁) (RF_t2 ε k₂) (RF_t3 ε)
      (RF_s2 ε k₂) (RF_s3 ε) y hy
    have hcell := cell E P P' Q Q' (RF_g3 ε) (RF_g2 ε k₂) (RF_eta ε k₂ k₁) (RF_t1 ε k₁)
      (RF_t2 ε k₂) (RF_t3 ε) (RF_s2 ε k₂) (RF_s3 ε) h3 h2 ht1 ht2 ht3 (RF_s2_sqrt ε hε k₂)
      (RF_s3_sqrt ε) (RF_eta_le ε k₂ k₁) y g1 g2 g3
    have hlt := RF_delta_lt (RF_t3 ε ^ 4) (RF_t2 ε K) (RF_t2 ε k₂) (RF_t1 ε K) (RF_t1 ε k₁)
      (by positivity) (RF_t2_pos ε hε K) (RF_frac_anti ε 96 hε (by norm_num) k₂ K hk₂)
      (RF_t1_pos ε hε K) (RF_frac_anti ε 48 hε (by norm_num) k₁ K hk₁)
    exact absurd (hcell.trans hE) (not_le.mpr hlt)

end RF

/-! `conv` (helpers `CV_*`). Translation to the target statement. -/
section CV

lemma CV_sum_eq {V : Type} [Fintype V] (f : (Fin 4 → V) → ℝ) :
    ∑ y, f y = ∑ q : V × V × V × V, f ![q.1, q.2.1, q.2.2.1, q.2.2.2] := by
  let e : (V × V × V × V) ≃ (Fin 4 → V) :=
    { toFun := fun q => ![q.1, q.2.1, q.2.2.1, q.2.2.2]
      invFun := fun y => (y 0, y 1, y 2, y 3)
      left_inv := fun q => rfl
      right_inv := fun y => by
        funext i
        fin_cases i <;> rfl }
  exact (Equiv.sum_comp e f).symm

lemma conv (h : RemovalFin) : Target := by
  intro ε hε
  obtain ⟨δ, hδ, hR⟩ := h ε hε
  refine ⟨δ, hδ, ?_⟩
  intro V _ _ E₁ E₂ E₃ E₄ hcount
  have hsum : (∑ y : Fin 4 → V, ∏ i, ind (![E₁, E₂, E₃, E₄] i) (tr i y)) =
      ((univ.filter fun q : V × V × V × V =>
          (q.2.1, q.2.2.1, q.2.2.2) ∈ E₁ ∧ (q.1, q.2.2.1, q.2.2.2) ∈ E₂ ∧
            (q.1, q.2.1, q.2.2.2) ∈ E₃ ∧ (q.1, q.2.1, q.2.2.1) ∈ E₄).card : ℝ) := by
    rw [CV_sum_eq, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    simp only [Fin.prod_univ_four]
    change ind E₁ (q.2.1, q.2.2.1, q.2.2.2) * ind E₂ (q.1, q.2.2.1, q.2.2.2) *
      ind E₃ (q.1, q.2.1, q.2.2.2) * ind E₄ (q.1, q.2.1, q.2.2.1) = _
    unfold ind
    by_cases h1 : (q.2.1, q.2.2.1, q.2.2.2) ∈ E₁ <;>
      by_cases h2 : (q.1, q.2.2.1, q.2.2.2) ∈ E₂ <;>
      by_cases h3 : (q.1, q.2.1, q.2.2.2) ∈ E₃ <;>
      by_cases h4 : (q.1, q.2.1, q.2.2.1) ∈ E₄ <;>
      simp [h1, h2, h3, h4]
  have hex : ex (fun y : Fin 4 → V => ∏ i, ind (![E₁, E₂, E₃, E₄] i) (tr i y)) ≤ δ := by
    unfold ex
    rw [hsum, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
    rcases eq_or_lt_of_le (Nat.cast_nonneg (Fintype.card V) : (0 : ℝ) ≤ Fintype.card V) with h0 | h0
    · rw [← h0]
      simp [hδ.le]
    · rw [div_le_iff₀ (pow_pos h0 4)]
      exact hcount
  obtain ⟨F, hsub, hcost, hno⟩ := hR V ![E₁, E₂, E₃, E₄] hex
  have c0 : (((E₁ \ F 0).card : ℕ) : ℝ) ≤ ε / 4 * (Fintype.card V : ℝ) ^ 3 := hcost 0
  have c1 : (((E₂ \ F 1).card : ℕ) : ℝ) ≤ ε / 4 * (Fintype.card V : ℝ) ^ 3 := hcost 1
  have c2 : (((E₃ \ F 2).card : ℕ) : ℝ) ≤ ε / 4 * (Fintype.card V : ℝ) ^ 3 := hcost 2
  have c3 : (((E₄ \ F 3).card : ℕ) : ℝ) ≤ ε / 4 * (Fintype.card V : ℝ) ^ 3 := hcost 3
  refine ⟨F 0, hsub 0, F 1, hsub 1, F 2, hsub 2, F 3, hsub 3, ?_, ?_⟩
  · push_cast
    linarith
  · rintro x y z w ⟨h1, h2, h3, h4⟩
    apply hno ![x, y, z, w]
    intro i
    fin_cases i
    exacts [h1, h2, h3, h4]

end CV

/-- The tetrahedron removal lemma for 4-partite 3-uniform hypergraphs. -/
theorem tetra_removal :
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ (V : Type) [Fintype V] [DecidableEq V] (E₁ E₂ E₃ E₄ : Finset (V × V × V)),
        ((univ.filter fun q : V × V × V × V =>
            (q.2.1, q.2.2.1, q.2.2.2) ∈ E₁ ∧ (q.1, q.2.2.1, q.2.2.2) ∈ E₂ ∧
              (q.1, q.2.1, q.2.2.2) ∈ E₃ ∧ (q.1, q.2.1, q.2.2.1) ∈ E₄).card : ℝ)
            ≤ δ * (Fintype.card V : ℝ) ^ 4 →
          ∃ F₁ ⊆ E₁, ∃ F₂ ⊆ E₂, ∃ F₃ ⊆ E₃, ∃ F₄ ⊆ E₄,
            (((E₁ \ F₁).card + (E₂ \ F₂).card + (E₃ \ F₃).card + (E₄ \ F₄).card : ℕ) : ℝ)
                ≤ ε * (Fintype.card V : ℝ) ^ 3 ∧
              ∀ x y z w : V, ¬ ((y, z, w) ∈ F₁ ∧ (x, z, w) ∈ F₂ ∧ (x, y, w) ∈ F₃ ∧ (x, y, z) ∈ F₄) :=
  conv removal_fin

end OMA.Tetra
end

section
namespace BoundedFourAP
open scoped Pointwise

/-- The common vertex set needed by the four simplex coordinates has linear size. -/
theorem vertex_bound (K : ℕ) (A : Finset ℤ) (hne : 0 < A.card)
    (dbl : (A+A).card ≤ K*A.card) :
    (A ∪ (-(6 • A)) ∪ (4 • A)).card ≤ (1+K^6+K^4)*A.card := by
  have ratio : ((A+A).card : ℚ≥0)/A.card ≤ K := by
    apply (div_le_iff₀ (by exact_mod_cast hne : (0:ℚ≥0) < A.card)).2
    exact_mod_cast dbl
  have iter (m : ℕ) : (m • A).card ≤ K^m*A.card := by
    have h := Finset.pluennecke_ruzsa_inequality_nsmul_add (Finset.card_pos.mp hne) A m
    have hm := pow_le_pow_left₀ (by positivity : (0:ℚ≥0) ≤ (A+A).card/A.card) ratio m
    exact_mod_cast h.trans (mul_le_mul_of_nonneg_right hm (by positivity))
  have h₁ := Finset.card_union_le A (-(6 • A))
  have h₂ := Finset.card_union_le (A ∪ (-(6 • A))) (4 • A)
  rw [Finset.card_neg] at h₁
  have k₆ := iter 6
  have k₄ := iter 4
  rw [add_mul,add_mul,one_mul]
  omega
end BoundedFourAP
end

section
namespace BoundedFourAP
open Finset
open scoped Pointwise

private lemma deletion_count {T X : Type} [Fintype T] [DecidableEq X]
    (f₁ f₂ f₃ f₄ : T → X) (h₁ : Function.Injective f₁) (h₂ : Function.Injective f₂)
    (h₃ : Function.Injective f₃) (h₄ : Function.Injective f₄) (S₁ S₂ S₃ S₄ : Finset X)
    (cover : ∀ t, f₁ t ∈ S₁ ∨ f₂ t ∈ S₂ ∨ f₃ t ∈ S₃ ∨ f₄ t ∈ S₄) :
    Fintype.card T ≤ S₁.card + S₂.card + S₃.card + S₄.card := by
  classical
  let B (f : T → X) (S : Finset X) := univ.filter (fun i => f i ∈ S)
  have cap (f : T → X) (hf : Function.Injective f) (S : Finset X) : (B f S).card ≤ S.card :=
    card_le_card_of_injOn f (fun i hi => (mem_filter.mp hi).2) hf.injOn
  have sub : univ ⊆ B f₁ S₁ ∪ B f₂ S₂ ∪ B f₃ S₃ ∪ B f₄ S₄ := by
    intro t _
    simp only [mem_union, B, mem_filter, mem_univ, true_and]
    rcases cover t with h | h | h | h <;> tauto
  have hs := card_le_card sub
  rw [card_univ] at hs
  exact hs.trans (((card_union_le ..).trans (Nat.add_le_add_right ((card_union_le ..).trans
    (Nat.add_le_add_right (card_union_le ..) _)) _)).trans
    (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (cap _ h₁ _) (cap _ h₂ _)) (cap _ h₃ _)) (cap _ h₄ _)))

private lemma template_obstruction {V T : Type} [Fintype V] [Fintype T] [DecidableEq V]
    (x y z w : T → V)
    (h₁ : Function.Injective (fun t => (y t,z t,w t)))
    (h₂ : Function.Injective (fun t => (x t,z t,w t)))
    (h₃ : Function.Injective (fun t => (x t,y t,w t)))
    (h₄ : Function.Injective (fun t => (x t,y t,z t)))
    (E₁ E₂ E₃ E₄ : Finset (V × V × V))
    (each : ∀ t, (y t,z t,w t) ∈ E₁ ∧ (x t,z t,w t) ∈ E₂ ∧
      (x t,y t,w t) ∈ E₃ ∧ (x t,y t,z t) ∈ E₄)
    (ε δ : ℝ)
    (removal : ((univ.filter fun q : V × V × V × V =>
      (q.2.1,q.2.2.1,q.2.2.2) ∈ E₁ ∧ (q.1,q.2.2.1,q.2.2.2) ∈ E₂ ∧
      (q.1,q.2.1,q.2.2.2) ∈ E₃ ∧ (q.1,q.2.1,q.2.2.1) ∈ E₄).card : ℝ)
      ≤ δ*(Fintype.card V : ℝ)^4 →
      ∃ F₁ ⊆ E₁, ∃ F₂ ⊆ E₂, ∃ F₃ ⊆ E₃, ∃ F₄ ⊆ E₄,
      (((E₁ \ F₁).card+(E₂ \ F₂).card+(E₃ \ F₃).card+(E₄ \ F₄).card : ℕ) : ℝ)
        ≤ ε*(Fintype.card V : ℝ)^3 ∧ ∀ i j k l : V, ¬ ((j,k,l) ∈ F₁ ∧
         (i,k,l) ∈ F₂ ∧ (i,j,l) ∈ F₃ ∧ (i,j,k) ∈ F₄))
    (few : (univ.filter fun q : V × V × V × V =>
      (q.2.1,q.2.2.1,q.2.2.2) ∈ E₁ ∧ (q.1,q.2.2.1,q.2.2.2) ∈ E₂ ∧
      (q.1,q.2.1,q.2.2.2) ∈ E₃ ∧ (q.1,q.2.1,q.2.2.1) ∈ E₄).card
      ≤ (Fintype.card V)^3)
    (large : 1 ≤ δ*(Fintype.card V : ℝ)) : (Fintype.card T : ℝ) ≤ ε*(Fintype.card V : ℝ)^3 := by
  classical
  have h := mul_le_mul_of_nonneg_right large (pow_nonneg (Nat.cast_nonneg (Fintype.card V) : (0:ℝ) ≤ _) 3)
  rw [one_mul] at h
  have hr := removal ((by exact_mod_cast few : _ ≤ (Fintype.card V : ℝ)^3).trans
    (h.trans_eq (by ring)))
  obtain ⟨F₁,_,F₂,_,F₃,_,F₄,_,sm,none⟩ := hr
  have cc := deletion_count (fun t => (y t,z t,w t)) (fun t => (x t,z t,w t))
    (fun t => (x t,y t,w t)) (fun t => (x t,y t,z t)) h₁ h₂ h₃ h₄
    (E₁\F₁) (E₂\F₂) (E₃\F₃) (E₄\F₄) (fun t => by
      have hn := none (x t) (y t) (z t) (w t)
      obtain ⟨h1,h2,h3,h4⟩ := each t
      simp only [mem_sdiff,h1,h2,h3,h4,true_and]
      tauto)
  exact (by exact_mod_cast cc : (Fintype.card T : ℝ) ≤ _).trans sm

private def vertexSet (A : Finset ℤ) := A ∪ (-(6 • A)) ∪ (4 • A)

private lemma mem_six {A : Finset ℤ} {a b c : ℤ} (ha : a∈A) (hb : b∈A) (hc : c∈A) :
    -(a+3*b+2*c) ∈ vertexSet A := by
  apply mem_union_left
  apply mem_union_right
  apply Finset.mem_neg.mpr
  refine ⟨_,?_,rfl⟩
  have h₁ : 3 • b ∈ 3 • A := Finset.nsmul_mem_nsmul hb
  have h₂ : 2 • c ∈ 2 • A := Finset.nsmul_mem_nsmul hc
  have h := Finset.add_mem_add (Finset.add_mem_add ha h₁) h₂
  rw [show (6:ℕ) • A = A + 3 • A + 2 • A by abel]
  simpa only [nsmul_eq_mul, Nat.cast_ofNat] using h

private lemma mem_four {A : Finset ℤ} {a b c : ℤ} (ha : a∈A) (hb : b∈A) (hc : c∈A) :
    a+2*b+c ∈ vertexSet A := by
  apply mem_union_right
  have h : 2 • b ∈ 2 • A := Finset.nsmul_mem_nsmul hb
  have he := Finset.add_mem_add (Finset.add_mem_add ha h) hc
  rw [show (4:ℕ) • A = A + 2 • A + A by abel]
  simpa only [nsmul_eq_mul, Nat.cast_ofNat] using he

private theorem integer_templates (A : Finset ℤ)
    (free : ∀ a d : ℤ, a∈A → a+d∈A → a+2*d∈A → a+3*d∈A → d=0)
    (ε δ : ℝ)
    (removal : ∀ (V : Type) [Fintype V] [DecidableEq V] (E₁ E₂ E₃ E₄ : Finset (V × V × V)),
      ((univ.filter fun q : V × V × V × V =>
        (q.2.1,q.2.2.1,q.2.2.2) ∈ E₁ ∧ (q.1,q.2.2.1,q.2.2.2) ∈ E₂ ∧
        (q.1,q.2.1,q.2.2.2) ∈ E₃ ∧ (q.1,q.2.1,q.2.2.1) ∈ E₄).card : ℝ)
        ≤ δ*(Fintype.card V : ℝ)^4 →
        ∃ F₁ ⊆ E₁, ∃ F₂ ⊆ E₂, ∃ F₃ ⊆ E₃, ∃ F₄ ⊆ E₄,
        (((E₁ \ F₁).card+(E₂ \ F₂).card+(E₃ \ F₃).card+(E₄ \ F₄).card : ℕ) : ℝ)
          ≤ ε*(Fintype.card V : ℝ)^3 ∧ ∀ i j k l : V, ¬ ((j,k,l) ∈ F₁ ∧
           (i,k,l) ∈ F₂ ∧ (i,j,l) ∈ F₃ ∧ (i,j,k) ∈ F₄))
    (large : 1 ≤ δ*((vertexSet A).card : ℝ)) :
    (A.card : ℝ)^3 ≤ ε*((vertexSet A).card : ℝ)^3 := by
  classical
  let V := ↥(vertexSet A)
  let T := ↥A × ↥A × ↥A
  let x (t:T) : V := ⟨t.2.1, mem_union_left _ (mem_union_left _ t.2.1.2)⟩
  let y (t:T) : V := ⟨t.2.2, mem_union_left _ (mem_union_left _ t.2.2.2)⟩
  let z (t:T) : V := ⟨-((t.1:ℤ)+3*(t.2.1:ℤ)+2*(t.2.2:ℤ)), mem_six t.1.2 t.2.1.2 t.2.2.2⟩
  let w (t:T) : V := ⟨(t.1:ℤ)+2*(t.2.1:ℤ)+(t.2.2:ℤ), mem_four t.1.2 t.2.1.2 t.2.2.2⟩
  let E₁ := univ.filter (fun q : V×V×V => (q.1:ℤ)+2*(q.2.1:ℤ)+3*(q.2.2:ℤ)∈A)
  let E₂ := univ.filter (fun q : V×V×V => -(q.1:ℤ)+(q.2.1:ℤ)+2*(q.2.2:ℤ)∈A)
  let E₃ := univ.filter (fun q : V×V×V => -2*(q.1:ℤ)-(q.2.1:ℤ)+(q.2.2:ℤ)∈A)
  let E₄ := univ.filter (fun q : V×V×V => -3*(q.1:ℤ)-2*(q.2.1:ℤ)-(q.2.2:ℤ)∈A)
  have inj₁ : Function.Injective (fun t:T => (y t,z t,w t)) := by
    rintro ⟨⟨a,ha⟩,⟨b,hb⟩,⟨c,hc⟩⟩ ⟨⟨d,hd⟩,⟨e,he⟩,⟨f,hf⟩⟩ eq
    simp only [Prod.mk.injEq] at eq
    obtain ⟨e₁,e₂,e₃⟩ := eq
    have v₁ := congrArg (fun v : V => (v:ℤ)) e₁
    have v₂ := congrArg (fun v : V => (v:ℤ)) e₂
    have v₃ := congrArg (fun v : V => (v:ℤ)) e₃
    dsimp [x,y,z,w] at v₁ v₂ v₃
    obtain rfl : a=d := by omega
    obtain rfl : b=e := by omega
    obtain rfl : c=f := by omega
    rfl
  have inj₂ : Function.Injective (fun t:T => (x t,z t,w t)) := by
    rintro ⟨⟨a,ha⟩,⟨b,hb⟩,⟨c,hc⟩⟩ ⟨⟨d,hd⟩,⟨e,he⟩,⟨f,hf⟩⟩ eq
    simp only [Prod.mk.injEq] at eq
    obtain ⟨e₁,e₂,e₃⟩ := eq
    have v₁ := congrArg (fun v : V => (v:ℤ)) e₁
    have v₂ := congrArg (fun v : V => (v:ℤ)) e₂
    have v₃ := congrArg (fun v : V => (v:ℤ)) e₃
    dsimp [x,y,z,w] at v₁ v₂ v₃
    obtain rfl : a=d := by omega
    obtain rfl : b=e := by omega
    obtain rfl : c=f := by omega
    rfl
  have inj₃ : Function.Injective (fun t:T => (x t,y t,w t)) := by
    rintro ⟨⟨a,ha⟩,⟨b,hb⟩,⟨c,hc⟩⟩ ⟨⟨d,hd⟩,⟨e,he⟩,⟨f,hf⟩⟩ eq
    simp only [Prod.mk.injEq] at eq
    obtain ⟨e₁,e₂,e₃⟩ := eq
    have v₁ := congrArg (fun v : V => (v:ℤ)) e₁
    have v₂ := congrArg (fun v : V => (v:ℤ)) e₂
    have v₃ := congrArg (fun v : V => (v:ℤ)) e₃
    dsimp [x,y,z,w] at v₁ v₂ v₃
    obtain rfl : a=d := by omega
    obtain rfl : b=e := by omega
    obtain rfl : c=f := by omega
    rfl
  have inj₄ : Function.Injective (fun t:T => (x t,y t,z t)) := by
    rintro ⟨⟨a,ha⟩,⟨b,hb⟩,⟨c,hc⟩⟩ ⟨⟨d,hd⟩,⟨e,he⟩,⟨f,hf⟩⟩ eq
    simp only [Prod.mk.injEq] at eq
    obtain ⟨e₁,e₂,e₃⟩ := eq
    have v₁ := congrArg (fun v : V => (v:ℤ)) e₁
    have v₂ := congrArg (fun v : V => (v:ℤ)) e₂
    have v₃ := congrArg (fun v : V => (v:ℤ)) e₃
    dsimp [x,y,z,w] at v₁ v₂ v₃
    obtain rfl : a=d := by omega
    obtain rfl : b=e := by omega
    obtain rfl : c=f := by omega
    rfl
  have each (t:T) : (y t,z t,w t)∈E₁ ∧ (x t,z t,w t)∈E₂ ∧
      (x t,y t,w t)∈E₃ ∧ (x t,y t,z t)∈E₄ := by
    simp only [E₁,E₂,E₃,E₄,mem_filter,mem_univ,true_and,x,y,z,w]
    refine ⟨?_,?_,?_,?_⟩ <;> convert t.1.2 using 1 <;> ring
  let S := univ.filter fun q : V×V×V×V => (q.2.1,q.2.2.1,q.2.2.2)∈E₁ ∧
    (q.1,q.2.2.1,q.2.2.2)∈E₂ ∧ (q.1,q.2.1,q.2.2.2)∈E₃ ∧ (q.1,q.2.1,q.2.2.1)∈E₄
  have zero {i j k l : V} (good : (i,j,k,l)∈S) : (i:ℤ)+j+k+l=0 := by
    simp only [S,E₁,E₂,E₃,E₄,mem_filter,mem_univ,true_and] at good
    obtain ⟨h₁,h₂,h₃,h₄⟩ := good
    have zz := free ((j:ℤ)+2*k+3*l) (-((i:ℤ)+j+k+l)) h₁
      (by convert h₂ using 1; ring) (by convert h₃ using 1; ring)
      (by convert h₄ using 1; ring)
    omega
  have few : S.card ≤ (Fintype.card V)^3 := by
    have le : S.card ≤ (univ : Finset (V×V×V)).card := by
      apply card_le_card_of_injOn (fun q => (q.1,q.2.1,q.2.2.1)) (fun _ _ => mem_univ _)
      rintro ⟨a,b,c,d⟩ hd ⟨e,f,g,h⟩ hh he
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl,rfl,rfl⟩ := he
      have eq := zero hd; have eq' := zero hh
      have e : (d:ℤ) = h := by omega
      simp [Subtype.ext e]
    simpa [pow_succ,mul_assoc] using le
  have large' : 1 ≤ δ*(Fintype.card V : ℝ) := by simpa [V] using large
  have result := template_obstruction x y z w inj₁ inj₂ inj₃ inj₄
    E₁ E₂ E₃ E₄ each ε δ (removal V E₁ E₂ E₃ E₄) few large'
  simpa [V,T,pow_succ,mul_assoc] using result

/-- A fixed doubling bound forces a four-progression in every sufficiently
large set of integers. The supplied bound is the cardinality estimate for the
ambient sumsets containing all four vertex coordinates. -/
theorem of_doubling (C : ℕ) (hC : 0<C)
    (bound : ∀ A : Finset ℤ, 0<A.card → (A+A).card ≤ 4*A.card →
      (A ∪ (-(6 • A)) ∪ (4 • A)).card ≤ C*A.card) :
    ∃ M : ℕ, ∀ A : Finset ℤ, (A+A).card ≤ 4*A.card →
      (∀ a d : ℤ, a∈A → a+d∈A → a+2*d∈A → a+3*d∈A → d=0) → A.card ≤ M := by
  classical
  let ε : ℝ := 1/(2*(C:ℝ)^3)
  have hC' : 0 < (C : ℝ) := by exact_mod_cast hC
  obtain ⟨δ,hδ,hrem⟩ := OMA.Tetra.tetra_removal ε (by dsimp [ε]; positivity)
  obtain ⟨M,hM⟩ := exists_nat_ge (1/δ)
  refine ⟨M,?_⟩
  intro A hsum hfree
  by_contra! tooLarge
  have hA : 0 < A.card := by omega
  have av : A ⊆ vertexSet A := (Finset.subset_union_left (s₂ := -(6 • A))).trans Finset.subset_union_left
  have hV : 1 / δ ≤ ((vertexSet A).card : ℝ) :=
    hM.trans (by exact_mod_cast (tooLarge.le.trans (card_le_card av)))
  have big : 1 ≤ δ*((vertexSet A).card : ℝ) := by
    simpa [mul_comm] using (div_le_iff₀ hδ).mp hV
  have res := integer_templates A hfree ε δ hrem big
  have cap : ((vertexSet A).card : ℝ) ≤ (C:ℝ)*A.card := by exact_mod_cast bound A hA hsum
  have top := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) cap 3)
    (show 0 ≤ ε by dsimp [ε]; positivity)
  have half : ε*((C:ℝ)*A.card)^3 = (A.card:ℝ)^3/2 := by
    dsimp [ε]; field_simp
  rw [half] at top
  have pos : 0 < (A.card:ℝ)^3 := by exact_mod_cast Nat.pow_pos hA
  linarith

end BoundedFourAP
end

section
/-! Transfer a four-term progression obstruction from the naturals to the integers. -/
open Finset
open scoped Pointwise
namespace BoundedFourAP

private theorem nat_no_four {A : Finset ℕ} (free : (A : Set ℕ).IsAPOfLengthFree 4)
    {a d : ℕ} (hd : 0<d) (m0 : a ∈ A) (m1 : a+d ∈ A) (m2 : a+2*d ∈ A)
    (m3 : a+3*d ∈ A) : False := by
  let f (i : ℕ) := a+i*d
  let T := (Finset.range 4).image f
  have hinj : Function.Injective f :=
    fun _ _ h => Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel h)
  have ht : ∀ j < 4, f j ∈ A := by
    intro j hj
    interval_cases j <;> simpa [f] using ‹_›
  have hsub : (T : Set ℕ) ⊆ A := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
    exact ht i (Finset.mem_range.mp hi)
  have hc : T.card = 4 := by simp [T,Finset.card_image_of_injective _ hinj]
  apply (show ¬ ((4 : ℕ∞) ≤ 1) by decide)
  apply free T hsub
  refine ⟨a,d,by simp [hc],?_⟩
  ext x
  simp [T,f]

theorem signed_free {A : Finset ℕ} (free : (A : Set ℕ).IsAPOfLengthFree 4)
    (a d : ℤ) (h0 : a ∈ A.image (Nat.cast : ℕ → ℤ))
    (h1 : a+d ∈ A.image (Nat.cast : ℕ → ℤ))
    (h2 : a+2*d ∈ A.image (Nat.cast : ℕ → ℤ))
    (h3 : a+3*d ∈ A.image (Nat.cast : ℕ → ℤ)) : d=0 := by
  obtain ⟨x,hx,ex⟩ := mem_image.mp h0
  obtain ⟨y,hy,ey⟩ := mem_image.mp h1
  obtain ⟨z,hz,ez⟩ := mem_image.mp h2
  obtain ⟨w,hw,ew⟩ := mem_image.mp h3
  by_contra hd
  rcases lt_or_gt_of_ne hd with neg | pos
  · let D := z-w
    apply nat_no_four free (a:=w) (d:=D) (by dsimp [D]; omega) hw
    · rwa [show w+D=z by dsimp [D]; omega]
    · rwa [show w+2*D=y by dsimp [D]; omega]
    · rwa [show w+3*D=x by dsimp [D]; omega]
  · let D := y-x
    apply nat_no_four free (a:=x) (d:=D) (by dsimp [D]; omega) hx
    · rwa [show x+D=y by dsimp [D]; omega]
    · rwa [show x+2*D=z by dsimp [D]; omega]
    · rwa [show x+3*D=w by dsimp [D]; omega]

theorem cast_size (A : Finset ℕ) :
    (A.image (Nat.cast : ℕ → ℤ)).card = A.card :=
  card_image_of_injective _ Nat.cast_injective

theorem cast_double_size (A : Finset ℕ) :
   (A.image (Nat.cast : ℕ → ℤ) + A.image (Nat.cast : ℕ → ℤ)).card =
   ((A ×ˢ A).image (fun t => t.1+t.2)).card := by
  have h : A.image (Nat.cast : ℕ → ℤ) + A.image (Nat.cast : ℕ → ℤ) =
      (A+A).image (Nat.cast : ℕ → ℤ) := (Finset.image_add (s:=A) (t:=A) (Nat.castRingHom ℤ)).symm
  rw [h, cast_size]
  congr 1

end BoundedFourAP
end

section
/-! A uniform finite bound yields the model in the registered bounded-doubling branch. -/
open scoped Pointwise
namespace BoundedFourAP

theorem model_of_bound (h : ∃ M : ℕ, ∀ A : Finset ℤ, (A+A).card ≤ 4*A.card →
    (∀ a d : ℤ, a∈A → a+d∈A → a+2*d∈A → a+3*d∈A → d=0) → A.card ≤ M) :
    OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H1_R2.H1 := by
  classical
  obtain ⟨M,bound⟩ := h
  refine ⟨M^3,?_⟩
  intro N A hN _ hfree _ _ _ hsmall _ hdbl
  have hsize : A.card ≤ M := by
    have q := bound (A.image (Nat.cast : ℕ → ℤ)) (by
      simpa only [cast_size,cast_double_size] using hdbl) (signed_free hfree)
    simpa only [cast_size] using q
  obtain ⟨a,ha⟩ : A.Nonempty := by
    apply Finset.card_pos.mp
    by_contra! hz
    simp [Nat.eq_zero_of_le_zero hz] at hsmall
  refine ⟨{a},Finset.singleton_subset_iff.mpr ha,Finset.singleton_nonempty a,0,
    (fun _ _ => (0:ℤ)),∅,?_,?_,?_⟩
  · simp
  · intro _ _ _ _ _ _ hbad
    exact (hbad (by simp)).elim
  · simp only [Finset.image_singleton, Finset.card_singleton, one_pow, mul_one,
      Finset.card_empty, add_zero]
    exact (Nat.pow_le_pow_left hsize 3).trans (Nat.le_mul_of_pos_right _ hN)
end BoundedFourAP
end

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H1_R2.H1 := by
  apply BoundedFourAP.model_of_bound
  exact BoundedFourAP.of_doubling (1+4^6+4^4) (by decide)
    (fun A hA hsum => BoundedFourAP.vertex_bound 4 A hA hsum)
