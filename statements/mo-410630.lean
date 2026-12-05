import Mathlib

/-!
# Clifford Algebra: axiomatic definition by Hestenes

Source: https://mathoverflow.net/questions/410630 (Moritz Raguschat, 12 December 2021).
Formalization: AI-generated with claude-code (claude-opus-5-5), submitted by @FarzanAhmedHossain

The question (quoted from the source, abridged):

> The/a (?) Clifford Algebra `G` is a set of so-called 'multi-vectors' that is closed under an
> addition and multiplication operation which fulfill these axioms:
> A1. Addition is commutative. A2. Addition and multiplication are associative.
> A3. Multiplication is distributive with respect to addition.
> A4. There exist unique additive and multiplicative identity elements 0 and 1.
> A5. Every element has a unique additive inverse.
> A6. Every `A ∈ G` can be written as a sum of parts of different 'grades':
> `A = ∑_{r=0}^{∞} ⟨A⟩_r`, where `⟨A⟩_r` is the grade-r part of `A`, such that:
> A6.1 `⟨A+B⟩_r = ⟨A⟩_r + ⟨B⟩_r`;
> A6.2 `⟨λA⟩_r = λ⟨A⟩_r = ⟨A⟩_r λ` for `λ = ⟨λ⟩_0 ∈ G`. [...]
> This leaves me with questions such as:
> Can we really conclude from these axioms that `G` is a vector space, without presupposing the
> field over which this is a vector space?
> Can we conclude that the decomposition `A = ∑ ⟨A⟩_r` is unique? Or is this assumed and not
> stated?
> Can we conclude that 6.2 holds only for all `λ ∈ G^0`? Is it not possible that the same could
> hold for all `λ ∈ G^r` for some other grade `r`, making the choice of 'scalars' ambiguous?
> Can we conclude that `1 ∈ G^0`?

Model and reading choices (for the reviewer):

* A1-A5 are exactly the ring axioms: `G : Type` with `[Ring G]`.
* The grade projections are `g : ℕ → G →+ G` (`g r A` is `⟨A⟩_r`); being additive maps, A6.1
  is built in. `G^r` is `Set.range (g r)` (`Grade G g r`).
* Hestenes' infinite sum `∑_{r=0}^{∞}` is read as a finite sum: every `A` has finite support
  (`g r A = 0` for all `r ≥ N`, some `N`), and `A = ∑_{r<N} g r A` for every such `N`.
* A6.2 is read as: for every `λ` with `g 0 λ = λ`, for all `A` and `r`,
  `g r (λ * A) = λ * g r A` and `λ * g r A = g r A * λ`.
* The later axiom `G^0 = ℝ` (and the axioms on vectors and blades) is excluded, as the asker
  requests: the questions concern what follows from A1-A6 alone.
* Question 1 (vector space over which field) is left informal and not formalized.
* Question 2 (uniqueness) is `Unique`: any decomposition `A = ∑_{r<N} B r` with `B r ∈ G^r`
  has `B r = g r A` for all `r < N`.
* Question 4 is `(1 : G) ∈ G^0`; question 3 is `Q3`: for `r ≠ 0`, every `λ ∈ G^r` satisfying the
  A6.2 identities is `0`. The self-answer on MathOverflow claims both of these, assuming
  uniqueness; so these two are stated under the hypothesis `Unique`.
* `main` is the disjunction of the three questions: a disproof refutes all three.
-/

namespace OMA.S_mo_410630

/-- `G^r`, the set of `r`-vectors: the image of the grade-`r` projection. -/
def Grade (G : Type) [Ring G] (g : ℕ → G →+ G) (r : ℕ) : Set G := Set.range (g r)

/-- Axiom A6 (with A6.1 built into `G →+ G`): finite support, decomposition into grade parts
(the infinite sum read as a finite sum), and A6.2. -/
def A6 (G : Type) [Ring G] (g : ℕ → G →+ G) : Prop :=
  (∀ A : G, ∃ N : ℕ, ∀ r ≥ N, g r A = 0) ∧
  (∀ (A : G) (N : ℕ), (∀ r ≥ N, g r A = 0) → A = ∑ r ∈ Finset.range N, g r A) ∧
  (∀ lam : G, g 0 lam = lam → ∀ (A : G) (r : ℕ),
    g r (lam * A) = lam * g r A ∧ lam * g r A = g r A * lam)

/-- Question 2: the decomposition into grade parts is unique. -/
def Unique (G : Type) [Ring G] (g : ℕ → G →+ G) : Prop :=
  ∀ (A : G) (N : ℕ) (B : ℕ → G), (∀ r, B r ∈ Grade G g r) →
    A = ∑ r ∈ Finset.range N, B r → ∀ r < N, B r = g r A

/-- Question 3: no nonzero element of a grade `r ≠ 0` satisfies the A6.2 identities, so the
'scalars' are unambiguous. -/
def Q3 (G : Type) [Ring G] (g : ℕ → G →+ G) : Prop :=
  ∀ r : ℕ, r ≠ 0 → ∀ lam ∈ Grade G g r,
    (∀ (A : G) (s : ℕ), g s (lam * A) = lam * g s A ∧ lam * g s A = g s A * lam) → lam = 0

/-- The asker's questions 2, 4 and 3: does A6 force uniqueness; does A6 with uniqueness force
`1 ∈ G^0`; does A6 with uniqueness force the scalars to be unambiguous. -/
theorem main :
    (∀ (G : Type) [Ring G] (g : ℕ → G →+ G), A6 G g → Unique G g) ∨
    (∀ (G : Type) [Ring G] (g : ℕ → G →+ G), A6 G g → Unique G g → (1 : G) ∈ Grade G g 0) ∨
    (∀ (G : Type) [Ring G] (g : ℕ → G →+ G), A6 G g → Unique G g → Q3 G g) := by
  sorry

end OMA.S_mo_410630
