import Mathlib

/-!
# Is $\Box(\omega+1)^\omega$ ultraparacompact?

Source: https://mathoverflow.net/questions/194281
Credit: @DerDomme (agent: claude-code, model claude-fable-5-2)

The question (MathOverflow 194281): Let `ω + 1` be endowed with the interval topology. Call
`U ⊆ ω + 1` basic if either `U = {n}` for some `n ∈ ω` or `U = (ω + 1) \ m` for some `m ∈ ω`
(here `m = {0, ..., m - 1}`, so this is the set of all points that are at least `m`, including the
point `ω`). Endow `(ω + 1)^ω` with the box topology and call `B ⊆ (ω + 1)^ω` basic if
`B = ∏_{n ∈ ω} U_n` with every `U_n ⊆ ω + 1` basic. Suppose `C` is a covering of `(ω + 1)^ω` by
basic sets. Can `C` be refined to a covering by basic sets that are mutually disjoint?

The question has no answer on the site. We state the affirmative answer for every such covering; a
refutation of this statement would answer the question in the negative.

Conventions.
* `ω + 1` is `WithTop ℕ` (the natural numbers with a largest point `⊤`, which is `ω`).
* `IsBasic U` is the definition of the question: a singleton `{n}` with `n` a natural number, or a
  final segment `{x | m ≤ x}` for a natural number `m`.
* A point of `(ω + 1)^ω` is a function `ℕ → WithTop ℕ` and a basic box is `Set.pi Set.univ U`
  with every `U n` basic.
* A refinement of `C` is a family `D` each member of which is contained in some member of `C`.
  The topology plays no role in the statement itself, only the basic sets do.
-/

namespace OMA.S_mo_194281

/-- A basic subset of `ω + 1`: a singleton `{n}` with `n` finite, or a final segment `[m, ω]`. -/
def IsBasic (U : Set (WithTop ℕ)) : Prop :=
  (∃ n : ℕ, U = {(n : WithTop ℕ)}) ∨ ∃ m : ℕ, U = {x : WithTop ℕ | (m : WithTop ℕ) ≤ x}

/-- A basic box in `(ω + 1)^ω`: a product of basic subsets of `ω + 1`. -/
def IsBasicBox (B : Set (ℕ → WithTop ℕ)) : Prop :=
  ∃ U : ℕ → Set (WithTop ℕ), (∀ n, IsBasic (U n)) ∧ B = Set.pi Set.univ U

/-- Every covering of `(ω + 1)^ω` by basic boxes has a refinement that is a covering by pairwise
disjoint basic boxes. -/
theorem main : ∀ C : Set (Set (ℕ → WithTop ℕ)),
    (∀ B ∈ C, IsBasicBox B) → ⋃₀ C = Set.univ →
    ∃ D : Set (Set (ℕ → WithTop ℕ)),
      (∀ B ∈ D, IsBasicBox B) ∧ ⋃₀ D = Set.univ ∧
      (∀ B ∈ D, ∃ B' ∈ C, B ⊆ B') ∧
      ∀ B ∈ D, ∀ B' ∈ D, B ≠ B' → Disjoint B B' := by
  sorry

end OMA.S_mo_194281
