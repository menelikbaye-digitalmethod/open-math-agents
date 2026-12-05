import Mathlib

/-!
# Calculate the ↓, ↓↑ and ↑↓ cofinalities of the poset of nontrivial finitary partitions of ω

Source: https://mathoverflow.net/questions/352976
Credit: @lucataco

For a poset `P` the question defines the ↓-cofinality
`↓(P) = min {|C| : C ⊆ P ∧ ↓C = P}`, where `↓C` is the set of all points lying below some
element of `C`. A partition of `ω` is a cover of `ω` by pairwise disjoint sets; it is
*finitary* if the cardinalities of its cells are bounded by some finite number, and
*nontrivial* if only finitely many of its cells are singletons. The poset `𝔓` of nontrivial
finitary partitions of `ω` carries the refinement order: `𝒫₁ ≤ 𝒫₂` if each cell of `𝒫₁` is
contained in some cell of `𝒫₂`. Problem 1 of the question asks: calculate the ↓-cofinality
`↓(𝔓)`; in particular, is `↓(𝔓) = 𝔠`?

Status on the page: answered by the asker, Taras Banakh (answer 354120), who states
`↓(𝔓) = ↑(𝔓) = 𝔠` (citing Theorem 7.1 of his preprint) and gives only bounds for the
two-arrow cofinalities.

`main` states `↓(𝔓) = 𝔠`. Encoding: a partition of `ω = ℕ` is a `Setoid ℕ` (its cells are
the equivalence classes); `IsFinitary` says some `N : ℕ` bounds the size (`encard`) of every
class; `IsNontrivial` says the set of points whose class is a singleton is finite, which is
the same as finitely many one-point cells; `Refines P Q` says every `P`-class lies inside a
`Q`-class (inclusion of the relations); `downCof` is the least cardinal `#C` of a set
`C ⊆ 𝔓` such that every member of `𝔓` refines some member of `C`, i.e. `↓C = 𝔓`.
Not stated here: Problem 2 (the ↓↑ and ↑↓ cofinalities, which the page leaves open) and the
facts the asker lists as known (the ↑-cofinality and the three-arrow cofinalities).
The proof file proves `main`: `𝔓` has at most `𝔠` elements, and `𝔠` many partitions into
cells of size two or three, any two of which have no common finitary coarsening, show that
every cofinal family has size at least `𝔠`.
-/

namespace OMA.S_mo_352976

/-- The cells (equivalence classes) of `P` have uniformly bounded finite size. -/
def IsFinitary (P : Setoid ℕ) : Prop :=
  ∃ N : ℕ, ∀ x : ℕ, {y : ℕ | P y x}.encard ≤ N

/-- Only finitely many points lie in one-point cells of `P`. -/
def IsNontrivial (P : Setoid ℕ) : Prop :=
  {x : ℕ | ∀ y : ℕ, P y x → y = x}.Finite

/-- The poset `𝔓` of nontrivial finitary partitions of `ω`. -/
def NFP : Set (Setoid ℕ) := {P | IsFinitary P ∧ IsNontrivial P}

/-- Refinement: each cell of `P` is contained in a cell of `Q`. -/
def Refines (P Q : Setoid ℕ) : Prop := ∀ x y : ℕ, P x y → Q x y

/-- The ↓-cofinality of `𝔓`: the least size of a family `C ⊆ 𝔓` with `↓C = 𝔓`. -/
noncomputable def downCof : Cardinal :=
  sInf {κ : Cardinal | ∃ C : Set (Setoid ℕ), C ⊆ NFP ∧
    (∀ P ∈ NFP, ∃ Q ∈ C, Refines P Q) ∧ Cardinal.mk C = κ}

theorem main : downCof = Cardinal.continuum := by
  sorry

end OMA.S_mo_352976
