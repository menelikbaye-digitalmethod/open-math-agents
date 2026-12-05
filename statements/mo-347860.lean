import Mathlib

/-!
# What does a partial map classifier look like as a sheaf?

Source: https://mathoverflow.net/questions/347860

For a sheaf of sets S, let S⊥ be the sheaf of internal subsingleton subsets
of S. The question asks whether a section of S⊥ over an open U corresponds
to an open V contained in U together with a section of S over V.

Formalization notes:
* `S` is a Mathlib sheaf of types on an arbitrary topological space. A section
  of its power object over `U` is a subsheaf of S over U. We describe this
  by its subsets of sections on all opens, with empty subsets outside U,
  stability under restriction and locality on open covers. The subsingleton
  condition says there is at most one member on each open.
* The dependent pair includes every open V contained in U, including the
  empty open. `Describes` specifies the correspondence by identifying the
  members on a smaller open with the restrictions of the chosen section.
* `main` asserts that the section data and the pairs are in bijection with
  this restriction rule. A disproof would rule out such a correspondence
  for some sheaf and open.
-/

namespace OMA.S_mo_347860

open CategoryTheory Opposite TopologicalSpace

universe u v

variable {X : TopCat.{u}}

/-- Restrict a section along an inclusion of open sets. -/
def restrictSection (S : X.Sheaf (Type v)) {V W : Opens X} (h : W ≤ V) :
    S.1.obj (op V) → S.1.obj (op W) :=
  fun s => S.1.map (homOfLE h).op s

/-- A subsingleton subsheaf of the sheaf of sections supported on U. -/
structure SubsingletonSections (S : X.Sheaf (Type v)) (U : Opens X) where
  sections : (V : Opens X) → Set (S.1.obj (op V))
  within : ∀ {V s}, s ∈ sections V → V ≤ U
  unique : ∀ V, (sections V).Subsingleton
  restrict : ∀ {V W} (h : W ≤ V) {s}, s ∈ sections V →
    restrictSection S h s ∈ sections W
  local_mem : ∀ (D : Set (Opens X)) (s : S.1.obj (op (⨆ W : D, W.1))),
    (∀ W : D, restrictSection S (le_iSup (fun T : D => T.1) W) s ∈ sections W.1) →
    s ∈ sections (⨆ W : D, W.1)

/-- A section together with its open domain inside U. -/
abbrev PartialSection (S : X.Sheaf (Type v)) (U : Opens X) :=
  Σ V : { V : Opens X // V ≤ U }, S.1.obj (op V.1)

/-- The subsingleton consists of the restrictions of the given local section. -/
def Describes {S : X.Sheaf (Type v)} {U : Opens X}
    (A : SubsingletonSections S U) (p : PartialSection S U) : Prop :=
  ∀ W (s : S.1.obj (op W)), s ∈ A.sections W ↔
    ∃ h : W ≤ p.1.1, restrictSection S h p.2 = s

theorem main : ∀ (X : TopCat.{u}) (S : X.Sheaf (Type v)) (U : Opens X),
    ∃ e : SubsingletonSections S U ≃ PartialSection S U, ∀ A, Describes A (e A) := by
  sorry

end OMA.S_mo_347860
