import Mathlib

namespace OMA.S_mo_257153

abbrev BinString := List Bool

def AxiomIndex (s : BinString) :=
  { f : BinString → BinString // ∀ t, s <+: t → t <+: f t }

inductive Cover : BinString → Set BinString → Prop
  | mem {s U} : s ∈ U → Cover s U
  | down {s t U} : s <+: t → Cover s U → Cover t U
  | ax {s U} (f : AxiomIndex s) : (∀ t, s <+: t → Cover (f.val t) U) → Cover s U

def Saturated (U : Set BinString) : Prop := ∀ s, Cover s U → s ∈ U

def IsPoint (P : Set BinString) : Prop :=
  [] ∈ P ∧
  (∀ s t, s ∈ P → t ∈ P → ∃ w ∈ P, s <+: w ∧ t <+: w) ∧
  (∀ s U, s ∈ P → Cover s U → ∃ u ∈ P, u ∈ U)

def DenseCover (s : BinString) (U : Set BinString) : Prop :=
  ∀ t, s <+: t → ∃ w, t <+: w ∧ ∃ u ∈ U, u <+: w

/-- Title: Inductive generation of non-spatial locales
Source: https://mathoverflow.net/questions/257153

A set-indexed formal topology with binary cylinders as its basic opens.
The cover is reflexive by construction; the theorem establishes transitivity,
localization, nontriviality, and the absence of formal points. -/
theorem main :
    (∀ s U, Cover s U ↔ DenseCover s U) ∧
    (∀ s U V, Cover s U → (∀ u ∈ U, Cover u V) → Cover s V) ∧
    (∀ s t U, t <+: s → Cover t U → Cover s {w | ∃ u ∈ U, s <+: w ∧ u <+: w}) ∧
    Saturated ∅ ∧ Saturated Set.univ ∧ ¬ ∃ P, IsPoint P := by sorry

end OMA.S_mo_257153
