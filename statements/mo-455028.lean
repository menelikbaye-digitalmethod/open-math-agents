import Mathlib

/-! # Finite (schema) axiomatizability of representable cylindric algebras
Source: https://mathoverflow.net/questions/455028

The argument is metatheoretic, parametrized by the carriers `Alg d` of
candidate algebras, their representability predicate, and the schema syntax
and semantics. `instances d s` gives the sentences obtained by legal
substitutions into schema `s` at dimension `d` (possibly none). Thus fixing
the dimension restricts the permitted instances, not the number of templates.
The fixed-dimension nonaxiomatizability theorem is a premise, not reproved.
-/
namespace OMA.S_mo_455028

universe u v w z

def DefinesAt {A : Type u} {S : Type v} {F : Type w}
    (instances : S → Set F) (models : A → F → Prop) (K : A → Prop)
    (book : List S) : Prop :=
  ∀ a, K a ↔ ∀ s ∈ book, ∀ φ ∈ instances s, models a φ

theorem main :
    ∀ (Alg : Ordinal.{z} → Type u) (Representable : ∀ d, Alg d → Prop)
      (Schema : Type v) (Sentence : Ordinal.{z} → Type w)
      (instances : ∀ d, Schema → Set (Sentence d))
      (models : ∀ d, Alg d → Sentence d → Prop),
    (∀ d > (2 : Ordinal.{z}), ¬ ∃ book, DefinesAt (instances d) (models d) (Representable d) book) →
    ¬ ∃ book, ∀ d, DefinesAt (instances d) (models d) (Representable d) book := by
  sorry

end OMA.S_mo_455028
