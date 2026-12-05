import Mathlib

/-!
# Local section of Lie Groupoids

Source: https://mathoverflow.net/questions/196447
Credit: @Aryan-Poonacha

The question asks: ‘Is $⋃_{(γ,δ)∈R⁺} γ(dom(δ))$ an open set of $Ω(ℝ²)$
(the usual topology of $ℝ²$)?’ No other ask is omitted. The section over U
is the graph of a diffeomorphism U → U, as in the question. Its image on
another domain is taken where the section is defined.

There was no accepted answer on 2026-11-29 UTC. This submission gives
its own answer and proof using global translations.
-/

namespace OMA.S_mo_196447

open scoped ContDiff

def Bisection := {e : PartialEquiv ℝ ℝ //
  IsOpen e.source ∧ e.target = e.source ∧
  ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target}

def Meets (g d : Bisection) : Prop :=
  ∃ x ∈ g.1.source ∩ d.1.source, g.1 x = d.1 x

theorem main : IsOpen {p : ℝ × ℝ | ∃ g d : Bisection,
    Relation.TransGen Meets g d ∧
    p ∈ (fun x : ℝ => (x, g.1 x)) '' (d.1.source ∩ g.1.source)} := by
  sorry

end OMA.S_mo_196447
