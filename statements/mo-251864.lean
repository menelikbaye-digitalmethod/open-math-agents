import Mathlib

/-! # Two questions on homogeneous domains
https://mathoverflow.net/questions/251864

Counterexample to the proposed implication from (2z) to (3z) in Q2.
-/
namespace OMA.S_mo_251864
open Set
abbrev E := ℂ × ℂ
structure Aut (G : Set E) where
  f : E → E
  g : E → E
  hf : DifferentiableOn ℂ f G
  hg : DifferentiableOn ℂ g G
  mf : MapsTo f G G
  mg : MapsTo g G G
  gf : LeftInvOn g f G
  fg : LeftInvOn f g G

def SymAt (G : Set E) (z : E) : Prop := ∃ a : Aut G,
  (∀ x ∈ G, a.f (a.f x) = x) ∧ a.f z = z ∧
  ∃ U : Set E, IsOpen U ∧ z ∈ U ∧ ∀ x ∈ U ∩ G, a.f x = x → x = z

def ExchangeAt (G : Set E) (z : E) : Prop :=
  ∀ w ∈ G, ∃ a : Aut G, a.f z = w ∧ a.f w = z

theorem main : ∃ G : Set E, IsOpen G ∧ IsConnected G ∧
    (∃ z ∈ G, SymAt G z) ∧ ¬ ∃ z ∈ G, ExchangeAt G z := by sorry
end OMA.S_mo_251864
