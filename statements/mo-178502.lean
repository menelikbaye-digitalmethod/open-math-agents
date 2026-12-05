import Mathlib
/-! # Lifting triangles of quasi-functors
https://mathoverflow.net/questions/178502

Walking-arrow case in the Drinfeld morphism category model from the question.
The target is the full one-object dg subcategory of rational complexes on
C = (ℚ → ℚ) in degrees -1 and 0 with zero differential. Thus a chain map
is a pair of scalars, a degree -1 map one scalar and degree -2 vanishes.
Objects of the arrow category are chain endomorphisms of C. A closed square
has two vertex maps and an edge homotopy; mod boundaries its edge homotopy
is taken modulo b ∘ u - v ∘ a for vertex homotopies u,v. -/
namespace OMA.S_mo_178502
abbrev M := ℚ × ℚ
def comp (q p : M) : M := (q.1*p.1,q.2*p.2)
structure Bar (a b : M) where
  s : M
  t : M
  comm : comp b s = comp t a
structure Sq (a b : M) extends Bar a b where
  h : ℚ
variable {a b c : M}
def compBar (q : Bar b c) (p : Bar a b) : Bar a c where
  s := comp q.s p.s
  t := comp q.t p.t
  comm := by
    have H := q.comm
    have J := p.comm
    apply Prod.ext
    · change c.1*(q.s.1*p.s.1) = (q.t.1*p.t.1)*a.1
      have h : c.1*q.s.1=q.t.1*b.1 := congrArg Prod.fst H
      have j : b.1*p.s.1=p.t.1*a.1 := congrArg Prod.fst J
      linear_combination p.s.1*h + q.t.1*j
    · change c.2*(q.s.2*p.s.2) = (q.t.2*p.t.2)*a.2
      have h : c.2*q.s.2=q.t.2*b.2 := congrArg Prod.snd H
      have j : b.2*p.s.2=p.t.2*a.2 := congrArg Prod.snd J
      linear_combination p.s.2*h + q.t.2*j

def compSq (q : Sq b c) (p : Sq a b) : Sq a c :=
  ⟨compBar q.toBar p.toBar, q.h*p.s.2 + q.t.1*p.h⟩
def sameClass (p q : Sq a b) : Prop := p.toBar = q.toBar ∧ ∃ u v : ℚ, p.h-q.h = b.1*u-v*a.2

theorem main : ∀ (a b c : M) (α : Sq a b) (β : Sq a c) (g : Bar b c),
    compBar g α.toBar = β.toBar → ∃ γ : Sq b c, γ.toBar = g ∧ sameClass (compSq γ α) β := by sorry
end OMA.S_mo_178502
