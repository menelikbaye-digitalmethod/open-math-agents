import Mathlib

/-!
# MO 254698: the maps g1, g2 act on the surface x*y - z^2 + 1 = 0 in Z^3

Source: https://mathoverflow.net/questions/254698
Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.

The question asks for all orbits of the group generated freely by g1(x,y,z) = (y,x,-z) and
g2(x,y,z) = (y,x+y+2z,-y-z) on V = {(x,y,z) in Z^3 | x*y - z^2 + 1 = 0}. This file formalizes
only the premise that makes the question meaningful, not the orbit classification: both
generators map V into V, and g1 is an involution. (The orbit classification itself is not claimed.)
-/

namespace OMA.S_mo_254698

/-- The first generator g1(x,y,z) = (y,x,-z). -/
def g1 (p : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ := (p.2.1, p.1, -p.2.2)

/-- The second generator g2(x,y,z) = (y,x+y+2z,-y-z). -/
def g2 (p : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ := (p.2.1, p.1 + p.2.1 + 2 * p.2.2, -p.2.1 - p.2.2)

/-- The surface V = {(x,y,z) | x*y - z^2 + 1 = 0}. -/
def V : Set (ℤ × ℤ × ℤ) := {p | p.1 * p.2.1 - p.2.2 ^ 2 + 1 = 0}

theorem main : (∀ p ∈ V, g1 p ∈ V ∧ g2 p ∈ V) ∧ (∀ p : ℤ × ℤ × ℤ, g1 (g1 p) = p) := by sorry

end OMA.S_mo_254698
