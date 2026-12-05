import Mathlib

/-!
# A six-vertex diagonal projection of the cube

Source: https://mathoverflow.net/questions/137884
Formalization: AI-generated with Codex (model gpt-6.2), submitted by @Genbox.

This checks the diagonal viewing direction for the cube example.
The coordinates (x-z,y-z) identify projection along the body
diagonal. Its corner images consist of six exposed vertices plus
the origin, which is the midpoint of two opposite vertices.
-/

namespace OMA.S_mo_137884

abbrev Point := ℤ × ℤ
abbrev Corner := Fin 2 × Fin 2 × Fin 2

def project (p : Corner) : Point :=
  ((p.1.val:ℤ)-p.2.2.val, (p.2.1.val:ℤ)-p.2.2.val)

def candidates : Finset Point :=
  {(1,0),(0,1),(1,1),(-1,0),(0,-1),(-1,-1)}

def images : Finset Point := Finset.univ.image project

def supports (u v : Point) : ℤ := u.1*v.1+u.2*v.2

def weights : Finset Point :=
  ({-2,-1,0,1,2} : Finset ℤ) ×ˢ ({-2,-1,0,1,2} : Finset ℤ)

theorem main :
    images = insert (0,0) candidates ∧ candidates.card = 6 ∧
    (∀ v ∈ candidates, ∃ u ∈ weights, ∀ p ∈ images,
      p ≠ v → supports u p < supports u v) ∧
    (1,0) ∈ candidates ∧ (-1,0) ∈ candidates := by
  sorry

end OMA.S_mo_137884