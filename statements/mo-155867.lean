import Mathlib
/-! # Characterizing the norms on ℝ³ coming from Platonic solids
https://mathoverflow.net/questions/155867

Use the standard face-normal descriptions (inradius fixed by the common right hand side). In order the balls are the cube, octahedron, dodecahedron and icosahedron. -/
namespace OMA.S_mo_155867
noncomputable section
abbrev E := EuclideanSpace ℝ (Fin 3)
def phi : ℝ := (1 + Real.sqrt 5)/2
def v (a b c : ℝ) : E := WithLp.toLp 2 ![a,b,c]
def cyclic (a b c : ℝ) : List E := [v a b c, v c a b, v b c a]
def corners : List E := [v 1 1 1,v 1 1 (-1),v 1 (-1) 1,v 1 (-1) (-1)]
/-- One normal per antipodal face pair, all at the same distance from zero. -/
def normals : Fin 4 → List E
| 0 => cyclic 1 0 0
| 1 => corners
| 2 => cyclic 0 1 phi ++ cyclic 0 1 (-phi)
| 3 => corners ++ cyclic 0 phi⁻¹ phi ++ cyclic 0 phi⁻¹ (-phi)
def peak (l : List E) (x : E) : ℝ := (l.map (fun u => |inner ℝ u x|)).foldr max 0
/-- A prescribed norm ball is a rotated dilation of the standard solid iff the norm itself is a scaled maximum of the indicated linear measurements. -/
theorem main : ∀ (p : Seminorm ℝ E) (k : Fin 4) (Q : E ≃ₗᵢ[ℝ] E) (r : ℝ), 0 < r →
  ( (∀ x : E, p x ≤ 1 ↔ ∀ u ∈ normals k, |inner ℝ u (Q x)| ≤ r) ↔
    ∀ x : E, p x = peak (normals k) (Q x) / r) := by sorry
end
end OMA.S_mo_155867
