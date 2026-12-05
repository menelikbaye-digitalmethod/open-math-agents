import Mathlib

/-!
# Two simplices covering the unit cube with vertex bound n/2

Sirplentifus, “Simplex cover of an n-cube with non-congruent simplexes”,
MathOverflow 423623 (2022), https://mathoverflow.net/questions/423623 .
For the explicit threshold asked about, two simplices suffice in every
dimension n≥2, with no claim of minimality. They can be congruent: the source
allows this. The explicit vertices consist of a base point and its translates
along the n distinct coordinate axes; the nonzero edge parameter makes each
family a genuine n-simplex. The coordinate absolute-value inequalities below
are exactly the sup-norm bound. This is a covering, not a triangulation.
For the distinct single-simplex homothety question compare M. Nevskii,
*Properties of Axial Diameters of a Simplex*, doi:10.1007/s00454-011-9355-7.
Formalization: AndrewG179. Source licensed CC BY-SA 4.0.
-/
namespace OMA.S_mo_423623

def vertices (n : ℕ) (b s : ℝ) : Option (Fin n) → Fin n → ℝ
  | none => fun _ => b
  | some i => fun j => b + if i = j then s else 0

theorem main : ∀ (n : ℕ), 2 ≤ n →
    let r := (n : ℝ) / 2
    (∀ (v : Option (Fin n)) (j : Fin n),
      |vertices n 0 r v j| ≤ r ∧ |vertices n 1 (-r) v j| ≤ r) ∧
    (∀ x : Fin n → ℝ, (∀ j, x j ∈ Set.Icc (0 : ℝ) 1) →
      x ∈ convexHull ℝ (Set.range (vertices n 0 r)) ∪
          convexHull ℝ (Set.range (vertices n 1 (-r)))) := by sorry

end OMA.S_mo_423623
