import Mathlib

/-! # Symplectic form on Ω⁰(X, End(E))
Source: https://mathoverflow.net/questions/380535 -/

namespace OMA.S_mo_380535

/-- The space of degree-zero endomorphism-valued forms for the trivial
holomorphic complex line over the one-point Kähler manifold. Over a point,
every section of the endomorphism bundle is smooth and holomorphic. -/
abbrev PointSections := Unit → Module.End ℂ ℂ

/-- There is no complex-bilinear symplectic form even in this case. Thus the
complex-bilinear Atiyah–Bott form cannot have an extension assigning a
symplectic form to every degree, including degree zero, for all bundles. -/
theorem main : ¬ ∃ B : LinearMap.BilinForm ℂ PointSections,
    B.IsAlt ∧ B.Nondegenerate := by sorry

end OMA.S_mo_380535
