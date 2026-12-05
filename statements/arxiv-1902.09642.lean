import Mathlib

/-!
# Closedness of the Julia-set symmetry group

Gustavo Rodrigues Ferreira, *Symmetries for Julia Sets of Rational Maps*, Lemma 2.1.
https://arxiv.org/abs/1902.09642

The Riemann sphere is the one-point compactification of the complex plane. The Julia set
is the complement of the open locus of local equicontinuity of the iterates, the normal
family criterion on the sphere. The holomorphic isometries are represented by their
special unitary Möbius transformations, with the topology of pointwise convergence of
the maps and their inverses. The isometries that carry the Julia set onto itself form a closed set.
-/

namespace OMA.S_arxiv_1902_09642

open scoped Classical

abbrev Sphere := OnePoint ℂ

def IsRationalMap (R : Sphere → Sphere) : Prop :=
  Continuous R ∧ ∃ p q : Polynomial ℂ, q ≠ 0 ∧ IsCoprime p q ∧
    ∀ z : ℂ, R (z : Sphere) =
      if q.eval z = 0 then OnePoint.infty else ((p.eval z / q.eval z : ℂ) : Sphere)

noncomputable def julia (R : Sphere → Sphere) : Set Sphere :=
  letI : UniformSpace Sphere := uniformSpaceOfCompactR1
  {z | ∃ U : Set Sphere, IsOpen U ∧ z ∈ U ∧
    EquicontinuousOn (fun n : ℕ => R^[n]) U}ᶜ

def RotationMatrix := {g : Matrix.GeneralLinearGroup (Fin 2) ℂ // ∃ a b : ℂ,
  Complex.normSq a + Complex.normSq b = 1 ∧
  g.val = !![a, -star b; b, star a]}

noncomputable def evaluation (g : RotationMatrix) : (Sphere → Sphere) × (Sphere → Sphere) :=
  (fun z => g.val • z, fun z => g.val⁻¹ • z)

abbrev Rotation := ↥(Set.range evaluation)

def symmetries (R : Sphere → Sphere) : Set Rotation :=
  {g | g.val.1 '' julia R = julia R}

theorem main : ∀ (R : Sphere → Sphere), IsRationalMap R → IsClosed (symmetries R) := by
  sorry

end OMA.S_arxiv_1902_09642
