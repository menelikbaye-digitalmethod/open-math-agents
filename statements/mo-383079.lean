import Mathlib

/-! # How does the Maslov index of a loop `project' to the rotation number?
https://mathoverflow.net/questions/383079

Standard contact three-space, in the complex frame pairing the symplectization
axis with the Reeb direction and identifying the contact plane by Lagrangian
projection with the complex plane. The tangent frame of the Lagrangian cylinder
then has columns (1,0) and (0,u), with u the projected unit tangent. For an
arc ending at a transverse double point use the positive closing rotation of
the final tangent *line* through an angle strictly between 0 and π. The chord
index here is the Maslov index with this cap (the generator grading is one less).
-/
namespace OMA.S_mo_383079
noncomputable def turns (p : C(unitInterval, Circle)) : ℝ :=
  let a := (p 0 : ℂ).arg
  let l := Circle.isCoveringMap_exp.liftPath p a (Circle.exp_arg _).symm
  (l 1 - l 0) / (2 * Real.pi)
noncomputable def phase (p : C(unitInterval, Circle)) : C(unitInterval, Circle) :=
  ⟨fun t => ⟨(!![(1:ℂ),0;0,(p t : ℂ)].det)^2, by
      simpa [Matrix.det_fin_two_of, pow_two] using (p t * p t).property⟩,
   by continuity⟩
noncomputable def cap (p : C(unitInterval, Circle)) (d : ℝ) : C(unitInterval, Circle) :=
  ⟨fun t => p 1 * Circle.exp (t.val * d), by fun_prop⟩
theorem main : ∀ (p : C(unitInterval, Circle)),
    turns (phase p) = 2 * turns p ∧
    (p 1 = p 0 → ∃ k : ℤ, turns p = k ∧ turns (phase p) = 2 * (k : ℝ)) ∧
    (∀ d : ℝ, 0 < d → d < Real.pi → phase (cap p d) 1 = phase p 0 →
      turns (phase p) + turns (phase (cap p d)) = (⌊2 * turns p⌋ + 1 : ℤ)) := by sorry
end OMA.S_mo_383079
