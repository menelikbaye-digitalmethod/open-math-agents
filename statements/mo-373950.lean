import Mathlib
/-! # Learning from eigenvalues of Hilbert-Schmidt integral operator
Source: https://mathoverflow.net/questions/373950

A negative answer, already for the positive semidefinite radial kernel
κ(x,y)=1 on ℝ. For a finite atomic probability measure, the integral
operator is represented on the atom-indicator basis by the weighted matrix
whose (i,j)-entry is κ(xᵢ,xⱼ) wⱼ. The predicate below expresses equivalence
by a mass-preserving Euclidean isometry of the two supports.
-/
namespace OMA.S_mo_373950

def integralMatrix (w : Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  fun _ j => w j

def Congruent (x y w v : Fin 2 → ℝ) : Prop :=
  ∃ e : Equiv.Perm (Fin 2), (∀ i, w i = v (e i)) ∧
    ∀ i j, |x i - x j| = |y (e i) - y (e j)|

theorem main :
    ∃ x y w v : Fin 2 → ℝ,
      Function.Injective x ∧ Function.Injective y ∧
      (∀ i, 0 < w i) ∧ (∀ i, 0 < v i) ∧
      (∑ i, w i) = 1 ∧ (∑ i, v i) = 1 ∧
      (integralMatrix w).charpoly = (integralMatrix v).charpoly ∧
      ¬ Congruent x y w v := by sorry
end OMA.S_mo_373950
