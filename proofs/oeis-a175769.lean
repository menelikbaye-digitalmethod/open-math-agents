import OMAStatements.S_oeis_a175769
import Mathlib

/-! Disproof via L. M. Kelly's 8-point isosceles set, realised inside an icosahedron so that all coordinates lie in ℤ[φ]: a regular pentagon (points 0-4), its centre (5) and the two poles (6, 7). -/
open OMA.S_oeis_a175769 goldenRatio Real

noncomputable def P : Fin 8 → ℝ × ℝ × ℝ :=
  ![(0,-5,5*φ),(5*φ,0,5),(5,5*φ,0),(-5,5*φ,0),(-5*φ,0,5),(0,2*φ-1,φ+2),(0,6*φ-3,3*φ+6),(0,1-2*φ,-φ-2)]

-- `T i j = (a, b)` encodes the squared distance `a + b * φ` between points `i` and `j`.
def T (i j : Fin 8) : ℕ × ℕ :=
  if i = j then 0 else if max i j < 5 then (100, (i.1+5-j)^2%5/4*100)
  else if 5 < min i j then (160,80) else if i = 5 ∨ j = 5 then (40,20) else (80,40)

lemma D (i j) : distSq3 (P i) (P j) = (T i j).1 + (T i j).2 * φ := by
  fin_cases i <;> fin_cases j <;> simp [P, distSq3, T] <;> linarith [goldenRatio_sq]

lemma J : P.Injective := fun i j h => by
  fin_cases i <;> fin_cases j <;> simp [P] at h ⊢ <;> grind [goldenRatio_pos]

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a175769.main) := fun h => by
  simpa using h (.map ⟨P, J⟩ .univ) (by
    simp [IsIsoscelesSet3, D]
    grind [(by decide : ∀ i j k, i = j ∨ i = k ∨ j = k ∨ T i j = T i k ∨ T i j = T j k ∨ T i k = T j k)])
