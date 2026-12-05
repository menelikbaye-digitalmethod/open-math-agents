import OMAStatements.S_mo_217396

-- Problem: Convexity on the cube and submodularity on its vertices (MathOverflow 217396)
-- Counterexample (as in the answer citing Lovász): f(x) = (x_0 + x_1)^2 is convex, but at
-- x = (1, -1), y = (-1, 1) it gives f(x ⊔ y) + f(x ⊓ y) = 8 > 0 = f(x) + f(y).

namespace OMA.P217396

open OMA.S_mo_217396

noncomputable def g : (Fin 2 → ℝ) →ₗ[ℝ] ℝ :=
  LinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0 + LinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1

theorem g_apply (x : Fin 2 → ℝ) : g x = x 0 + x 1 := rfl

theorem conv : ConvexOn ℝ (Set.Icc (-1) 1) (fun x : Fin 2 → ℝ => (x 0 + x 1) ^ 2) := by
  have h := (Even.convexOn_pow (𝕜 := ℝ) (n := 2) even_two).comp_linearMap g
  simp only [Set.preimage_univ] at h
  have e : ((fun x : ℝ => x ^ 2) ∘ ⇑g) = (fun x : Fin 2 → ℝ => (x 0 + x 1) ^ 2) := by
    funext x; simp [g_apply]
  rw [e] at h
  exact h.subset (Set.subset_univ _) (convex_Icc _ _)

end OMA.P217396

open OMA.P217396 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_217396.main) := by
  intro H
  have := H 2 (fun x => (x 0 + x 1) ^ 2) conv ![1, -1] ![-1, 1]
    (by intro i; fin_cases i <;> simp) (by intro i; fin_cases i <;> simp)
  simp [Pi.sup_apply, Pi.inf_apply] at this
  norm_num at this
