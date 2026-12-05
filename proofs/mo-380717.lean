import OMAStatements.S_mo_380717
import Mathlib
open OMA.S_mo_380717 MeasureTheory Metric

theorem OMA.solution : type_of% @OMA.S_mo_380717.main := by
  rintro ⟨Ω, hc, hp, hz⟩
  let A : E →ₗ[ℝ] E :=
    { toFun := fun x => !₂[-x 1, x 0, 0]
      map_add' := by intro x y; ext i; fin_cases i <;> simp <;> ring
      map_smul' := by intro r x; ext i; fin_cases i <;> simp <;> ring }
  have ha : ∀ x, inner ℝ (A x) x = 0 := by
    intro x
    simp [A, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_succ]
    ring
  have h := hz A ha 0
  let f (p : S) := (Ω p)^2 * ((p.val 1)^2 + (p.val 0)^2)
  have he (p : S) : (Ω p)^2 * omega p (ck A 0 p) = f p := by
    congr 1
    simp [ck, omega, A]
    ring
  simp_rw [he] at h
  have hf : Continuous f := by dsimp [f]; fun_prop
  let q : S := ⟨EuclideanSpace.single 0 1, by simp⟩
  have hq : f q ≠ 0 := by simpa [f, q] using (hp q).ne'
  exact (hf.integral_pos_of_hasCompactSupport_nonneg_nonzero (μ := volume.toSphere)
    (HasCompactSupport.of_compactSpace _) (fun p => by dsimp [f]; positivity) hq).ne' h
