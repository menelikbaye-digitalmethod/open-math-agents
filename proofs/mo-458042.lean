import OMAStatements.S_mo_458042
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_458042.main := by
  constructor
  · intro E _ _ K hmetric v m a δ t hv ha hδ i
    have h := HasDerivAt.inner ℝ (ha i).hasDerivAt hv.hasDerivAt
    have he : (fun s => inner ℝ (a i s) (v s)) = δ i := funext (hδ i)
    rw [he] at h
    rw [h.deriv]
    simp only [OMA.S_mo_458042.along, inner_add_left, inner_add_right]
    have hm := hmetric t (a i t) (v t)
    linarith
  · intro d hd M
    let n : ℝ := max M 0 + 1
    have hn : 0 < n := by dsimp [n]; linarith [le_max_right M 0]
    let p : ℝ → ℝ := fun t => Real.sin (n * t)
    let γ : ℝ → ℝ × ℝ := fun t => ((1 - Real.cos (n * t)) / n, d * t)
    have hγ (t : ℝ) : HasDerivAt γ (p t, d) t := by
      have ht := (hasDerivAt_id t).const_mul n
      have h := ((hasDerivAt_const t (1 : ℝ)).sub ht.cos).div_const n
      have he : (0 - -Real.sin (n * t) * (n * 1)) / n = p t := by
        dsimp [p]
        field_simp
        <;> ring
      have hy : HasDerivAt (fun s : ℝ => d * s) d t := by
        simpa using (hasDerivAt_id t).const_mul d
      simp only [id_eq] at h
      rw [he] at h
      exact h.prodMk hy
    have hv : deriv γ = fun t => (p t, d) := funext fun t => (hγ t).deriv
    have hw (t : ℝ) : HasDerivAt (deriv γ) (Real.cos (n * t) * n, 0) t := by
      rw [hv]
      simpa [p] using ((hasDerivAt_id t).const_mul n).sin.prodMk (hasDerivAt_const t d)
    refine ⟨γ, p, fun t => (hγ t).differentiableAt, fun t => (hw t).differentiableAt,
      fun t => ⟨Real.abs_sin_le_one _, congrFun hv t⟩, ?_, ?_⟩
    · rw [(hw 0).deriv]
    · rw [(hw 0).deriv]
      simp [n]
