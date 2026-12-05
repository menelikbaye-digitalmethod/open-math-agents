import OMAStatements.S_mo_185665

/-!
Proof of `mo-185665`: `W(r) = r^2 + k` satisfies `W''(r) - (1/r) W'(r) = 0` for
`r ≠ 0`, and `W(r) / r^2 → 1` as `r → ∞`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_185665.main := by
  intro k
  have hderiv : deriv (fun x : ℝ => x ^ 2 + k) = fun x : ℝ => 2 * x := by
    ext x
    simp [((hasDerivAt_pow 2 x).add_const k).deriv]
  constructor
  · intro r hr
    rw [hderiv]
    have hderiv2 : deriv (fun x : ℝ => (2 : ℝ) * x) r = 2 := by simp
    rw [hderiv2]
    field_simp [hr]
    ring
  · have hsq : Filter.Tendsto (fun r : ℝ => r ^ 2) Filter.atTop Filter.atTop := by
      have hmul : Filter.Tendsto (fun r : ℝ => r * r) Filter.atTop Filter.atTop :=
        Filter.tendsto_id.atTop_mul_atTop₀ Filter.tendsto_id
      simpa [sq] using hmul
    have hlim :
        Filter.Tendsto (fun r : ℝ => 1 + k / r ^ 2) Filter.atTop (nhds 1) := by
      simpa using tendsto_const_nhds.add (tendsto_const_nhds.div_atTop hsq)
    refine hlim.congr' ?_
    refine Filter.eventually_atTop.mpr ⟨1, fun r hr => ?_⟩
    have hr0 : r ≠ 0 := by linarith
    field_simp [hr0]
