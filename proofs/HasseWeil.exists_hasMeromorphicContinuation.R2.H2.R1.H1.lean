import OMAReductions.R_HasseWeil_exists_hasMeromorphicContinuation_R2_H2_R1

/-!
# Proof of `HasseWeil.exists_hasMeromorphicContinuation.R2.H2.R1.H1`

Glues `Λ₀` on `{s | 1/2 < s.re}` with `s ↦ w * Λ₀ (2 - s)` on `{s | s.re < 3/2}` via the overlap
functional equation `Λ₀ (2 - s) = w * Λ₀ s` (`w ^ 2 = 1`), yielding an entire function (hence
globally meromorphic and analytic on `Re s > 3/2`) matching `Λ₀` on the real ray `x > 2`.
-/

theorem OMA.solution :
    OMA.R_HasseWeil_exists_hasMeromorphicContinuation_R2_H2_R1.H1 := by
  classical
  intro w Λ₀ hw hdiff hfe
  let U : Set ℂ := {z : ℂ | (1 / 2 : ℝ) < z.re}
  let V : Set ℂ := {z : ℂ | z.re < (3 / 2 : ℝ)}
  have hU : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hV : IsOpen V := isOpen_lt Complex.continuous_re continuous_const
  let Λext : ℂ → ℂ := fun s => if (1 / 2 : ℝ) < s.re then Λ₀ s else w * Λ₀ (2 - s)
  have hΛext : Differentiable ℂ Λext := by
    intro s
    by_cases hs : (1 / 2 : ℝ) < s.re
    · have hds : DifferentiableAt ℂ Λ₀ s := hdiff.differentiableAt (hU.mem_nhds hs)
      refine hds.congr_of_eventuallyEq ?_
      refine Filter.eventuallyEq_of_mem (hU.mem_nhds hs) (fun z hz => ?_)
      dsimp only [U] at hz
      rw [Set.mem_ofPred_eq] at hz
      dsimp only [Λext]
      rw [if_pos hz]
    · have hsV : s ∈ V := by
        dsimp only [V]
        rw [Set.mem_ofPred_eq]
        linarith
      have h2s : (2 - s) ∈ U := by
        dsimp only [U]
        rw [Set.mem_ofPred_eq, Complex.sub_re, Complex.re_ofNat]
        linarith
      have hΛ2s : DifferentiableAt ℂ Λ₀ (2 - s) := hdiff.differentiableAt (hU.mem_nhds h2s)
      have hsub : DifferentiableAt ℂ (fun z : ℂ => (2 : ℂ) - z) s :=
        (differentiableAt_const (2 : ℂ)).sub differentiableAt_id
      have hcomp : DifferentiableAt ℂ (fun z : ℂ => Λ₀ (2 - z)) s := hΛ2s.comp s hsub
      have hg : DifferentiableAt ℂ (fun z : ℂ => w * Λ₀ (2 - z)) s :=
        (differentiableAt_const w).mul hcomp
      refine hg.congr_of_eventuallyEq ?_
      refine Filter.eventuallyEq_of_mem (hV.mem_nhds hsV) (fun z hz => ?_)
      dsimp only [V] at hz
      rw [Set.mem_ofPred_eq] at hz
      dsimp only [Λext]
      by_cases hz1 : (1 / 2 : ℝ) < z.re
      · rw [if_pos hz1, hfe z hz1 hz]
        calc Λ₀ z = 1 * Λ₀ z := (one_mul _).symm
          _ = w ^ 2 * Λ₀ z := by rw [hw]
          _ = w * (w * Λ₀ z) := by ring
      · rw [if_neg hz1]
  refine ⟨Λext, fun z => (hΛext.analyticAt z).meromorphicAt, fun z _ => hΛext.analyticAt z, ?_⟩
  intro x hx
  dsimp only [Λext]
  rw [if_pos (by rw [Complex.ofReal_re]; linarith)]
