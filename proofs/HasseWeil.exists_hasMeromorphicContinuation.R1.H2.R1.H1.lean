import OMAReductions.R_HasseWeil_exists_hasMeromorphicContinuation_R1_H2_R1

-- Credit: @Oceanswave

/-!
# Proof of `HasseWeil.exists_hasMeromorphicContinuation.R1.H2.R1.H1`

Glues `Λ` on `{s | 1/2 < s.re}` with `s ↦ w * Λ (2 - s)` on `{s | s.re < 3/2}` using the overlap
functional equation `Λ (2 - s) = w * Λ s` and `w ^ 2 = 1` to obtain an entire extension `Λ̃`.
Multiplying by the entire factors `c ^ s` and `(Γ s)⁻¹ ^ d` yields an entire (hence meromorphic)
function `L` matching `c ^ s * (Γ s)⁻¹ ^ d * Λ s` on `Re s > 2`.
-/

theorem OMA.solution :
    OMA.R_HasseWeil_exists_hasMeromorphicContinuation_R1_H2_R1.H1 := by
  classical
  intro c d w Λ hc hw hdiff hfe
  let U : Set ℂ := {z : ℂ | (1 / 2 : ℝ) < z.re}
  let V : Set ℂ := {z : ℂ | z.re < (3 / 2 : ℝ)}
  have hU : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hV : IsOpen V := isOpen_lt Complex.continuous_re continuous_const
  let Λext : ℂ → ℂ := fun s => if (1 / 2 : ℝ) < s.re then Λ s else w * Λ (2 - s)
  have hΛext : Differentiable ℂ Λext := by
    intro s
    by_cases hs : (1 / 2 : ℝ) < s.re
    · have hds : DifferentiableAt ℂ Λ s := hdiff.differentiableAt (hU.mem_nhds hs)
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
      have hΛ2s : DifferentiableAt ℂ Λ (2 - s) := hdiff.differentiableAt (hU.mem_nhds h2s)
      have hsub : DifferentiableAt ℂ (fun z : ℂ => (2 : ℂ) - z) s :=
        (differentiableAt_const (2 : ℂ)).sub differentiableAt_id
      have hcomp : DifferentiableAt ℂ (fun z : ℂ => Λ (2 - z)) s := hΛ2s.comp s hsub
      have hg : DifferentiableAt ℂ (fun z : ℂ => w * Λ (2 - z)) s :=
        (differentiableAt_const w).mul hcomp
      refine hg.congr_of_eventuallyEq ?_
      refine Filter.eventuallyEq_of_mem (hV.mem_nhds hsV) (fun z hz => ?_)
      dsimp only [V] at hz
      rw [Set.mem_ofPred_eq] at hz
      dsimp only [Λext]
      by_cases hz1 : (1 / 2 : ℝ) < z.re
      · rw [if_pos hz1, hfe z hz1 hz]
        calc Λ z = 1 * Λ z := (one_mul _).symm
          _ = w ^ 2 * Λ z := by rw [hw]
          _ = w * (w * Λ z) := by ring
      · rw [if_neg hz1]
  let L : ℂ → ℂ := fun s => (c : ℂ) ^ s * (Complex.Gamma s)⁻¹ ^ d * Λext s
  have hc0 : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
  have hcpow : Differentiable ℂ (fun s : ℂ => (c : ℂ) ^ s) :=
    differentiable_id.const_cpow (Or.inl hc0)
  have hgam : Differentiable ℂ (fun s : ℂ => (Complex.Gamma s)⁻¹ ^ d) :=
    Complex.differentiable_one_div_Gamma.pow d
  have hL_diff : Differentiable ℂ L := (hcpow.mul hgam).mul hΛext
  refine ⟨L, fun z => (hL_diff.analyticAt z).meromorphicAt, fun s hs => ?_⟩
  dsimp only [L, Λext]
  rw [if_pos (by linarith)]
