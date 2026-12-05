import OMAStatements.S_mo_117478

namespace OMA.R_mo_117478_R1
open OMA.S_mo_117478 MeasureTheory Filter
open scoped Topology

/-- Relative half-space rearrangement, followed by even reflection. -/
def H1 : Prop := ∃ c : ℝ, IsLeast (admissible Set.univ) c ∧ 2*c ∈ admissible exterior

/-- Tangent-domain convergence for every integrable moment density. -/
def H2 : Prop := ∀ f : Space → ℝ, Integrable f →
  Tendsto (fun n => ∫ x in cap n, f x) atTop (𝓝 (∫ x in half, f x))

/-- Radial almost-optimizers, restricted after boundary rescaling. -/
def H3 : Prop := ∀ c : ℝ, IsLeast (admissible Set.univ) c →
  ∀ C ∈ admissible exterior, ∀ r < c, ∃ f m e : Space → ℝ,
  Integrable f ∧ Integrable m ∧ Integrable e ∧
  0 < den (∫ x in half, m x) (∫ x in half, e x) ∧
  (2*r)*den (∫ x in half, m x) (∫ x in half, e x) < (∫ x in half, f x) ∧
  ∀ n : ℕ, (∫ x in cap n, f x) ≤ C*den (∫ x in cap n, m x) (∫ x in cap n, e x)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_117478.main := by
  intro upper converge test
  obtain ⟨c, hc, hu⟩ := upper
  refine ⟨c, hc, hu, ?_⟩
  intro C hC
  by_contra! h
  let r : ℝ := (C/2+c)/2
  have hr : r < c := by dsimp [r]; linarith
  have hr' : C < 2*r := by dsimp [r]; linarith
  obtain ⟨f,m,e,hf,hm,he,hd,hl,hs⟩ := test c hc C hC r hr
  have hden := (Real.continuous_sqrt.continuousAt.tendsto.comp (converge m hm)).mul
    ((Real.continuous_sqrt.continuousAt.tendsto.comp (converge e he)).pow 3)
  have lim : (∫ x in half, f x) ≤ C*den (∫ x in half, m x) (∫ x in half, e x) :=
    le_of_tendsto_of_tendsto' (converge f hf) (tendsto_const_nhds.mul hden) hs
  exact (not_lt_of_ge lim) (lt_trans (mul_lt_mul_of_pos_right hr' hd) hl)

end OMA.R_mo_117478_R1
