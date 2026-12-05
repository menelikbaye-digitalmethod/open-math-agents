import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R1_H1_R4_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Step Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R1.H1.R4.H1.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R1.H1.R4.H1.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1

/-! a is at least exp(-p) > 0. If b is false the integrand is -eps v <= 0, so the hypothesis exp(-P) < E[...] is impossible. If b is true, pointwise (f - (1+eps)a) phi v - a((phi(f/a - 1)) - eps) v = a eps (1 - phi) v >= 0. So E[(f - (1+eps)a) phi v] >= a E[...] > a exp(-P) >= exp(-p) exp(-P) = exp(-(p+P)), using monotonicity and linearity of Finset.expect. -/

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R1_H1_R4_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro N _ p P ε a f φ v b hε ha hφ hv hE
  have hp : 0 < Real.exp (-p) := Real.exp_pos _
  have haPos : 0 < a := lt_of_lt_of_le hp ha
  have hP : 0 < Real.exp (-P) := Real.exp_pos _
  cases b with
  | false =>
    exfalso
    simp only [Bool.false_eq_true, if_false] at hE
    have h0 : (Finset.univ.expect fun z : ZMod N => ((1:ℝ) - (1 + ε)) * v z) ≤ 0 := by
      apply Finset.expect_le Finset.univ_nonempty
      intro z _
      have := hv z
      nlinarith
    linarith
  | true =>
    simp only [if_true] at hE
    have key : a * (Finset.univ.expect fun z : ZMod N =>
        ((1 + φ z * (f z / a - 1)) - (1 + ε)) * v z) ≤
        Finset.univ.expect fun z : ZMod N => (f z - (1 + ε) * a) * (φ z * v z) := by
      rw [Finset.mul_expect]
      apply Finset.expect_le_expect
      intro z _
      obtain ⟨h0, h1⟩ := hφ z
      have hvz := hv z
      obtain ⟨g, hg⟩ : ∃ g, f z = a * g := ⟨f z / a, by field_simp⟩
      have hga : f z / a = g := by rw [hg]; field_simp
      rw [hga, hg]
      have hk := mul_nonneg (mul_nonneg haPos.le hε) (mul_nonneg (sub_nonneg.2 h1) hvz)
      nlinarith [hk]
    have h2 : Real.exp (-(p + P)) = Real.exp (-p) * Real.exp (-P) := by
      rw [neg_add, Real.exp_add]
    rw [h2]
    have h3 : Real.exp (-p) * Real.exp (-P) ≤ a * Real.exp (-P) :=
      mul_le_mul_of_nonneg_right ha hP.le
    have h4 : a * Real.exp (-P) ≤ a * (Finset.univ.expect fun z : ZMod N =>
        ((1 + φ z * (f z / a - 1)) - (1 + ε)) * v z) :=
      mul_le_mul_of_nonneg_left hE.le haPos.le
    linarith
