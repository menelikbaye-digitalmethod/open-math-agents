import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R1_H2_R4_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

open scoped BigOperators in
theorem OMAexp_main (N : ℕ) [NeZero N] (p P ε a : ℝ) (f φ v : ZMod N → ℝ) (b : Bool)
    (hε : 0 ≤ ε) (ha : Real.exp (-p) ≤ a) (hφ : ∀ z, φ z ∈ Set.Icc (0 : ℝ) 1)
    (hv : ∀ z, 0 ≤ v z)
    (h : Real.exp (-P) < (𝔼 z, ((if b then 1+φ z*(f z/a-1) else 1)-(1+ε))*v z)) :
    Real.exp (-(p+P)) ≤ 𝔼 z, (f z-(1+ε)*a)*(φ z*v z) := by
  have hp0 : 0 < Real.exp (-p) := Real.exp_pos _
  have ha0 : 0 < a := lt_of_lt_of_le hp0 ha
  have hP : 0 < Real.exp (-P) := Real.exp_pos _
  have hsplit : Real.exp (-(p+P)) = Real.exp (-p) * Real.exp (-P) := by
    rw [neg_add, Real.exp_add]
  cases b with
  | false =>
    exfalso
    have hle : (𝔼 z, ((if false = true then 1+φ z*(f z/a-1) else 1)-(1+ε))*v z) ≤
        𝔼 _z : ZMod N, (0 : ℝ) := by
      apply Finset.expect_le_expect
      intro z _
      have hvz := hv z
      have e1 : ((if false = true then 1+φ z*(f z/a-1) else 1)-(1+ε))*v z = -(ε * v z) := by
        simp
      rw [e1]
      have := mul_nonneg hε hvz
      linarith
    rw [Finset.expect_const_zero] at hle
    linarith
  | true =>
    have hpt : a * (𝔼 z, ((if true = true then 1+φ z*(f z/a-1) else 1)-(1+ε))*v z) ≤
        𝔼 z, (f z-(1+ε)*a)*(φ z*v z) := by
      rw [Finset.mul_expect]
      apply Finset.expect_le_expect
      intro z _
      have hvz := hv z
      obtain ⟨hφ0, hφ1⟩ := hφ z
      have e1 : a * (((if true = true then 1+φ z*(f z/a-1) else 1)-(1+ε))*v z) =
          (φ z * (f z - a) - ε * a) * v z := by
        rw [if_pos rfl]
        field_simp
        ring
      rw [e1]
      have hnn : 0 ≤ ε * a * (v z * (1 - φ z)) :=
        mul_nonneg (mul_nonneg hε ha0.le) (mul_nonneg hvz (by linarith))
      nlinarith [hnn]
    have h1 : Real.exp (-p) * Real.exp (-P) ≤ a * Real.exp (-P) :=
      mul_le_mul_of_nonneg_right ha hP.le
    have h2 : a * Real.exp (-P) ≤
        a * (𝔼 z, ((if true = true then 1+φ z*(f z/a-1) else 1)-(1+ε))*v z) :=
      mul_le_mul_of_nonneg_left h.le ha0.le
    rw [hsplit]
    linarith

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R1_H2_R4_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro N _ p P ε a f φ v b hε ha hφ hv h
  exact OMAexp_main N p P ε a f φ v b hε ha hφ hv h
