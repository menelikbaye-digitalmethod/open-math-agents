import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R2

/-! A parity theorem and a coarse bound on two Mellin integrals suffice for the
central Taylor-order identity. At a zero of order a, doubling the displacement
from the center multiplies the limiting ratio by 2^a. Exponents of the same
parity yield values at least a factor of four apart. -/

-- Credit: @perturbedmuffin
namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R2_H3_R1

open Complex Filter Topology

lemma central_doubling_limit {F : ℂ → ℂ} {a : ℕ} (hf : AnalyticAt ℂ F 1)
    (ha : analyticOrderAt F 1 = a) :
    Tendsto (fun t : ℝ ↦ ‖F (1 + 2 * (t : ℂ)) / F (1 + (t : ℂ))‖)
      (𝓝[>] 0) (𝓝 ((2 : ℝ)^a)) := by
  obtain ⟨g, hg, hne, hfactor⟩ := hf.analyticOrderAt_eq_natCast.mp ha
  have ht : Tendsto (fun t : ℝ ↦ (t : ℂ)) (𝓝[>] 0) (𝓝 0) := by
    simpa using (Complex.continuous_ofReal.tendsto 0).mono_left
      (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
  have hnear₁ : Tendsto (fun t : ℝ ↦ 1 + (t : ℂ)) (𝓝[>] 0) (𝓝 1) := by
    simpa using ht.const_add (1 : ℂ)
  have hnear₂ : Tendsto (fun t : ℝ ↦ 1 + 2 * (t : ℂ)) (𝓝[>] 0) (𝓝 1) := by
    simpa using (ht.const_mul (2 : ℂ)).const_add (1 : ℂ)
  have h₁ := hg.continuousAt.tendsto.comp hnear₁
  have h₂ := hg.continuousAt.tendsto.comp hnear₂
  have lim : Tendsto (fun t : ℝ ↦ (2 : ℂ)^a * (g (1 + 2 * (t : ℂ)) / g (1 + (t : ℂ))))
      (𝓝[>] 0) (𝓝 ((2 : ℂ)^a)) := by
    simpa [Function.comp_def, hne] using ((h₂.div h₁ hne).const_mul ((2 : ℂ)^a))
  have h := lim.norm
  have heq : ∀ᶠ t : ℝ in 𝓝[>] 0, (2 : ℂ)^a * (g (1 + 2 * (t : ℂ)) / g (1 + (t : ℂ)))
      = F (1 + 2 * (t : ℂ)) / F (1 + (t : ℂ)) := by
    filter_upwards [hnear₁.eventually hfactor, hnear₂.eventually hfactor, self_mem_nhdsWithin]
      with t h1 h2 htpos
    have ht' : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (show 0 < t from htpos).ne'
    rw [h1, h2]
    simp only [add_sub_cancel_left, smul_eq_mul, mul_pow]
    field_simp
  simpa using h.congr' (heq.mono fun t h ↦ congrArg norm h)

lemma parity_factor_three {a r : ℕ} (hp : a % 2 = r % 2)
    (h₁ : 2^r ≤ 3 * 2^a) (h₂ : 2^a ≤ 3 * 2^r) : a = r := by
  have one_direction (k l : ℕ) (hk : k + 2 ≤ l) : 3 * 2^k < 2^l := by
    calc
      3 * 2^k < (2:ℕ)^(k+2) := by rw [pow_add]; have := Nat.two_pow_pos k; omega
      _ ≤ 2^l := Nat.pow_le_pow_right (by decide) hk
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · exact (one_direction a r (by omega)).not_ge h₁
  · exact (one_direction r a (by omega)).not_ge h₂


theorem parity_window_assembly {F : ℂ → ℂ} (hf : AnalyticAt ℂ F 1)
    (M r : ℕ) (hM : M = 2^r)
    (hp : ∀ a : ℕ, analyticOrderAt F 1 = a → a % 2 = r % 2)
    (hs : ∃ᶠ t : ℝ in 𝓝[>] 0,
      let R := ‖F (1 + 2 * (t : ℂ)) / F (1 + (t : ℂ))‖
      (M : ℝ) ≤ 3 * R ∧ R ≤ 3 * (M : ℝ)) :
    ∃ a : ℕ, analyticOrderAt F 1 = a ∧ 2^a = M := by
  subst M
  have hfin : analyticOrderAt F 1 ≠ ⊤ := by
    intro htop
    have ht : Tendsto (fun t : ℝ ↦ (t : ℂ)) (𝓝[>] 0) (𝓝 0) := by
      simpa using (Complex.continuous_ofReal.tendsto 0).mono_left
        (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
    have hnear : Tendsto (fun t : ℝ ↦ 1 + (t : ℂ)) (𝓝[>] 0) (𝓝 1) := by
      simpa using ht.const_add (1 : ℂ)
    obtain ⟨t, hbound, hzero⟩ :=
      (hs.and_eventually (hnear.eventually (analyticOrderAt_eq_top.mp htop))).exists
    have hlow := hbound.1
    simp [hzero] at hlow
    exact (not_le.mpr (by positivity)) hlow
  let a := analyticOrderNatAt F 1
  have ha : analyticOrderAt F 1 = a := (Nat.cast_analyticOrderNatAt hfin).symm
  have ht := central_doubling_limit hf ha
  have hlo : (((2^r : ℕ) : ℝ)) ≤ 3 * (2 : ℝ)^a :=
    ge_of_tendsto_of_frequently (ht.const_mul 3) (hs.mono fun _ h ↦ h.1)
  have hhi : (2 : ℝ)^a ≤ 3 * ((2^r : ℕ) : ℝ) :=
    le_of_tendsto_of_frequently ht (hs.mono fun _ h ↦ h.2)
  have he := parity_factor_three (hp a ha) (by exact_mod_cast hlo) (by exact_mod_cast hhi)
  exact ⟨a, ha, congrArg (fun k : ℕ ↦ 2^k) he⟩

lemma central_mellin_order {N : ℕ} [NeZero N]
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2) :
    analyticOrderAt (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 =
      analyticOrderAt (mellin (fun t : ℝ ↦ f (UpperHalfPlane.ofComplex (I * t)))) 1 := by
  let u := fun s : ℂ ↦ 2 / Gammaℂ s
  have hu : Differentiable ℂ u := by
    simpa only [u, div_eq_mul_inv] using differentiable_Gammaℂ_inv.const_mul 2
  have hu1 : u 1 ≠ 0 := by
    simp [u, Gammaℂ_def, Real.pi_ne_zero]
  have ht := (CuspForm.differentiable_Λ (two_pos : (0 : ℤ) < 2) f).analyticAt (1 : ℂ)
  change analyticOrderAt (ModularForm.Λ (two_pos : (0 : ℤ) < 2) f * u) 1 = _
  rw [analyticOrderAt_mul ht (hu.analyticAt 1), (hu.analyticAt 1).analyticOrderAt_eq_zero.mpr hu1,
    add_zero, CuspForm.Λ_eq_mellin]

/-- The 2-primary Selmer parity comparison in terms of the descent groups.
The arithmetic parity input over ℚ is Dokchitser–Dokchitser, Annals 172 (2010),
Theorem 1.4. Its formalization also needs the identification of the Selmer
corank with the exponent of this product of cardinalities. -/
def H1 : Prop := ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (N : ℕ) [NeZero N]
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2),
    (∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ)) →
    let U := (nsmulAddMonoidHom (α := E.Point) 2).range ⊔
      ⨆ n : ℕ, (nsmulAddMonoidHom (α := E.Point) (2^n)).ker
    let V := (nsmulAddMonoidHom (α := E.tateShafarevich) 2).ker ⊓
      ⨅ n : ℕ, (nsmulAddMonoidHom (α := E.tateShafarevich) (2^n)).range
    let M := Nat.card (E.Point ⧸ U) * Nat.card V
    ∃ r : ℕ, M = 2^r ∧ ∀ a : ℕ,
      analyticOrderAt (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 = a → a % 2 = r % 2

/-- Estimate two ordinary Mellin integrals of the matched cusp form to within
a factor of three along arbitrarily small positive displacements. -/
def H2 : Prop := ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (N : ℕ) [NeZero N]
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2),
    (∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ)) →
    let U := (nsmulAddMonoidHom (α := E.Point) 2).range ⊔
      ⨆ n : ℕ, (nsmulAddMonoidHom (α := E.Point) (2^n)).ker
    let V := (nsmulAddMonoidHom (α := E.tateShafarevich) 2).ker ⊓
      ⨅ n : ℕ, (nsmulAddMonoidHom (α := E.tateShafarevich) (2^n)).range
    let M := Nat.card (E.Point ⧸ U) * Nat.card V
    let A := mellin (fun y : ℝ ↦ f (UpperHalfPlane.ofComplex (I * y)))
    ∃ᶠ t : ℝ in 𝓝[>] 0,
      let R := ‖A (1 + 2 * (t : ℂ)) / A (1 + (t : ℂ))‖
      (M : ℝ) ≤ 3 * R ∧ R ≤ 3 * (M : ℝ)

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R2.H3 := by
  intro hp hs E _ N _ f hmatch
  obtain ⟨r, hr, hpar⟩ := hp E N f hmatch
  let A := mellin (fun y : ℝ ↦ f (UpperHalfPlane.ofComplex (I * y)))
  have hA : AnalyticAt ℂ A 1 := by
    simpa only [A, ← CuspForm.Λ_eq_mellin (two_pos : (0 : ℤ) < 2) f] using
      (CuspForm.differentiable_Λ (two_pos : (0 : ℤ) < 2) f).analyticAt (1 : ℂ)
  obtain ⟨a, ha, hcard⟩ := parity_window_assembly hA _ r hr
    (fun k hk ↦ hpar k ((central_mellin_order f).trans hk)) (hs E N f hmatch)
  have hF := (CuspForm.differentiable_L (two_pos : (0 : ℤ) < 2) f).analyticAt (1 : ℂ)
  obtain ⟨hlo, hne⟩ := (analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero hF).mp
    ((central_mellin_order f).trans ha)
  exact ⟨a, hlo, hne, hcard⟩

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R2_H3_R1
