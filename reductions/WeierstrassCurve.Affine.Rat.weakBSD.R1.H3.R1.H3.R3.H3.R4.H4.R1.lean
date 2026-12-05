import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R3_H3_R4

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H3.R3.H3.R4.H4.R1 of step WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H3.R3.H3.R4.H4
-- Credit: @theopavlove

/-!
For consecutive dyadic layers, take the base-two logarithm of the quotient
`(|E/2E| * |Sha[2^(n+1)]|) / (|E[2]| * |Sha[2^n]|)`. Under the arithmetic
hypotheses of the target this observable stabilizes at `r+c`. On the analytic
side the real part of `(x-1) * L'(x) / L(x)` approaches the order `a`.
The two one-sided estimates allow slack strictly between one and two; the
independent parity comparison then excludes the adjacent integers.
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R3_H3_R4_H4_R1

open Filter Set
open scoped Topology

/-- The two-primary Selmer parity, read from finite counts at cofinally many layers. -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (N : ℕ) [NeZero N]
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2),
    (∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ)) →
    let L := ModularForm.L (two_pos : (0 : ℤ) < 2) f
    2 ≤ analyticOrderAt L 1 →
    let D := Nat.card (E.Point ⧸ (nsmulAddMonoidHom (α := E.Point) 2).range)
    let T := Nat.card (nsmulAddMonoidHom (α := E.Point) 2).ker
    let s (n : ℕ) := Nat.card {x : E.tateShafarevich // (2 ^ n : ℕ) • x = 0}
    ∃ᶠ n in atTop, Nat.log 2 (D * s (n + 1) / (T * s n)) % 2 = analyticOrderNatAt L 1 % 2

/-- A one-sided comparison of the finite count with the central logarithmic slope. -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (N : ℕ) [NeZero N]
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2),
    (∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ)) →
    let L := ModularForm.L (two_pos : (0 : ℤ) < 2) f
    2 ≤ analyticOrderAt L 1 →
    let D := Nat.card (E.Point ⧸ (nsmulAddMonoidHom (α := E.Point) 2).range)
    let T := Nat.card (nsmulAddMonoidHom (α := E.Point) 2).ker
    let s (n : ℕ) := Nat.card {x : E.tateShafarevich // (2 ^ n : ℕ) • x = 0}
    ∃ᶠ n in atTop, ∃ᶠ x : ℝ in 𝓝[>] 1, L (x : ℂ) ≠ 0 ∧
      (Nat.log 2 (D * s (n + 1) / (T * s n)) : ℝ) ≤
        (((x : ℂ) - 1) * logDeriv L (x : ℂ)).re + 3 / 2

/-- The other one-sided comparison; neither bound assumes a proposed arithmetic exponent. -/
def H3 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (N : ℕ) [NeZero N]
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2),
    (∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ)) →
    let L := ModularForm.L (two_pos : (0 : ℤ) < 2) f
    2 ≤ analyticOrderAt L 1 →
    let D := Nat.card (E.Point ⧸ (nsmulAddMonoidHom (α := E.Point) 2).range)
    let T := Nat.card (nsmulAddMonoidHom (α := E.Point) 2).ker
    let s (n : ℕ) := Nat.card {x : E.tateShafarevich // (2 ^ n : ℕ) • x = 0}
    ∃ᶠ n in atTop, ∃ᶠ x : ℝ in 𝓝[>] 1, L (x : ℂ) ≠ 0 ∧
      (((x : ℂ) - 1) * logDeriv L (x : ℂ)).re ≤
        (Nat.log 2 (D * s (n + 1) / (T * s n)) : ℝ) + 3 / 2

section

-- The residue argument follows @ijohanne's number-field weakBSD.R2 reduction.
private theorem slope_limit {F : ℂ → ℂ} {a : ℕ} (hF : MeromorphicAt F 1)
    (ha : meromorphicOrderAt F 1 = (a : WithTop ℤ)) :
    Tendsto (fun x : ℝ ↦ (((x : ℂ) - 1) * logDeriv F (x : ℂ)).re)
      (𝓝[>] 1) (𝓝 (a : ℝ)) := by
  have ha' : meromorphicOrderAt F 1 = ((a : ℤ) : WithTop ℤ) := by exact_mod_cast ha
  obtain ⟨g, hg, hg0, hFg⟩ := (meromorphicOrderAt_eq_int_iff hF).mp ha'
  have hglog : ContinuousAt (logDeriv g) 1 := hg.deriv.continuousAt.div hg.continuousAt hg0
  have haux : ContinuousAt (fun z : ℂ ↦ (a : ℂ) + (z - 1) * logDeriv g z) 1 :=
    continuousAt_const.add ((continuousAt_id.sub continuousAt_const).mul hglog)
  have ht : Tendsto (fun z : ℂ ↦ (a : ℂ) + (z - 1) * logDeriv g z)
      (𝓝[≠] 1) (𝓝 (a : ℂ)) := by
    simpa only [sub_self, zero_mul, add_zero] using
      haux.tendsto.mono_left (nhdsWithin_le_nhds (s := ({1} : Set ℂ)ᶜ))
  have heq : (fun z : ℂ ↦ (a : ℂ) + (z - 1) * logDeriv g z) =ᶠ[𝓝[≠] 1]
      fun z ↦ (z - 1) * logDeriv F z := by
    have hfac : F =ᶠ[𝓝[≠] 1] fun z : ℂ ↦ (z - 1) ^ (a : ℤ) * g z := hFg
    filter_upwards [logDeriv_congr_nhdsNE hfac, self_mem_nhdsWithin,
      eventually_nhdsWithin_of_eventually_nhds hg.eventually_analyticAt,
      eventually_nhdsWithin_of_eventually_nhds (hg.continuousAt.eventually_ne hg0)]
      with z hz hzne hgz hgzne
    have hbase : z - 1 ≠ 0 := sub_ne_zero.mpr hzne
    have hd : DifferentiableAt ℂ (fun u : ℂ ↦ u - 1) z := by fun_prop
    rw [hz, logDeriv_mul (f := fun u : ℂ ↦ (u - 1) ^ (a : ℤ)) z
      (zpow_ne_zero _ hbase) hgzne (hd.zpow (Or.inl hbase)) hgz.differentiableAt,
      logDeriv_fun_zpow hd, logDeriv_apply (fun u : ℂ ↦ u - 1)]
    rw [show deriv (fun u : ℂ ↦ u - 1) z = 1 by simp, Int.cast_natCast]
    field_simp [hbase]
  have hpath : Tendsto (fun x : ℝ ↦ (x : ℂ)) (𝓝[>] 1) (𝓝[≠] 1) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa using (Complex.continuous_ofReal.continuousAt (x := 1)).tendsto.mono_left
        nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with x hx
      change (x : ℂ) ≠ 1
      exact_mod_cast (ne_of_gt hx)
  simpa only [Function.comp_def, Complex.natCast_re] using
    (Complex.continuous_re.tendsto (a : ℂ)).comp ((ht.congr' heq).comp hpath)

private theorem count_log {D T : ℕ} {s : ℕ → ℕ} {r c m : ℕ} (hT : 0 < T)
    (hD : D = 2 ^ r * T) (hs : ∀ n ≥ m, 0 < s n ∧ s (n+1) = 2 ^ c * s n) :
    ∀ᶠ n in atTop, Nat.log 2 (D * s (n+1) / (T * s n)) = r + c := by
  filter_upwards [eventually_ge_atTop m] with n hn
  obtain ⟨hp, he⟩ := hs n hn
  have hmul : D * s (n+1) = 2 ^ (r+c) * (T * s n) := by rw [hD, he, pow_add]; ring
  rw [hmul, Nat.mul_div_cancel _ (Nat.mul_pos hT hp), Nat.log_pow (by decide)]

end

theorem main : H1 → H2 → H3 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R3_H3_R4.H4 := by
  intro parity lower upper E _ N _ f hf
  dsimp only
  intro a ha hvan hne r c m hT hD hs
  let L := ModularForm.L (two_pos : (0 : ℤ) < 2) f
  have hL : AnalyticAt ℂ L 1 := (CuspForm.differentiable_L _ f).analyticAt 1
  have horder : analyticOrderAt L 1 = a :=
    (analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero hL).mpr ⟨hvan, hne⟩
  have ha' : 2 ≤ analyticOrderAt L 1 := by rw [horder]; exact_mod_cast ha
  have hnat : analyticOrderNatAt L 1 = a := by simp [analyticOrderNatAt, horder]
  have hpow := count_log hT hD hs
  obtain ⟨_, h1, h2⟩ := ((parity E N f hf ha').and_eventually hpow).exists
  change Nat.log 2 _ % 2 = analyticOrderNatAt L 1 % 2 at h1
  have hpar : (r + c) % 2 = a % 2 := by simpa only [h2, hnat] using h1
  have hord : meromorphicOrderAt L 1 = (a : WithTop ℤ) := by
    rw [hL.meromorphicOrderAt_eq, horder]
    rfl
  have hlim := slope_limit hL.meromorphicAt hord
  obtain ⟨_, h3, h4⟩ := ((lower E N f hf ha').and_eventually hpow).exists
  obtain ⟨_, h5, h6⟩ := ((upper E N f hf ha').and_eventually hpow).exists
  have hlo : ((r + c : ℕ) : ℝ) ≤ (a : ℝ) + 3/2 :=
    ge_of_tendsto_of_frequently (hlim.add_const (3/2 : ℝ))
      (h3.mono fun _ hp ↦ by simpa only [h4] using hp.2)
  have hup : (a : ℝ) ≤ ((r + c : ℕ) : ℝ) + 3/2 :=
    le_of_tendsto_of_frequently hlim (h5.mono fun _ hp ↦ by simpa only [h6] using hp.2)
  have hl' : r + c ≤ a + 1 := by
    by_contra! h
    have hn : a + 2 ≤ r + c := by omega
    have hn' : (a : ℝ) + 2 ≤ ((r + c : ℕ) : ℝ) := by exact_mod_cast hn
    linarith
  have hu' : a ≤ r + c + 1 := by
    by_contra! h
    have hn : r + c + 2 ≤ a := by omega
    have hn' : ((r + c : ℕ) : ℝ) + 2 ≤ (a : ℝ) := by exact_mod_cast hn
    linarith
  omega

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R3_H3_R4_H4_R1
