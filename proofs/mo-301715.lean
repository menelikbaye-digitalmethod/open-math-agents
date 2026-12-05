import OMAStatements.S_mo_301715

open OMA.S_mo_301715 Polynomial

private theorem zeros (z : ℂ) : B z = 0 ↔ z = -1 ∨ z = 0 ∨ z = 1 := by
  rw [show B z = (z+1)*(z*(z-1)) by unfold B; ring]
  simp [sub_eq_zero, add_eq_zero_iff_eq_neg]

private theorem obstruction (c : ℝ) (hc : c^2 = Real.sqrt 2 - 1)
    (K : IntermediateField ℚ ℝ) [IsGalois ℚ K] (hK : c ∈ K) : False := by
  let u : K := ⟨c,hK⟩
  let v : K := u^2 + 1
  have hv : (v:ℝ) = Real.sqrt 2 := by change c^2 + 1 = _; linarith
  have hv2 : v^2 = 2 := by
    apply Subtype.ext
    change (v:ℝ)^2 = 2
    rw [hv,Real.sq_sqrt (by norm_num)]
  let p : ℚ[X] := X^2 - C 2
  have irr : Irreducible p := X_pow_sub_C_irreducible_of_prime Nat.prime_two fun b hb =>
    Irreducible.not_isSquare Nat.prime_two (Rat.isSquare_ofNat_iff.1 ⟨b, by rw [← hb]; ring⟩)
  have val : aeval v p = 0 := by simp [p,hv2]
  have mp := minpoly.eq_of_irreducible_of_monic irr val (monic_X_pow_sub_C _ (by decide))
  have alg : IsAlgebraic ℚ v := ⟨p,irr.ne_zero,val⟩
  obtain ⟨σ,hσ⟩ := minpoly.exists_algEquiv_of_root' (x := -v) alg (by rw [← mp]; simp [p,hv2])
  have eq : (σ u)^2 + 1 = -v := by simpa [v] using hσ
  have hr := congrArg (fun z : K => (z:ℝ)) eq
  change ((σ u : K):ℝ)^2 + 1 = -(v:ℝ) at hr
  rw [hv] at hr
  linarith [sq_nonneg ((σ u : K):ℝ), Real.sqrt_nonneg 2]

theorem OMA.solution : type_of% @OMA.S_mo_301715.main := by
  let t := Real.sqrt 2
  have ht : t^2 = 2 := Real.sq_sqrt (by norm_num)
  have ht0 : 0 ≤ t := Real.sqrt_nonneg _
  have h1 : 0 < t-1 := by nlinarith
  have h2 : 0 < 2-t := by nlinarith
  let c := Real.sqrt (t-1)
  let s := Real.sqrt (2-t)
  have hc : c^2 = t-1 := Real.sq_sqrt h1.le
  have hs : s^2 = 2-t := Real.sq_sqrt h2.le
  have a2 : IsAlgebraic ℚ (2:ℝ) := by simpa using (isAlgebraic_algebraMap (A := ℝ) (2:ℚ))
  have at' : IsAlgebraic ℚ t := IsAlgebraic.of_pow (n := 2) (by decide) (ht.symm ▸ a2)
  have ac : IsAlgebraic ℚ c := IsAlgebraic.of_pow (n := 2) (by decide) (hc.symm ▸ at'.sub isAlgebraic_one)
  have as' : IsAlgebraic ℚ s := IsAlgebraic.of_pow (n := 2) (by decide) (hs.symm ▸ a2.sub at')
  have hreal : c^2 + s^2 = 1 := by linarith
  have unit : (c:ℂ)^2 + (s:ℂ)^2 = 1 := by exact_mod_cast hreal
  refine ⟨c,s,(Real.sqrt_pos.mpr h1).ne',(Real.sqrt_pos.mpr h2).ne',ac,as',?_,?_,?_⟩
  · intro x y
    unfold F G
    linear_combination (B x ^ 2 + B y ^ 2) * unit
  · intro x y
    rw [← zeros x,← zeros y]
    constructor
    · rintro ⟨hx,hy⟩
      unfold F at hx
      unfold G at hy
      constructor
      · linear_combination (c:ℂ)*hx + (s:ℂ)*hy - B x * unit
      · linear_combination -(s:ℂ)*hx + (c:ℂ)*hy - B y * unit
    · rintro ⟨hx,hy⟩
      simp [F,G,hx,hy]
  · rintro ⟨K,hgal,hK,_⟩
    exact obstruction c hc K hK
