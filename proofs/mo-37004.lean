import OMAStatements.S_mo_37004

/-!
Disproof. The natural map `φ : A → B` exists (in `B`, `y³ - x²(x-1) = y²(y - s²(x-1)) -
(x-1)(x+ys)(x-ys) = 0`). Suppose `p` is monic of degree `d` over `A` with `p(s) = 0` in `B`.
For `u ∈ ℂ` let `χ_u : A → ℂ` evaluate at the curve point `x = 1/(1-u³)`, `y = u/(1-u³)`;
for `u ≠ 0` small, `B → ℂ` with `s ↦ 1/u` extends `χ_u`, so `Σ_i χ_u(p_i) u^(d-i) = u^d p(1/u) = 0`.
The left side is continuous in `u` and equals `χ_0(1) = 1` at `u = 0`: contradiction. (So `s` is
not integral: `B` has no point over the point `(1, 0)` of the curve.)
-/

open MvPolynomial OMA.S_mo_37004 Filter Topology

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_37004.main) := by
  intro h
  -- the elements of B
  set xB : B := Ideal.Quotient.mk _ (X 0) with hxB
  set yB : B := Ideal.Quotient.mk _ (X 1) with hyB
  set sB : B := Ideal.Quotient.mk _ (X 2) with hsB
  have hg1 : xB - yB * sB = 0 := by
    rw [hxB, hyB, hsB, ← map_mul, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span (by simp)
  have hg2 : yB - sB ^ 2 * (xB - 1) = 0 := by
    rw [hxB, hyB, hsB, ← map_one (Ideal.Quotient.mk _), ← map_sub, ← map_pow, ← map_mul,
      ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span (by simp)
  -- the natural map φ
  let φ₀ : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] B := aeval ![xB, yB]
  have hφ₀ : ∀ a ∈ Ideal.span {(X 1 ^ 3 - X 0 ^ 2 * (X 0 - 1) : MvPolynomial (Fin 2) ℂ)},
      φ₀ a = 0 := by
    intro a ha
    rw [Ideal.mem_span_singleton] at ha
    obtain ⟨c, rfl⟩ := ha
    rw [map_mul]
    have : φ₀ (X 1 ^ 3 - X 0 ^ 2 * (X 0 - 1)) = 0 := by
      simp only [φ₀, map_sub, map_pow, map_mul, map_one, aeval_X, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      linear_combination yB ^ 2 * hg2 - (xB - 1) * (xB + yB * sB) * hg1
    rw [this, zero_mul]
  let φ : A →ₐ[ℂ] B := Ideal.Quotient.liftₐ _ φ₀ hφ₀
  have hφx : φ (Ideal.Quotient.mk _ (X 0)) = xB := by
    show φ₀ (X 0) = xB
    simp [φ₀]
  have hφy : φ (Ideal.Quotient.mk _ (X 1)) = yB := by
    show φ₀ (X 1) = yB
    simp [φ₀]
  obtain ⟨p, hp, hps⟩ := h φ hφx hφy
  -- the curve points
  let Xu : ℂ → ℂ := fun u => 1 / (1 - u ^ 3)
  let Yu : ℂ → ℂ := fun u => u / (1 - u ^ 3)
  have hcurve : ∀ u, Yu u ^ 3 - Xu u ^ 2 * (Xu u - 1) = 0 := by
    intro u
    by_cases hu : 1 - u ^ 3 = 0
    · simp [Xu, Yu, hu]
    · simp only [Xu, Yu]; field_simp; ring
  let χ : ℂ → (A →ₐ[ℂ] ℂ) := fun u => Ideal.Quotient.liftₐ _ (aeval ![Xu u, Yu u]) (by
    intro a ha
    rw [Ideal.mem_span_singleton] at ha
    obtain ⟨c, rfl⟩ := ha
    simp only [map_mul, map_sub, map_pow, aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
      map_one]
    rw [hcurve u, zero_mul])
  have hχ : ∀ u (q : MvPolynomial (Fin 2) ℂ),
      χ u (Ideal.Quotient.mk _ q) = eval ![Xu u, Yu u] q := by
    intro u q
    simp [χ, Ideal.Quotient.liftₐ_apply, coe_aeval_eq_eval]
  -- for u ≠ 0 with 1 - u³ ≠ 0, χ u factors through B with s ↦ 1/u
  have hfac : ∀ u : ℂ, u ≠ 0 → 1 - u ^ 3 ≠ 0 →
      (p.eval₂ (χ u : A →+* ℂ) (1 / u)) = 0 := by
    intro u hu hu3
    let ψ₀ : MvPolynomial (Fin 3) ℂ →ₐ[ℂ] ℂ := aeval ![Xu u, Yu u, 1 / u]
    have hψ₀ : ∀ a ∈ Ideal.span {(X 0 - X 1 * X 2 : MvPolynomial (Fin 3) ℂ),
        X 1 - X 2 ^ 2 * (X 0 - 1)}, ψ₀ a = 0 := by
      intro a ha
      refine Submodule.span_induction ?_ (by simp) (fun _ _ _ _ h1 h2 => by rw [map_add, h1, h2, add_zero])
        (fun c _ _ h1 => by rw [smul_eq_mul, map_mul, h1, mul_zero]) ha
      intro g hg
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
      rcases hg with rfl | rfl
      · simp only [ψ₀, map_sub, map_mul, aeval_X]
        simp [Xu, Yu]; field_simp; (try ring)
      · simp only [ψ₀, map_sub, map_mul, map_pow, map_one, aeval_X]
        simp [Xu, Yu]; field_simp; (try ring)
    let ψ : B →ₐ[ℂ] ℂ := Ideal.Quotient.liftₐ _ ψ₀ hψ₀
    have hX0 : ψ (φ (Ideal.Quotient.mk _ (X 0))) = χ u (Ideal.Quotient.mk _ (X 0)) := by
      rw [hχ, hφx]; show ψ₀ (X 0) = _; simp [ψ₀]
    have hX1 : ψ (φ (Ideal.Quotient.mk _ (X 1))) = χ u (Ideal.Quotient.mk _ (X 1)) := by
      rw [hχ, hφy]; show ψ₀ (X 1) = _; simp [ψ₀]
    have key : ∀ a : A, ψ (φ a) = χ u a := by
      have hext : (ψ.comp φ) = χ u := by
        apply Ideal.Quotient.algHom_ext
        apply MvPolynomial.algHom_ext
        intro i
        fin_cases i
        · exact hX0
        · exact hX1
      intro a
      rw [← hext]; rfl
    have hs : ψ sB = 1 / u := by
      show ψ₀ (X 2) = _; simp [ψ₀]
    calc p.eval₂ (χ u : A →+* ℂ) (1 / u)
        = p.eval₂ ((ψ : B →+* ℂ).comp (φ : A →+* B)) (ψ sB) := by
          rw [hs]; congr 1; exact RingHom.ext fun a => (key a).symm
      _ = ψ (p.eval₂ (φ : A →+* B) sB) := (Polynomial.hom_eval₂ _ _ _ _).symm
      _ = 0 := by rw [hps, map_zero]
  -- the continuous function F
  set d := p.natDegree with hd
  let F : ℂ → ℂ := fun u => ∑ i ∈ Finset.range (d + 1), χ u (p.coeff i) * u ^ (d - i)
  have hF0 : F 0 = 1 := by
    simp only [F]
    rw [Finset.sum_eq_single d]
    · rw [show p.coeff d = 1 from hp.coeff_natDegree, map_one]; simp
    · intro i hi hid
      have : 0 < d - i := by
        have := Finset.mem_range.1 hi; omega
      simp [zero_pow this.ne']
    · intro h; exact absurd (Finset.self_mem_range_succ d) h
  have hFu : ∀ u : ℂ, u ≠ 0 → 1 - u ^ 3 ≠ 0 → F u = 0 := by
    intro u hu hu3
    have h1 := hfac u hu hu3
    rw [Polynomial.eval₂_eq_sum_range] at h1
    have : F u = u ^ d * ∑ i ∈ Finset.range (p.natDegree + 1),
        (χ u : A →+* ℂ) (p.coeff i) * (1 / u) ^ i := by
      simp only [F, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      have hi' : i ≤ d := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
      have : u ^ d = u ^ (d - i) * u ^ i := by rw [← pow_add, Nat.sub_add_cancel hi']
      rw [this, one_div, inv_pow]
      field_simp
      rfl
    rw [this, h1, mul_zero]
  have hterm : ∀ i, ContinuousAt (fun u => χ u (p.coeff i) * u ^ (d - i)) 0 := by
    intro i
    apply ContinuousAt.mul _ (continuousAt_id.pow _)
    obtain ⟨q, hq⟩ := Ideal.Quotient.mk_surjective (p.coeff i)
    have : (fun u => χ u (p.coeff i)) = fun u => eval ![Xu u, Yu u] q := by
      funext u; rw [← hq, hχ]
    rw [this]
    have hne : (1 : ℂ) - 0 ^ 3 ≠ 0 := by norm_num
    have hX : ContinuousAt Xu 0 :=
      continuousAt_const.div (continuousAt_const.sub (continuousAt_id.pow 3)) hne
    have hY : ContinuousAt Yu 0 :=
      continuousAt_id.div (continuousAt_const.sub (continuousAt_id.pow 3)) hne
    have hv : ContinuousAt (fun u => ![Xu u, Yu u]) 0 := by
      rw [continuousAt_pi]
      intro j
      fin_cases j
      · exact hX
      · exact hY
    exact (MvPolynomial.continuous_eval q).continuousAt.comp hv
  have hcont : ContinuousAt F 0 := tendsto_finsetSum _ (fun i _ => (hterm i).tendsto)
  -- F is 0 near 0 (punctured), but F 0 = 1
  have hev : ∀ᶠ u in 𝓝[≠] (0 : ℂ), F u = 0 := by
    have h3 : ∀ᶠ u in 𝓝 (0 : ℂ), 1 - u ^ 3 ≠ 0 :=
      (continuousAt_const.sub (continuousAt_id.pow 3)).eventually_ne (by norm_num)
    filter_upwards [nhdsWithin_le_nhds h3, self_mem_nhdsWithin] with u h3u hu
    exact hFu u hu h3u
  have hlim : Tendsto F (𝓝[≠] (0 : ℂ)) (𝓝 1) := by
    rw [← hF0]; exact hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hlim0 : Tendsto F (𝓝[≠] (0 : ℂ)) (𝓝 0) := tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm)
  exact one_ne_zero (tendsto_nhds_unique hlim hlim0)
