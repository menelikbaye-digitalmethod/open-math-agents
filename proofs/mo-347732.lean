import OMAStatements.S_mo_347732

/-!
Proof of MathOverflow 347732, following the construction in Pietro Majer's comment on the question.

Take `E = ℓ¹(ℕ, 𝕜)` with `𝕜 = ℝ` or `ℂ`, its unit vectors `e n`, and a free ultrafilter `U` on `ℕ`.
For a continuous linear functional `L` on `E`, let `Φ L` be the limit of `L (e n)` along `U`. The
limit exists because `‖L (e n)‖ ≤ ‖L‖` and closed balls of `𝕜` are compact. `Φ` is a continuous
linear functional on the dual `E →L[𝕜] 𝕜`, of norm at most `1`. The derivation is
`D f x = Φ (fderiv 𝕜 f x)`: `D f` is smooth because `fderiv 𝕜 f` is, `D` is linear because
`fderiv` is, and the Leibniz rule comes from the product rule for `fderiv`.
Suppose that `D` came from a vector field `H`. Testing on the continuous linear functionals `f = L`
gives `Φ L = L (H 0)` for every `L`. The coordinate functionals have `Φ = 0`, so `H 0 = 0`. The
summation functional has `Φ = 1`, so `1 = ∑ (H 0) = 0`, a contradiction.
-/

open scoped ContDiff Topology
open Filter

namespace OMA.MO347732

/-- The Banach space `ℓ¹(ℕ, 𝕜)`. -/
abbrev L1 (𝕜 : Type) [RCLike 𝕜] : Type := lp (fun _ : ℕ => 𝕜) 1

/-- The unit vectors of `ℓ¹(ℕ, 𝕜)`. -/
noncomputable def e (𝕜 : Type) [RCLike 𝕜] (n : ℕ) : L1 𝕜 := lp.single 1 n (1 : 𝕜)

/-- A free ultrafilter on `ℕ`. -/
noncomputable def U : Ultrafilter ℕ := Filter.hyperfilter ℕ

/-- The algebra `C^∞(ℓ¹)` of the statement. -/
noncomputable abbrev A (𝕜 : Type) [RCLike 𝕜] := OMA.S_mo_347732.smoothFunctions 𝕜 (L1 𝕜)

variable {𝕜 : Type} [RCLike 𝕜]

theorem norm_e (n : ℕ) : ‖e 𝕜 n‖ = 1 := by
  rw [e, lp.norm_single zero_lt_one, norm_one]

/-- A bounded sequence of scalars converges along `U`. -/
theorem tendsto_limUnder_U {u : ℕ → 𝕜} {C : ℝ} (hu : ∀ n, ‖u n‖ ≤ C) :
    Tendsto u (U : Filter ℕ) (𝓝 (limUnder (U : Filter ℕ) u)) := by
  apply tendsto_nhds_limUnder
  obtain ⟨x, -, hx⟩ := (isCompact_closedBall (0 : 𝕜) C).ultrafilter_le_nhds (U.map u) (by
    rw [le_principal_iff, Ultrafilter.mem_coe, Ultrafilter.mem_map]
    exact Filter.univ_mem' (fun n => by simpa using hu n))
  exact ⟨x, by rwa [Ultrafilter.coe_map] at hx⟩

/-- The value at `L` of the bidual functional `Φ`: the `U`-limit of `L (e n)`. -/
noncomputable def phiFun (L : L1 𝕜 →L[𝕜] 𝕜) : 𝕜 :=
  limUnder (U : Filter ℕ) (fun n => L (e 𝕜 n))

theorem norm_apply_e_le (L : L1 𝕜 →L[𝕜] 𝕜) (n : ℕ) : ‖L (e 𝕜 n)‖ ≤ ‖L‖ := by
  simpa [norm_e] using L.le_opNorm (e 𝕜 n)

theorem tendsto_phiFun (L : L1 𝕜 →L[𝕜] 𝕜) :
    Tendsto (fun n => L (e 𝕜 n)) (U : Filter ℕ) (𝓝 (phiFun L)) :=
  tendsto_limUnder_U (norm_apply_e_le L)

theorem phiFun_eq {L : L1 𝕜 →L[𝕜] 𝕜} {a : 𝕜}
    (h : Tendsto (fun n => L (e 𝕜 n)) (U : Filter ℕ) (𝓝 a)) : phiFun L = a :=
  tendsto_nhds_unique (tendsto_phiFun L) h

/-- The continuous linear functional `Φ` on the dual of `ℓ¹(ℕ, 𝕜)`. -/
noncomputable def phi : (L1 𝕜 →L[𝕜] 𝕜) →L[𝕜] 𝕜 :=
  LinearMap.mkContinuous
    { toFun := phiFun
      map_add' := fun L₁ L₂ => phiFun_eq ((tendsto_phiFun L₁).add (tendsto_phiFun L₂))
      map_smul' := fun c L => phiFun_eq ((tendsto_phiFun L).const_smul c) }
    1 (fun L => by
      rw [one_mul]
      exact le_of_tendsto' ((continuous_norm.tendsto _).comp (tendsto_phiFun L))
        (norm_apply_e_le L))

theorem phi_apply (L : L1 𝕜 →L[𝕜] 𝕜) : phi L = phiFun L := rfl

/-- `Φ` vanishes on every coordinate functional. -/
theorem phi_eval (k : ℕ) : phi (lp.evalCLM 𝕜 (fun _ : ℕ => 𝕜) 1 k) = 0 := by
  rw [phi_apply]
  apply phiFun_eq
  apply tendsto_const_nhds.congr'
  have hk : ∀ᶠ n in (U : Filter ℕ), n ≠ k :=
    Filter.hyperfilter_le_cofinite (Filter.eventually_cofinite_ne k)
  filter_upwards [hk] with n hn
  change (0 : 𝕜) = (e 𝕜 n : ℕ → 𝕜) k
  rw [e, lp.coeFn_single, Pi.single_apply, if_neg (Ne.symm hn)]

/-- `Φ` is `1` on the summation functional. -/
theorem phi_tsum : phi (lp.tsumCLM 𝕜 ℕ 𝕜) = 1 := by
  rw [phi_apply]
  apply phiFun_eq
  apply tendsto_const_nhds.congr'
  filter_upwards with n
  rw [lp.tsumCLM_apply, e, lp.coeFn_single, tsum_pi_single]

theorem mem_A {f : L1 𝕜 → 𝕜} (hf : ContDiff 𝕜 ∞ f) : f ∈ A 𝕜 := hf

theorem contDiff_of_mem (f : A 𝕜) : ContDiff 𝕜 ∞ (f : L1 𝕜 → 𝕜) := f.2

theorem differentiableAt_of_mem (f : A 𝕜) (x : L1 𝕜) :
    DifferentiableAt 𝕜 (f : L1 𝕜 → 𝕜) x :=
  (contDiff_infty_iff_fderiv.1 (contDiff_of_mem f)).1 x

theorem contDiff_phi_fderiv (f : A 𝕜) :
    ContDiff 𝕜 ∞ (fun x => phi (fderiv 𝕜 (f : L1 𝕜 → 𝕜) x)) :=
  (phi (𝕜 := 𝕜)).contDiff.comp (contDiff_infty_iff_fderiv.1 (contDiff_of_mem f)).2

/-- The linear map `f ↦ (x ↦ Φ (fderiv 𝕜 f x))` on `C^∞(ℓ¹)`. -/
noncomputable def Dlin : A 𝕜 →ₗ[𝕜] A 𝕜 where
  toFun f := ⟨fun x => phi (fderiv 𝕜 (f : L1 𝕜 → 𝕜) x), mem_A (contDiff_phi_fderiv f)⟩
  map_add' f g := by
    apply Subtype.ext
    funext x
    change phi (fderiv 𝕜 ((f : L1 𝕜 → 𝕜) + (g : L1 𝕜 → 𝕜)) x) =
      phi (fderiv 𝕜 (f : L1 𝕜 → 𝕜) x) + phi (fderiv 𝕜 (g : L1 𝕜 → 𝕜) x)
    rw [fderiv_add (differentiableAt_of_mem f x) (differentiableAt_of_mem g x), map_add]
  map_smul' c f := by
    apply Subtype.ext
    funext x
    change phi (fderiv 𝕜 (c • (f : L1 𝕜 → 𝕜)) x) = c * phi (fderiv 𝕜 (f : L1 𝕜 → 𝕜) x)
    rw [fderiv_const_smul (differentiableAt_of_mem f x), map_smul, smul_eq_mul]

/-- The derivation `D f x = Φ (fderiv 𝕜 f x)` of `C^∞(ℓ¹)`. -/
noncomputable def D : Derivation 𝕜 (A 𝕜) (A 𝕜) :=
  Derivation.mk' Dlin (fun f g => by
    apply Subtype.ext
    funext x
    change phi (fderiv 𝕜 ((f : L1 𝕜 → 𝕜) * (g : L1 𝕜 → 𝕜)) x) =
      (f : L1 𝕜 → 𝕜) x * phi (fderiv 𝕜 (g : L1 𝕜 → 𝕜) x) +
        (g : L1 𝕜 → 𝕜) x * phi (fderiv 𝕜 (f : L1 𝕜 → 𝕜) x)
    rw [fderiv_mul (differentiableAt_of_mem f x) (differentiableAt_of_mem g x), map_add,
      map_smul, map_smul, smul_eq_mul, smul_eq_mul])

/-- `D` does not arise from any vector field, smooth or not. -/
theorem not_arises : ¬ OMA.S_mo_347732.ArisesFromVectorField (D (𝕜 := 𝕜)) := by
  rintro ⟨H, -, hH⟩
  have key : ∀ L : L1 𝕜 →L[𝕜] 𝕜, phi L = L (H 0) := by
    intro L
    have h := hH ⟨L, mem_A L.contDiff⟩ 0
    change phi (fderiv 𝕜 (L : L1 𝕜 → 𝕜) 0) = fderiv 𝕜 (L : L1 𝕜 → 𝕜) 0 (H 0) at h
    rwa [ContinuousLinearMap.fderiv] at h
  have hv : H 0 = 0 := by
    apply lp.ext
    funext k
    have h := key (lp.evalCLM 𝕜 (fun _ : ℕ => 𝕜) 1 k)
    rw [phi_eval] at h
    exact h.symm
  have h := key (lp.tsumCLM 𝕜 ℕ 𝕜)
  rw [phi_tsum, hv, map_zero] at h
  exact one_ne_zero h

theorem exists_for (𝕜 : Type) [RCLike 𝕜] : OMA.S_mo_347732.ExistsNonVectorFieldDerivation 𝕜 :=
  ⟨L1 𝕜, inferInstance, inferInstance, inferInstance, D, not_arises⟩

end OMA.MO347732

theorem OMA.solution : type_of% @OMA.S_mo_347732.main :=
  ⟨OMA.MO347732.exists_for ℝ, OMA.MO347732.exists_for ℂ⟩
