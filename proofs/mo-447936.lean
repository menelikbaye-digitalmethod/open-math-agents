import OMAStatements.S_mo_447936

open scoped ContDiff

namespace OMA.P_mo_447936

open OMA.S_mo_447936 Filter Topology

/-- The space `ℝ¹`. -/
abbrev E1 : Type := EuclideanSpace ℝ (Fin 1)

/-- The points of the open set `U = ℝ¹`. -/
abbrev Pt : Type := (Set.univ : Set E1)

/-- The continuous real functions on `U = ℝ¹`. -/
abbrev C1 : Type := C(Pt, ℝ)

theorem analytic_le_smooth {n : ℕ} (U : Set (EuclideanSpace ℝ (Fin n))) :
    analyticFunctions U ≤ smoothFunctions U := by
  intro f hf
  obtain ⟨g, hg, e⟩ := hf
  exact ⟨g, fun x hx => (hg x hx).contDiffAt.contDiffWithinAt, e⟩

theorem coord_analytic : AnalyticOnNhd ℝ (fun y : E1 => y 0) Set.univ := by
  intro y _
  exact (EuclideanSpace.proj (0 : Fin 1) : E1 →L[ℝ] ℝ).analyticAt y

theorem quot_analytic (c : ℝ) (hc : 0 < c) :
    AnalyticOnNhd ℝ (fun y : E1 => y 0 / (y 0 ^ 2 + c)) Set.univ := by
  refine AnalyticOnNhd.div coord_analytic ?_ ?_
  · exact (coord_analytic.pow 2).add analyticOnNhd_const
  · intro y _
    positivity

/-- A function analytic on all of `ℝ¹`, as a continuous function on `U`. -/
def mkC (g : E1 → ℝ) (h : AnalyticOnNhd ℝ g Set.univ) : C1 :=
  ⟨fun y => g y.1, (continuousOn_univ.mp h.continuousOn).comp continuous_subtype_val⟩

theorem mkC_mem (g : E1 → ℝ) (h : AnalyticOnNhd ℝ g Set.univ) :
    mkC g h ∈ analyticFunctions (Set.univ : Set E1) := ⟨g, h, fun _ => rfl⟩

/-- The coordinate function `x`. -/
def Xc : C1 := mkC (fun y => y 0) coord_analytic

/-- The generator `x ^ 2`. -/
def Pc : C1 := mkC (fun y => y 0 * y 0) (coord_analytic.mul coord_analytic)

/-- The function `x / (x ^ 2 + d ^ 2)` with `d = 1 / (k + 1)`. -/
noncomputable def Gc (k : ℕ) : C1 :=
  mkC _ (quot_analytic ((1 / ((k : ℝ) + 1)) ^ 2) (by positivity))

theorem Xc_mem : Xc ∈ analyticFunctions (Set.univ : Set E1) := mkC_mem _ _

theorem Pc_mem : Pc ∈ analyticFunctions (Set.univ : Set E1) := mkC_mem _ _

theorem Gc_mem (k : ℕ) : Gc k ∈ analyticFunctions (Set.univ : Set E1) := mkC_mem _ _

theorem Xc_apply (y : Pt) : Xc y = y.1 0 := rfl

theorem Pc_apply (y : Pt) : Pc y = y.1 0 * y.1 0 := rfl

theorem Gc_apply (k : ℕ) (y : Pt) :
    Gc k y = y.1 0 / (y.1 0 ^ 2 + (1 / ((k : ℝ) + 1)) ^ 2) := rfl

/-- The key estimate: `|t - t / (t ^ 2 + d ^ 2) * t ^ 2| ≤ d / 2`. -/
theorem est (t d : ℝ) (hd : 0 < d) : |t - t / (t ^ 2 + d ^ 2) * (t * t)| ≤ d / 2 := by
  have hpos : 0 < t ^ 2 + d ^ 2 := by positivity
  have e : t - t / (t ^ 2 + d ^ 2) * (t * t) = t * d ^ 2 / (t ^ 2 + d ^ 2) := by
    field_simp
    ring
  have h2 : d * |t| ^ 2 = d * t ^ 2 := by rw [sq_abs]
  rw [e, abs_div, abs_of_pos hpos, div_le_iff₀ hpos, abs_mul, abs_of_pos (pow_pos hd 2)]
  nlinarith [mul_nonneg hd.le (sq_nonneg (|t| - d)), h2]

/-- `(x / (x ^ 2 + d_k ^ 2)) * x ^ 2` tends to `x` uniformly on `ℝ`, hence uniformly on compacta. -/
theorem tendsto_G : Tendsto (fun k : ℕ => Gc k * Pc) atTop (𝓝 Xc) := by
  rw [ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn]
  intro K _
  refine TendstoUniformly.tendstoUniformlyOn ?_
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
  filter_upwards [Filter.eventually_ge_atTop N] with k hk y
  have hd : 0 < 1 / ((k : ℝ) + 1) := by positivity
  have hle : 1 / ((k : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hk 1)
  have h1 := est (y.1 0) (1 / ((k : ℝ) + 1)) hd
  rw [Real.dist_eq, ContinuousMap.mul_apply, Xc_apply, Pc_apply, Gc_apply]
  linarith

/-- The path `t ↦ t • e₀` in `ℝ¹`. -/
noncomputable def gam (t : ℝ) : Pt :=
  ⟨t • EuclideanSpace.single (0 : Fin 1) (1 : ℝ), Set.mem_univ _⟩

theorem gam_coord (t : ℝ) : (gam t).1 0 = t := by simp [gam]

theorem gam_continuous : Continuous gam :=
  Continuous.subtype_mk (continuous_id.smul continuous_const) _

/-- No continuous function `a` satisfies `a * x ^ 2 = x`: it would be `1 / x` off `0`. -/
theorem no_quotient (a : C1) : a * Pc ≠ Xc := by
  intro ha
  have key : ∀ t : ℝ, a (gam t) * (t * t) = t := by
    intro t
    have := congrArg (fun f : C1 => f (gam t)) ha
    simp only [ContinuousMap.mul_apply, Xc_apply, Pc_apply, gam_coord] at this
    exact this
  set h : ℝ → ℝ := fun t => a (gam t) with hdef
  have hcont : Continuous h := a.continuous.comp gam_continuous
  have heq : ∀ t : ℝ, 0 < t → h t = t⁻¹ := by
    intro t ht
    have h1 : h t * t = 1 := mul_right_cancel₀ ht.ne' (by linear_combination key t)
    exact eq_inv_of_mul_eq_one_left h1
  have h_top : Tendsto h (𝓝[>] 0) atTop := by
    refine tendsto_inv_nhdsGT_zero.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (heq t ht).symm
  have h_nhds : Tendsto h (𝓝[>] 0) (𝓝 (h 0)) :=
    (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  exact not_tendsto_nhds_of_tendsto_atTop h_top _ h_nhds

/-- The core: in any subalgebra `R` of `C(ℝ¹, ℝ)` that contains `x`, `x ^ 2` and all the `Gc k`,
the principal ideal `(x ^ 2)` is not closed for the compact-open topology. -/
theorem not_closed (R : Subalgebra ℝ C1) (hX : Xc ∈ R) (hP : Pc ∈ R) (hG : ∀ k : ℕ, Gc k ∈ R) :
    ¬ IsClosed ((Ideal.span (({⟨Pc, hP⟩} : Finset R) : Set R) : Ideal R) : Set R) := by
  intro hcl
  have hmem : ∀ k : ℕ, (⟨Gc k, hG k⟩ : R) * ⟨Pc, hP⟩ ∈
      Ideal.span (({⟨Pc, hP⟩} : Finset R) : Set R) :=
    fun k => Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))
  have hcl' : (⟨Xc, hX⟩ : R) ∈
      closure ((Ideal.span (({⟨Pc, hP⟩} : Finset R) : Set R) : Ideal R) : Set R) :=
    mem_closure_of_tendsto (f := fun k : ℕ => (⟨Gc k, hG k⟩ : R) * ⟨Pc, hP⟩) (b := atTop)
      (tendsto_subtype_rng.mpr tendsto_G) (Filter.Eventually.of_forall hmem)
  rw [hcl.closure_eq, SetLike.mem_coe, Finset.coe_singleton, Ideal.mem_span_singleton'] at hcl'
  obtain ⟨a, ha⟩ := hcl'
  exact no_quotient a.1 (congrArg Subtype.val ha)

/-- The case `R = ` real analytic functions of `main` fails. -/
theorem analytic_case_fails :
    ¬ ∀ S : Finset (analyticFunctions (Set.univ : Set E1)),
      (∀ f ∈ S, (f : C1) ∈ analyticFunctions (Set.univ : Set E1)) →
      IsClosed ((Ideal.span (S : Set (analyticFunctions (Set.univ : Set E1))) :
        Ideal (analyticFunctions (Set.univ : Set E1))) : Set (analyticFunctions (Set.univ : Set E1))) := by
  intro h
  have h1 := h {⟨Pc, Pc_mem⟩} (fun f _ => f.2)
  have h2 := not_closed (analyticFunctions (Set.univ : Set E1)) Xc_mem Pc_mem Gc_mem
  exact h2 h1

end OMA.P_mo_447936

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_447936.main) := by
  intro h
  have h1 := h 1 Set.univ isOpen_univ (OMA.S_mo_447936.analyticFunctions Set.univ) (Or.inr rfl)
  exact OMA.P_mo_447936.analytic_case_fails h1
