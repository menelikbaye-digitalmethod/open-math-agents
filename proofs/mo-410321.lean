import OMAStatements.S_mo_410321

/-!
# Counterexample to fiber-density of diagonal orbits of irrational grids

We prove `OMA.S_mo_410321.main` for every `d ≥ 2`:
- Take `x₀ := ⟦1⟧` (the standard integer lattice `ℤ^d`),
  `v₀ := (√2, 0, ..., 0)` (`IsIrrationalGrid` via `irrational_sqrt_two`),
  `y₀ := ⟦(1, v₀)⟧ ∈ π⁻¹(x₀)`, and
  `w := ⟦(1, (0, 1/2, 0, ..., 0))⟧ ∈ π⁻¹(x₀)`.
- Define the open set `V₀ := {(g, v) | |(g⁻¹)₁₁ - 1| < 1/4 ∧ |v₁ - 1/2| < 1/4}` in
  `SL(d, ℝ) × ℝ^d`, and saturate it under the continuous right action of `SL(d, ℤ) ⋉ ℤ^d` to
  obtain an open neighborhood `W_Y` of `w` in `Y_d`.
- Any point `(a, a *ᵥ v₀)` (`a = diag(lam) ∈ A`) whose `(γ, m)`-translate lands in `V₀` must
  satisfy `|((γ⁻¹)₁₁ : ℝ) * (lam₁)⁻¹ - 1| < 1/4` (forcing `(γ⁻¹)₁₁ ≥ 1` and `lam₁ > 4/5`) and
  `|lam₁ * (m₁ : ℝ) - 1/2| < 1/4` (forcing `m₁ ≥ 1`, hence `lam₁ * m₁ > 4/5 > 3/4`,
  contradiction). Thus `W_Y` is disjoint from `posDiagOrbit y₀`, so `w ∉ closure (posDiagOrbit y₀)`.
-/

namespace OMA.Mo410321

open Matrix OMA.S_mo_410321

private lemma continuous_entry {d : ℕ} (i j : Fin d) :
    Continuous (fun g : SLReal d => g.1 i j) := by
  have h1 : Continuous (fun g : SLReal d => (g.1 : Fin d → Fin d → ℝ)) := continuous_subtype_val
  exact ((continuous_apply j).comp (continuous_apply i)).comp h1

private lemma continuous_inv_entry {d : ℕ} (i j : Fin d) :
    Continuous (fun g : SLReal d => (g⁻¹).1 i j) := by
  have heq : (fun g : SLReal d => (g⁻¹).1 i j) =
      fun g : SLReal d =>
        ∑ σ : Equiv.Perm (Fin d),
          ((Equiv.Perm.sign σ : ℤ) : ℝ) *
            ∏ k : Fin d, if σ k = j then Pi.single i (1 : ℝ) k else g.1 (σ k) k := by
    funext g
    rw [Matrix.SpecialLinearGroup.coe_inv]
    simp only [Matrix.adjugate_apply, Matrix.det_apply, Matrix.updateRow_apply,
      Units.smul_def, zsmul_eq_mul]
  rw [heq]
  refine continuous_finsetSum _ fun σ _ => continuous_const.mul ?_
  refine continuous_finsetProd _ fun k _ => ?_
  by_cases h : σ k = j
  · simp only [h, ↓reduceIte]; exact continuous_const
  · simp only [h, ↓reduceIte]; exact continuous_entry (σ k) k

private def actRight {d : ℕ} (γ : SLInt d) (m : Fin d → ℤ) :
    SLReal d × (Fin d → ℝ) → SLReal d × (Fin d → ℝ) :=
  fun p => (p.1 * castSL γ, p.2 + p.1.1.mulVec (fun i => (m i : ℝ)))

private lemma continuous_actRight {d : ℕ} (γ : SLInt d) (m : Fin d → ℤ) :
    Continuous (actRight γ m) := by
  refine Continuous.prodMk ?_ ?_
  · refine Continuous.subtype_mk ?_ _
    refine continuous_pi fun i => continuous_pi fun j => ?_
    change Continuous (fun p : SLReal d × (Fin d → ℝ) => (p.1.1 * (castSL γ).1) i j)
    simp only [Matrix.mul_apply]
    exact continuous_finsetSum _ fun k _ =>
      ((continuous_entry i k).comp continuous_fst).mul continuous_const
  · refine continuous_snd.add ?_
    refine continuous_pi fun i => ?_
    simp only [Matrix.mulVec, dotProduct]
    exact continuous_finsetSum _ fun k _ =>
      ((continuous_entry i k).comp continuous_fst).mul continuous_const

private lemma mulVec_intCast_aux {d : ℕ} (γ : SLInt d) (m : Fin d → ℤ) :
    (castSL γ).1.mulVec (fun i => (m i : ℝ)) = fun i => ((γ.1.mulVec m) i : ℝ) := by
  ext i
  have hval : ∀ j, (castSL γ).1 i j = (γ.1 i j : ℝ) := fun _ => rfl
  simp only [Matrix.mulVec, dotProduct, hval, Int.cast_sum, Int.cast_mul]

private lemma actRight_comp {d : ℕ} (γ₁ γ₂ : SLInt d) (m₁ m₂ : Fin d → ℤ)
    (p : SLReal d × (Fin d → ℝ)) :
    actRight γ₂ m₂ (actRight γ₁ m₁ p) = actRight (γ₁ * γ₂) (m₁ + γ₁.1.mulVec m₂) p := by
  apply Prod.ext
  · simp [actRight, map_mul, mul_assoc]
  · change p.2 + p.1.1.mulVec (fun i => (m₁ i : ℝ)) +
        (p.1.1 * (castSL γ₁).1).mulVec (fun i => (m₂ i : ℝ)) =
      p.2 + p.1.1.mulVec (fun i => ((m₁ + γ₁.1.mulVec m₂) i : ℝ))
    have hadd : (fun i => ((m₁ + γ₁.1.mulVec m₂) i : ℝ)) =
        (fun i => (m₁ i : ℝ)) + (castSL γ₁).1.mulVec (fun i => (m₂ i : ℝ)) := by
      ext i; simp [mulVec_intCast_aux]
    rw [hadd, Matrix.mulVec_add, Matrix.mulVec_mulVec]
    abel

private lemma actRight_one_zero {d : ℕ} (p : SLReal d × (Fin d → ℝ)) :
    actRight 1 0 p = p := by
  apply Prod.ext
  · simp [actRight]
  · simp only [actRight]
    have h0 : (fun i : Fin d => ((0 : Fin d → ℤ) i : ℝ)) = 0 := by ext i; simp
    rw [h0, Matrix.mulVec_zero, add_zero]

private lemma inv_of_posDiag {d : ℕ} {a : SLReal d} {lam : Fin d → ℝ}
    (hpos : ∀ i, 0 < lam i) (hdiag : a.1 = Matrix.diagonal lam) :
    (a⁻¹).1 = Matrix.diagonal (fun i => (lam i)⁻¹) := by
  have hmul : a.1 * Matrix.diagonal (fun i => (lam i)⁻¹) = 1 := by
    rw [hdiag, Matrix.diagonal_mul_diagonal]
    have h1 : (fun i => lam i * (lam i)⁻¹) = fun _ => 1 := by
      ext i; exact mul_inv_cancel₀ (hpos i).ne'
    rw [h1, Matrix.diagonal_one]
  have hinv_mul : (a⁻¹).1 * a.1 = 1 := by
    have : (a⁻¹ * a).1 = (1 : SLReal d).1 := congrArg Subtype.val (inv_mul_cancel a)
    exact this
  calc (a⁻¹).1 = (a⁻¹).1 * 1 := (Matrix.mul_one _).symm
    _ = (a⁻¹).1 * (a.1 * Matrix.diagonal (fun i => (lam i)⁻¹)) := by rw [hmul]
    _ = ((a⁻¹).1 * a.1) * Matrix.diagonal (fun i => (lam i)⁻¹) := (Matrix.mul_assoc _ _ _).symm
    _ = Matrix.diagonal (fun i => (lam i)⁻¹) := by rw [hinv_mul, Matrix.one_mul]

private lemma counterexample (d : ℕ) (hd : 2 ≤ d) :
    ∃ (x₀ : UnimodularLattice d) (y₀ : UnimodularGrid d),
      proj y₀ = x₀ ∧ IsIrrationalGrid y₀ ∧ ¬ (proj ⁻¹' {x₀} ⊆ closure (posDiagOrbit y₀)) := by
  let i₀ : Fin d := ⟨0, by omega⟩
  let i₁ : Fin d := ⟨1, by omega⟩
  have hi₀₁ : i₁ ≠ i₀ := by simp [i₀, i₁, Fin.ext_iff]
  let v₀ : Fin d → ℝ := fun i => if i = i₀ then Real.sqrt 2 else 0
  let wVec : Fin d → ℝ := fun i => if i = i₁ then (1 / 2 : ℝ) else 0
  let x₀ : UnimodularLattice d := Quotient.mk (latticeSetoid d) 1
  let y₀ : UnimodularGrid d := Quotient.mk (gridSetoid d) (1, v₀)
  let w : UnimodularGrid d := Quotient.mk (gridSetoid d) (1, wVec)
  refine ⟨x₀, y₀, rfl, ?_, ?_⟩
  · rintro ⟨q, hq⟩
    have hi : v₀ i₀ = (q i₀ : ℝ) := by
      have := congrFun hq i₀
      simpa using this
    simp only [v₀, ↓reduceIte] at hi
    exact irrational_sqrt_two ⟨q i₀, hi.symm⟩
  · intro hsub
    have hw_mem : w ∈ proj ⁻¹' {x₀} := rfl
    have hw_clos : w ∈ closure (posDiagOrbit y₀) := hsub hw_mem
    let V₀ : Set (SLReal d × (Fin d → ℝ)) :=
      {p | |(p.1⁻¹).1 i₁ i₁ - 1| < (1 / 4 : ℝ) ∧ |p.2 i₁ - (1 / 2 : ℝ)| < (1 / 4 : ℝ)}
    have hV₀_open : IsOpen V₀ := by
      refine IsOpen.inter ?_ ?_
      · exact isOpen_lt
          ((((continuous_inv_entry i₁ i₁).comp continuous_fst).sub continuous_const).abs)
          continuous_const
      · exact isOpen_lt
          ((((continuous_apply i₁).comp continuous_snd).sub continuous_const).abs)
          continuous_const
    let W_open : Set (SLReal d × (Fin d → ℝ)) :=
      ⋃ (γ : SLInt d) (m : Fin d → ℤ), actRight γ m ⁻¹' V₀
    have hW_open : IsOpen W_open :=
      isOpen_iUnion fun γ => isOpen_iUnion fun m => hV₀_open.preimage (continuous_actRight γ m)
    have hsat : ∀ p₁ p₂, (gridSetoid d).r p₁ p₂ → p₁ ∈ W_open → p₂ ∈ W_open := by
      intro p₁ p₂ hrel hp₁
      rcases (gridSetoid d).iseqv.symm hrel with ⟨γ₁, m₁, hg₁, hv₁⟩
      have hp₁_eq : p₁ = actRight γ₁ m₁ p₂ := Prod.ext hg₁ hv₁
      rw [hp₁_eq] at hp₁
      rcases Set.mem_iUnion.mp hp₁ with ⟨γ₂, hγ₂⟩
      rcases Set.mem_iUnion.mp hγ₂ with ⟨m₂, hm₂⟩
      refine Set.mem_iUnion.mpr ⟨γ₁ * γ₂, Set.mem_iUnion.mpr ⟨m₁ + γ₁.1.mulVec m₂, ?_⟩⟩
      change actRight (γ₁ * γ₂) (m₁ + γ₁.1.mulVec m₂) p₂ ∈ V₀
      rw [← actRight_comp]
      exact hm₂
    let W_Y : Set (UnimodularGrid d) := Quotient.mk (gridSetoid d) '' W_open
    have hpre : Quotient.mk (gridSetoid d) ⁻¹' W_Y = W_open := by
      ext p
      constructor
      · rintro ⟨q, hq, hqp⟩
        exact hsat q p (Quotient.exact hqp) hq
      · intro hp
        exact ⟨p, hp, rfl⟩
    have hWY_open : IsOpen W_Y :=
      isOpen_coinduced.mpr (by
        change IsOpen (Quotient.mk (gridSetoid d) ⁻¹' W_Y)
        rwa [hpre])
    have hw_WY : w ∈ W_Y := by
      refine ⟨(1, wVec), ?_, rfl⟩
      refine Set.mem_iUnion.mpr ⟨1, Set.mem_iUnion.mpr ⟨0, ?_⟩⟩
      change actRight 1 0 (1, wVec) ∈ V₀
      rw [actRight_one_zero]
      constructor
      · simp
      · simp [wVec]
    rcases mem_closure_iff.mp hw_clos W_Y hWY_open hw_WY with ⟨z, hzW, a, ⟨lam, hpos, hdiag⟩, rfl⟩
    have ha_mem : (a, a.1.mulVec v₀) ∈ W_open := by
      rw [← hpre, Set.mem_preimage]
      have hsmul : smulGrid a y₀ = Quotient.mk (gridSetoid d) (a, a.1.mulVec v₀) := by
        simp [smulGrid, y₀]
      rwa [← hsmul]
    rcases Set.mem_iUnion.mp ha_mem with ⟨γ, hγ⟩
    rcases Set.mem_iUnion.mp hγ with ⟨m, hm⟩
    rcases hm with ⟨hg_lt, hv_lt⟩
    -- Extract lower bound `4 / 5 < lam i₁` from `|((a * castSL γ)⁻¹).1 i₁ i₁ - 1| < 1 / 4`
    have hinv_entry : ((a * castSL γ)⁻¹).1 i₁ i₁ = ((γ⁻¹).1 i₁ i₁ : ℝ) * (lam i₁)⁻¹ := by
      have h1 : (a * castSL γ)⁻¹ = castSL γ⁻¹ * a⁻¹ := by
        rw [_root_.mul_inv_rev, map_inv]
      rw [h1]
      change ((castSL γ⁻¹).1 * (a⁻¹).1) i₁ i₁ = _
      rw [inv_of_posDiag hpos hdiag, Matrix.mul_diagonal]
      rfl
    simp only [actRight] at hg_lt
    rw [hinv_entry] at hg_lt
    have hg_bounds := abs_lt.mp hg_lt
    have hlam_pos : 0 < lam i₁ := hpos i₁
    have hinv_pos : 0 < (lam i₁)⁻¹ := inv_pos.mpr hlam_pos
    have hγ_pos_real : (0 : ℝ) < ((γ⁻¹).1 i₁ i₁ : ℝ) := by
      by_contra hle
      push Not at hle
      have : ((γ⁻¹).1 i₁ i₁ : ℝ) * (lam i₁)⁻¹ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hle hinv_pos.le
      linarith
    have hγ_ge_one_int : (1 : ℤ) ≤ (γ⁻¹).1 i₁ i₁ := Int.cast_pos.mp hγ_pos_real
    have hγ_ge_one : (1 : ℝ) ≤ ((γ⁻¹).1 i₁ i₁ : ℝ) := by exact_mod_cast hγ_ge_one_int
    have hinv_lt : (lam i₁)⁻¹ < 5 / 4 := by
      have : (lam i₁)⁻¹ ≤ ((γ⁻¹).1 i₁ i₁ : ℝ) * (lam i₁)⁻¹ := by
        simpa using mul_le_mul_of_nonneg_right hγ_ge_one hinv_pos.le
      linarith
    have hlam_gt : (4 / 5 : ℝ) < lam i₁ := by
      have hmul : lam i₁ * (lam i₁)⁻¹ < lam i₁ * (5 / 4) := mul_lt_mul_of_pos_left hinv_lt hlam_pos
      rw [mul_inv_cancel₀ hlam_pos.ne'] at hmul
      linarith
    -- Extract contradiction from `|v i₁ - 1 / 2| < 1 / 4` where `v i₁ = lam i₁ * (m i₁ : ℝ)`
    have hv_entry : (actRight γ m (a, a.1.mulVec v₀)).2 i₁ = lam i₁ * (m i₁ : ℝ) := by
      simp only [actRight, Pi.add_apply, hdiag, Matrix.mulVec_diagonal, v₀, hi₀₁, ↓reduceIte,
        mul_zero, zero_add]
    rw [hv_entry] at hv_lt
    have hv_bounds := abs_lt.mp hv_lt
    have hm_pos_real : (0 : ℝ) < (m i₁ : ℝ) := by
      by_contra hle
      push Not at hle
      have : lam i₁ * (m i₁ : ℝ) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hlam_pos.le hle
      linarith
    have hm_ge_one_int : (1 : ℤ) ≤ m i₁ := Int.cast_pos.mp hm_pos_real
    have hm_ge_one : (1 : ℝ) ≤ (m i₁ : ℝ) := by exact_mod_cast hm_ge_one_int
    have hprod_ge : lam i₁ ≤ lam i₁ * (m i₁ : ℝ) := by
      simpa using mul_le_mul_of_nonneg_left hm_ge_one hlam_pos.le
    linarith

end OMA.Mo410321

theorem OMA.solution : type_of% @OMA.S_mo_410321.main :=
  OMA.Mo410321.counterexample
