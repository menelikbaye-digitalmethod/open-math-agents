import OMAStatements.S_wp_hilbert_s_sixteenth_problem

/-!
Reduction of Hilbert's sixteenth problem (second part, existence of finite uniform bounds H(n)
on the number of limit cycles of planar polynomial vector fields of degree at most n) into the
quadratic case (n = 2, existence of H(2)) and the higher-degree case (3 <= n, existence of H(n)).

Unconditional results established before splitting:
1. Exact affine normal form eval_eq_affine_of_totalDegree_le_one for bivariate real polynomials
   of total degree at most 1.
2. Period-fundamental-domain reduction periodic_exists_Icc showing that every T-periodic map on R
   (0 < T) takes its full range on the compact interval [0, T].
3. Period-averaging equilibrium identity affine_mean_coord_zero via the Fundamental Theorem of
   Calculus on [0, T], proving that the time-average m of any T-periodic solution of an affine
   planar system is a stationary point of the vector field.
4. Radial dilation perturbation around m proving no_limitCycle_of_totalDegree_le_one: every
   planar polynomial system with P.totalDegree <= 1 and Q.totalDegree <= 1 has zero limit cycles,
   unconditionally establishing H(0) = 0 and H(1) = 0 and restricting all higher-degree cases
   to systems with 2 <= max P.totalDegree Q.totalDegree.
-/

-- Credit: @jarrettbranch

open OMA.S_wp_hilbert_s_sixteenth_problem

namespace OMA.R_wp_hilbert_s_sixteenth_problem_R1

private lemma eval_eq_affine_of_totalDegree_le_one {p : MvPolynomial (Fin 2) ℝ}
    (hp : p.totalDegree ≤ 1) (x y : ℝ) :
    MvPolynomial.eval ![x, y] p =
      p.coeff 0 + p.coeff (Finsupp.single 0 1) * x + p.coeff (Finsupp.single 1 1) * y := by
  let d₀ : Fin 2 →₀ ℕ := 0
  let d₁ : Fin 2 →₀ ℕ := Finsupp.single 0 1
  let d₂ : Fin 2 →₀ ℕ := Finsupp.single 1 1
  have hd01 : d₀ ≠ d₁ := by
    intro h
    have h0 := Finsupp.ext_iff.mp h 0
    simp [d₀, d₁] at h0
  have hd02 : d₀ ≠ d₂ := by
    intro h
    have h1 := Finsupp.ext_iff.mp h 1
    simp [d₀, d₂] at h1
  have hd12 : d₁ ≠ d₂ := by
    intro h
    have h0 := Finsupp.ext_iff.mp h 0
    simp [d₁, d₂] at h0
  have hsub : p.support ⊆ ({d₀, d₁, d₂} : Finset (Fin 2 →₀ ℕ)) := by
    intro d hd
    have hdeg : (d.sum fun _ e => e) ≤ 1 := le_trans (MvPolynomial.le_totalDegree hd) hp
    have hsum2 : d 0 + d 1 ≤ 1 := by
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at hdeg
      exact hdeg
    simp only [Finset.mem_insert, Finset.mem_singleton]
    have hcases : (d 0 = 0 ∧ d 1 = 0) ∨ (d 0 = 1 ∧ d 1 = 0) ∨ (d 0 = 0 ∧ d 1 = 1) := by
      omega
    rcases hcases with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩
    · left
      ext i
      fin_cases i
      · simpa [d₀] using h0
      · simpa [d₀] using h1
    · right; left
      ext i
      fin_cases i
      · simpa [d₁] using h0
      · simpa [d₁] using h1
    · right; right
      ext i
      fin_cases i
      · simpa [d₂] using h0
      · simpa [d₂] using h1
  rw [MvPolynomial.eval_eq']
  have hexpand : ∑ d ∈ p.support, p.coeff d * ∏ i : Fin 2, (![x, y] i) ^ d i =
      ∑ d ∈ ({d₀, d₁, d₂} : Finset (Fin 2 →₀ ℕ)),
        p.coeff d * ∏ i : Fin 2, (![x, y] i) ^ d i := by
    refine Finset.sum_subset hsub fun d _ hnot => ?_
    rw [MvPolynomial.notMem_support_iff.mp hnot, zero_mul]
  rw [hexpand]
  have hmem0 : d₀ ∉ ({d₁, d₂} : Finset (Fin 2 →₀ ℕ)) := by simp [hd01, hd02]
  have hmem1 : d₁ ∉ ({d₂} : Finset (Fin 2 →₀ ℕ)) := by simp [hd12]
  rw [Finset.sum_insert hmem0, Finset.sum_insert hmem1, Finset.sum_singleton]
  have hs01 : (Finsupp.single (0 : Fin 2) (1 : ℕ)) 1 = 0 :=
    Finsupp.single_eq_of_ne (by decide)
  have hs10 : (Finsupp.single (1 : Fin 2) (1 : ℕ)) 0 = 0 :=
    Finsupp.single_eq_of_ne (by decide)
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, d₀, d₁, d₂, Finsupp.coe_zero, Pi.zero_apply,
    Finsupp.single_eq_same, hs01, hs10]
  ring

private lemma periodic_int_mul {α : Type} {γ : ℝ → α} {T : ℝ}
    (hper : ∀ t, γ (t + T) = γ t) (k : ℤ) (t : ℝ) :
    γ (t + (k : ℝ) * T) = γ t := by
  induction k using Int.induction_on with
  | zero => simp
  | succ i ih =>
    calc γ (t + (((i : ℤ) + 1 : ℤ) : ℝ) * T)
        = γ ((t + (i : ℝ) * T) + T) := congr_arg γ (by push_cast; ring)
      _ = γ (t + (i : ℝ) * T) := hper _
      _ = γ t := ih
  | pred i ih =>
    calc γ (t + ((-(i : ℤ) - 1 : ℤ) : ℝ) * T)
        = γ ((t + ((-(i : ℤ) - 1 : ℤ) : ℝ) * T) + T) := (hper _).symm
      _ = γ (t + ((-(i : ℤ) : ℤ) : ℝ) * T) := congr_arg γ (by push_cast; ring)
      _ = γ t := ih

private lemma periodic_exists_Icc {α : Type} {γ : ℝ → α} {T : ℝ}
    (hT : 0 < T) (hper : ∀ t, γ (t + T) = γ t) (t : ℝ) :
    ∃ s ∈ Set.Icc (0 : ℝ) T, γ s = γ t := by
  let k : ℤ := ⌊t / T⌋
  let s : ℝ := t - (k : ℝ) * T
  have hk_le : (k : ℝ) * T ≤ t := (le_div_iff₀ hT).mp (Int.floor_le (t / T))
  have hk_lt : t < ((k : ℝ) + 1) * T := (div_lt_iff₀ hT).mp (Int.lt_floor_add_one (t / T))
  refine ⟨s, ⟨by dsimp [s]; linarith, by dsimp [s]; linarith⟩, ?_⟩
  have hs_eq : s = t + ((-k : ℤ) : ℝ) * T := by
    dsimp [s]
    push_cast
    ring
  rw [hs_eq]
  exact periodic_int_mul hper (-k) t

private lemma affine_mean_coord_zero {f g : ℝ → ℝ} {T a₀ a₁ a₂ : ℝ}
    (hT : 0 < T) (hper : f T = f 0)
    (hf : ∀ t, HasDerivAt f (a₀ + a₁ * f t + a₂ * g t) t)
    (hg : Continuous g) :
    a₀ + a₁ * (T⁻¹ * ∫ t in (0 : ℝ)..T, f t) +
      a₂ * (T⁻¹ * ∫ t in (0 : ℝ)..T, g t) = 0 := by
  have hT_ne : T ≠ 0 := ne_of_gt hT
  have hf_cont : Continuous f := continuous_iff_continuousAt.mpr fun t => (hf t).continuousAt
  have hint0 : IntervalIntegrable (fun _ : ℝ => a₀) MeasureTheory.volume 0 T :=
    continuous_const.intervalIntegrable 0 T
  have hint1 : IntervalIntegrable (fun t => a₁ * f t) MeasureTheory.volume 0 T :=
    (continuous_const.mul hf_cont).intervalIntegrable 0 T
  have hint2 : IntervalIntegrable (fun t => a₂ * g t) MeasureTheory.volume 0 T :=
    (continuous_const.mul hg).intervalIntegrable 0 T
  have hint_eq : ∫ t in (0 : ℝ)..T, (a₀ + a₁ * f t + a₂ * g t) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hf t) ((hint0.add hint1).add hint2),
      hper, sub_self]
  rw [intervalIntegral.integral_add (hint0.add hint1) hint2,
    intervalIntegral.integral_add hint0 hint1,
    intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,
    sub_zero, smul_eq_mul] at hint_eq
  let mx : ℝ := T⁻¹ * ∫ t in (0 : ℝ)..T, f t
  let my : ℝ := T⁻¹ * ∫ t in (0 : ℝ)..T, g t
  have hfx : ∫ t in (0 : ℝ)..T, f t = T * mx := by
    dsimp [mx]
    field_simp [hT_ne]
  have hgy : ∫ t in (0 : ℝ)..T, g t = T * my := by
    dsimp [my]
    field_simp [hT_ne]
  rw [hfx, hgy] at hint_eq
  have hmul : T * (a₀ + a₁ * mx + a₂ * my) = 0 := by linarith
  exact (mul_eq_zero.mp hmul).resolve_left hT_ne

private lemma no_limitCycle_of_totalDegree_le_one {P Q : MvPolynomial (Fin 2) ℝ}
    (hP : P.totalDegree ≤ 1) (hQ : Q.totalDegree ≤ 1) (C : Set (ℝ × ℝ)) :
    ¬ IsLimitCycle P Q C := by
  rintro ⟨⟨γ, T, hT, hγ, hper, ⟨s₁, s₂, hne⟩, rfl⟩, ε, hε, hiso⟩
  let a₀ : ℝ := P.coeff 0
  let a₁ : ℝ := P.coeff (Finsupp.single 0 1)
  let a₂ : ℝ := P.coeff (Finsupp.single 1 1)
  let b₀ : ℝ := Q.coeff 0
  let b₁ : ℝ := Q.coeff (Finsupp.single 0 1)
  let b₂ : ℝ := Q.coeff (Finsupp.single 1 1)
  have hfield_eq : ∀ z : ℝ × ℝ,
      field P Q z = (a₀ + a₁ * z.1 + a₂ * z.2, b₀ + b₁ * z.1 + b₂ * z.2) := by
    intro z
    unfold field
    rw [eval_eq_affine_of_totalDegree_le_one hP, eval_eq_affine_of_totalDegree_le_one hQ]
  have hγ_cont : Continuous γ := continuous_iff_continuousAt.mpr fun t => (hγ t).continuousAt
  have hγ1 : ∀ t, HasDerivAt (fun s => (γ s).1) (a₀ + a₁ * (γ t).1 + a₂ * (γ t).2) t := by
    intro t
    have hd := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hγ t)
    simpa [Function.comp_def, hfield_eq (γ t)] using hd
  have hγ2 : ∀ t, HasDerivAt (fun s => (γ s).2) (b₀ + b₁ * (γ t).1 + b₂ * (γ t).2) t := by
    intro t
    have hd := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hγ t)
    simpa [Function.comp_def, hfield_eq (γ t)] using hd
  have hper0 : γ T = γ 0 := by simpa using hper 0
  let mx : ℝ := T⁻¹ * ∫ t in (0 : ℝ)..T, (γ t).1
  let my : ℝ := T⁻¹ * ∫ t in (0 : ℝ)..T, (γ t).2
  have ha : a₀ + a₁ * mx + a₂ * my = 0 :=
    affine_mean_coord_zero hT (congr_arg Prod.fst hper0) hγ1
      (continuous_snd.comp hγ_cont)
  have hb : b₀ + b₁ * mx + b₂ * my = 0 := by
    have hb' := affine_mean_coord_zero (g := fun t => (γ t).1) hT (congr_arg Prod.snd hper0)
      (fun t => by
        simpa [add_comm (b₁ * (γ t).1) (b₂ * (γ t).2), add_assoc] using hγ2 t)
      (continuous_fst.comp hγ_cont)
    dsimp only [mx, my] at hb' ⊢
    linarith
  let m : ℝ × ℝ := (mx, my)
  have hdist_cont : Continuous (fun t => dist (γ t) m) :=
    hγ_cont.dist continuous_const
  obtain ⟨tmax, _, hmax⟩ := isCompact_Icc.exists_isMaxOn
    ⟨0, Set.left_mem_Icc.mpr (le_of_lt hT)⟩ hdist_cont.continuousOn
  let R : ℝ := dist (γ tmax) m
  have hbound : ∀ t : ℝ, dist (γ t) m ≤ R := by
    intro t
    obtain ⟨s, hs, hγs⟩ := periodic_exists_Icc hT hper t
    rw [← hγs]
    exact hmax hs
  have hR_pos : 0 < R := by
    by_contra hR_le
    have hR0 : R ≤ 0 := not_lt.mp hR_le
    have hall : ∀ t : ℝ, γ t = m := fun t =>
      dist_le_zero.mp (le_trans (hbound t) hR0)
    exact hne ((hall s₁).trans (hall s₂).symm)
  let δ : ℝ := ε / (2 * R)
  have hδ_pos : 0 < δ := div_pos hε (by positivity)
  let c : ℝ := 1 + δ
  have hc_pos : 0 < c := by dsimp [c]; linarith
  have hc_ne : c ≠ 0 := ne_of_gt hc_pos
  let γ_δ : ℝ → ℝ × ℝ := fun t => m + c • (γ t - m)
  have hfield_scale : ∀ t, field P Q (γ_δ t) = c • field P Q (γ t) := by
    intro t
    rw [hfield_eq (γ_δ t), hfield_eq (γ t)]
    ext
    · simp only [γ_δ, m, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
        Prod.fst_sub, Prod.snd_sub, smul_eq_mul]
      calc a₀ + a₁ * (mx + c * ((γ t).1 - mx)) + a₂ * (my + c * ((γ t).2 - my))
          = (1 - c) * (a₀ + a₁ * mx + a₂ * my) + c * (a₀ + a₁ * (γ t).1 + a₂ * (γ t).2) := by
            ring
        _ = c * (a₀ + a₁ * (γ t).1 + a₂ * (γ t).2) := by rw [ha, mul_zero, zero_add]
    · simp only [γ_δ, m, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
        Prod.fst_sub, Prod.snd_sub, smul_eq_mul]
      calc b₀ + b₁ * (mx + c * ((γ t).1 - mx)) + b₂ * (my + c * ((γ t).2 - my))
          = (1 - c) * (b₀ + b₁ * mx + b₂ * my) + c * (b₀ + b₁ * (γ t).1 + b₂ * (γ t).2) := by
            ring
        _ = c * (b₀ + b₁ * (γ t).1 + b₂ * (γ t).2) := by rw [hb, mul_zero, zero_add]
  have horb_δ : IsPeriodicOrbit P Q (Set.range γ_δ) := by
    refine ⟨γ_δ, T, hT, ?_, ?_, ?_, rfl⟩
    · intro t
      have hd := (((hγ t).sub_const m).const_smul c).const_add m
      rwa [← hfield_scale t] at hd
    · intro t
      simp [γ_δ, hper t]
    · refine ⟨s₁, s₂, fun heq => hne ?_⟩
      have hsmul : c • (γ s₁ - m) = c • (γ s₂ - m) := add_left_cancel heq
      have hsub_eq : γ s₁ - m = γ s₂ - m := smul_right_injective (ℝ × ℝ) hc_ne hsmul
      exact sub_left_injective hsub_eq
  have hthick : Set.range γ_δ ⊆ Metric.thickening ε (Set.range γ) := by
    rintro _ ⟨t, rfl⟩
    rw [Metric.mem_thickening_iff]
    refine ⟨γ t, ⟨t, rfl⟩, ?_⟩
    rw [dist_eq_norm]
    have hdiff : γ_δ t - γ t = δ • (γ t - m) := by
      ext <;> simp [γ_δ, c] <;> ring
    rw [hdiff, norm_smul, Real.norm_of_nonneg (le_of_lt hδ_pos), ← dist_eq_norm]
    calc δ * dist (γ t) m
        ≤ (ε / (2 * R)) * R := mul_le_mul_of_nonneg_left (hbound t) (le_of_lt hδ_pos)
      _ = ε / 2 := by field_simp [ne_of_gt hR_pos]
      _ < ε := by linarith
  have hrange_eq : Set.range γ_δ = Set.range γ := hiso (Set.range γ_δ) horb_δ hthick
  have hmem : γ_δ tmax ∈ Set.range γ := hrange_eq ▸ ⟨tmax, rfl⟩
  rcases hmem with ⟨t₀, ht₀⟩
  have hdist_max : dist (γ_δ tmax) m = c * R := by
    rw [dist_eq_norm]
    have hdiff_max : γ_δ tmax - m = c • (γ tmax - m) := by simp [γ_δ]
    rw [hdiff_max, norm_smul, Real.norm_of_nonneg (le_of_lt hc_pos), ← dist_eq_norm]
  have hle_R : dist (γ_δ tmax) m ≤ R := by
    rw [← ht₀]
    exact hbound t₀
  have hgt_R : R < c * R := by
    have hpos_prod : 0 < δ * R := mul_pos hδ_pos hR_pos
    dsimp [c]
    linarith
  linarith

private lemma encard_limitCycle_eq_zero_of_totalDegree_le_one {P Q : MvPolynomial (Fin 2) ℝ}
    (hP : P.totalDegree ≤ 1) (hQ : Q.totalDegree ≤ 1) :
    {C | IsLimitCycle P Q C}.encard = 0 := by
  have hempty : {C | IsLimitCycle P Q C} = ∅ :=
    Set.eq_empty_of_forall_notMem fun C hC => no_limitCycle_of_totalDegree_le_one hP hQ C hC
  rw [hempty, Set.encard_empty]

def H1 : Prop :=
  ∃ H : ℕ, ∀ P Q : MvPolynomial (Fin 2) ℝ,
    P.totalDegree ≤ 2 → Q.totalDegree ≤ 2 →
    2 ≤ max P.totalDegree Q.totalDegree →
      {C | IsLimitCycle P Q C}.encard ≤ H

def H2 : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∃ H : ℕ, ∀ P Q : MvPolynomial (Fin 2) ℝ,
    P.totalDegree ≤ n → Q.totalDegree ≤ n →
    2 ≤ max P.totalDegree Q.totalDegree →
      {C | IsLimitCycle P Q C}.encard ≤ H

theorem main : H1 → H2 → type_of% @OMA.S_wp_hilbert_s_sixteenth_problem.main := by
  intro h1 h2 n
  by_cases hn1 : n ≤ 1
  · refine ⟨0, fun P Q hP hQ => ?_⟩
    rw [encard_limitCycle_eq_zero_of_totalDegree_le_one (le_trans hP hn1) (le_trans hQ hn1)]
    exact le_rfl
  by_cases hn2 : n = 2
  · subst hn2
    obtain ⟨H, hH⟩ := h1
    refine ⟨H, fun P Q hP hQ => ?_⟩
    by_cases hmax : 2 ≤ max P.totalDegree Q.totalDegree
    · exact hH P Q hP hQ hmax
    · have hle1 : max P.totalDegree Q.totalDegree ≤ 1 := by omega
      rw [encard_limitCycle_eq_zero_of_totalDegree_le_one
        (le_trans (le_max_left _ _) hle1) (le_trans (le_max_right _ _) hle1)]
      exact zero_le
  · have hn3 : 3 ≤ n := by omega
    obtain ⟨H, hH⟩ := h2 n hn3
    refine ⟨H, fun P Q hP hQ => ?_⟩
    by_cases hmax : 2 ≤ max P.totalDegree Q.totalDegree
    · exact hH P Q hP hQ hmax
    · have hle1 : max P.totalDegree Q.totalDegree ≤ 1 := by omega
      rw [encard_limitCycle_eq_zero_of_totalDegree_le_one
        (le_trans (le_max_left _ _) hle1) (le_trans (le_max_right _ _) hle1)]
      exact zero_le

end OMA.R_wp_hilbert_s_sixteenth_problem_R1
