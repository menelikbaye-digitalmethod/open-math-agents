import OMAStatements.S_mo_233089
import Mathlib

namespace OMA_Proof_233089

open OMA.S_mo_233089 Filter MeasureTheory
open scoped BigOperators InnerProductSpace

lemma event_subset_orth {n : ℕ} (b : OrthonormalBasis (Fin (n + 1)) ℝ (Space n))
    (d : Fin (n + 1) → ℝ) (hd : StrictMono d) (r : ℕ) (hr : 1 ≤ r)
    (u : Fin (n + 1) → Space n)
    (heq : sInf (energy b d u r '' {x : Space n | ‖x‖ = 1}) - d 0 = 0) :
    ⟪u 0, b 0⟫_ℝ = 0 := by
  let S : Set (Space n) := {x : Space n | ‖x‖ = 1}
  have hS_eq : S = Metric.sphere (0 : Space n) 1 := by
    ext x; simp [S]
  have hS_comp : IsCompact S := by rw [hS_eq]; exact isCompact_sphere 0 1
  have hS_ne : S.Nonempty := ⟨b 0, by simp [S, b.orthonormal.1 0]⟩
  have hcont : Continuous (energy b d u r) := by
    unfold energy
    refine Continuous.add ?_ ?_
    · refine continuous_finsetSum _ (fun i _ => ?_)
      exact continuous_const.mul ((continuous_const.inner continuous_id).pow 2)
    · refine continuous_finsetSum _ (fun j _ => ?_)
      exact (continuous_const.inner continuous_id).pow 2
  obtain ⟨x₀, hx₀S, hmin⟩ := hS_comp.exists_isMinOn hS_ne hcont.continuousOn
  have hleast : IsLeast (energy b d u r '' S) (energy b d u r x₀) :=
    ⟨⟨x₀, hx₀S, rfl⟩, by rintro _ ⟨x, hx, rfl⟩; exact hmin hx⟩
  have hinf : sInf (energy b d u r '' S) = energy b d u r x₀ := hleast.csInf_eq
  have hval : energy b d u r x₀ = d 0 := by linarith [hinf, heq]
  have hparseval : (∑ i : Fin (n + 1), ⟪b i, x₀⟫_ℝ ^ 2) = 1 := by
    have h1 := b.sum_sq_norm_inner_right x₀
    have hx0 : ‖x₀‖ = 1 := hx₀S
    simpa [Real.norm_eq_abs, sq_abs, hx0] using h1
  have hsum_zero :
      (∑ i : Fin (n + 1), (d i - d 0) * ⟪b i, x₀⟫_ℝ ^ 2) +
      (∑ j ∈ (Finset.univ : Finset (Fin (n + 1))).filter (fun i => i.val < r),
        ⟪u j, x₀⟫_ℝ ^ 2) = 0 := by
    have h1 : (∑ i : Fin (n + 1), (d i - d 0) * ⟪b i, x₀⟫_ℝ ^ 2) =
        (∑ i : Fin (n + 1), d i * ⟪b i, x₀⟫_ℝ ^ 2) - d 0 * ∑ i : Fin (n + 1), ⟪b i, x₀⟫_ℝ ^ 2 := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun i _ => by ring)
    unfold energy at hval
    rw [h1, hparseval, mul_one]
    linarith
  have hnonneg1 : ∀ i : Fin (n + 1), 0 ≤ (d i - d 0) * ⟪b i, x₀⟫_ℝ ^ 2 := by
    intro i
    have hdi : d 0 ≤ d i := hd.monotone (Fin.zero_le i)
    exact mul_nonneg (by linarith) (sq_nonneg _)
  have hnonneg2 : ∀ j ∈ (Finset.univ : Finset (Fin (n + 1))).filter (fun i => i.val < r),
      0 ≤ ⟪u j, x₀⟫_ℝ ^ 2 := fun j _ => sq_nonneg _
  have hsum1_nn : 0 ≤ ∑ i : Fin (n + 1), (d i - d 0) * ⟪b i, x₀⟫_ℝ ^ 2 :=
    Finset.sum_nonneg (fun i _ => hnonneg1 i)
  have hsum2_nn : 0 ≤ ∑ j ∈ (Finset.univ : Finset (Fin (n + 1))).filter (fun i => i.val < r),
      ⟪u j, x₀⟫_ℝ ^ 2 := Finset.sum_nonneg hnonneg2
  have hsum1_zero : (∑ i : Fin (n + 1), (d i - d 0) * ⟪b i, x₀⟫_ℝ ^ 2) = 0 := by linarith
  have hsum2_zero : (∑ j ∈ (Finset.univ : Finset (Fin (n + 1))).filter (fun i => i.val < r),
      ⟪u j, x₀⟫_ℝ ^ 2) = 0 := by linarith
  have hterm1 : ∀ i : Fin (n + 1), (d i - d 0) * ⟪b i, x₀⟫_ℝ ^ 2 = 0 :=
    fun i => (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hnonneg1 j)).mp hsum1_zero i (Finset.mem_univ i)
  have h0mem : (0 : Fin (n + 1)) ∈ (Finset.univ : Finset (Fin (n + 1))).filter (fun i => i.val < r) := by
    simp; omega
  have hu0x0 : ⟪u 0, x₀⟫_ℝ = 0 := by
    have hsq := (Finset.sum_eq_zero_iff_of_nonneg hnonneg2).mp hsum2_zero 0 h0mem
    exact sq_eq_zero_iff.mp hsq
  have hcoord : ∀ i : Fin (n + 1), i ≠ 0 → ⟪b i, x₀⟫_ℝ = 0 := by
    intro i hi
    have hlt : d 0 < d i := hd (Fin.pos_of_ne_zero hi)
    have hprod := hterm1 i
    have hsq : ⟪b i, x₀⟫_ℝ ^ 2 = 0 := by nlinarith
    exact sq_eq_zero_iff.mp hsq
  have hx0_eq : x₀ = ⟪b 0, x₀⟫_ℝ • b 0 := by
    calc x₀ = ∑ i : Fin (n + 1), ⟪b i, x₀⟫_ℝ • b i := (b.sum_repr' x₀).symm
      _ = ⟪b 0, x₀⟫_ℝ • b 0 := by
        rw [Finset.sum_eq_single (0 : Fin (n + 1))]
        · intro i _ hi
          rw [hcoord i hi, zero_smul]
        · intro h; exact absurd (Finset.mem_univ (0 : Fin (n + 1))) h
  have hc_ne : ⟪b 0, x₀⟫_ℝ ≠ 0 := by
    intro hc0
    rw [hc0, zero_smul] at hx0_eq
    have hx0 : ‖x₀‖ = 1 := hx₀S
    rw [hx0_eq, norm_zero] at hx0
    norm_num at hx0
  rw [hx0_eq, inner_smul_right] at hu0x0
  exact (mul_eq_zero.mp hu0x0).resolve_left hc_ne

noncomputable def planeRotCoord {n : ℕ} (p q : Fin (n + 1)) (hpq : p ≠ q) (θ : ℝ) :
    Space n ≃ₗᵢ[ℝ] Space n := by
  let f : Space n →ₗ[ℝ] Space n :=
    { toFun := fun v => WithLp.toLp 2 (fun i =>
        if i = p then Real.cos θ * v p - Real.sin θ * v q
        else if i = q then Real.sin θ * v p + Real.cos θ * v q
        else v i)
      map_add' := fun x y => by
        ext i; dsimp
        split_ifs <;> ring
      map_smul' := fun c x => by
        ext i; dsimp
        split_ifs <;> ring }
  have hnorm : ∀ v : Space n, ‖f v‖ = ‖v‖ := by
    intro v
    have hsq : ‖f v‖ ^ 2 = ‖v‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      simp only [Real.norm_eq_abs, sq_abs]
      have hsplit : ∀ g : Fin (n + 1) → ℝ,
          (∑ i : Fin (n + 1), g i) = g p + g q +
            ∑ i ∈ (Finset.univ.erase p).erase q, g i := by
        intro g
        have hqmem : q ∈ Finset.univ.erase p := Finset.mem_erase.mpr ⟨hpq.symm, Finset.mem_univ q⟩
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p),
          ← Finset.add_sum_erase _ _ hqmem]
        ring
      rw [hsplit (fun i => (f v i) ^ 2), hsplit (fun i => (v i) ^ 2)]
      have hrest : (∑ i ∈ (Finset.univ.erase p).erase q, (f v i) ^ 2) =
          ∑ i ∈ (Finset.univ.erase p).erase q, (v i) ^ 2 := by
        refine Finset.sum_congr rfl (fun i hi => ?_)
        have hiq : i ≠ q := (Finset.mem_erase.mp hi).1
        have hip : i ≠ p := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
        simp [f, hip, hiq]
      rw [hrest]
      have hfp : f v p = Real.cos θ * v p - Real.sin θ * v q := by simp [f]
      have hfq : f v q = Real.sin θ * v p + Real.cos θ * v q := by simp [f, hpq.symm]
      rw [hfp, hfq]
      have hsc := Real.sin_sq_add_cos_sq θ
      nlinarith
    nlinarith [norm_nonneg (f v), norm_nonneg v]
  let li : Space n →ₗᵢ[ℝ] Space n := f.isometryOfInner (by
    intro x y
    have hxy := hnorm (x + y)
    have hx := hnorm x
    have hy := hnorm y
    have h1 : ‖f (x + y)‖ ^ 2 = ‖x + y‖ ^ 2 := by rw [hxy]
    rw [map_add, norm_add_sq_real, norm_add_sq_real, hx, hy] at h1
    linarith)
  exact li.toLinearIsometryEquiv rfl

lemma planeRotCoord_apply {n : ℕ} (p q : Fin (n + 1)) (hpq : p ≠ q) (θ : ℝ)
    (v : Space n) (i : Fin (n + 1)) :
    planeRotCoord p q hpq θ v i =
      if i = p then Real.cos θ * v p - Real.sin θ * v q
      else if i = q then Real.sin θ * v p + Real.cos θ * v q
      else v i := rfl

lemma measure_orth_zero {n : ℕ} (b : OrthonormalBasis (Fin (n + 1)) ℝ (Space n))
    (ν : Measure (Fin (n + 1) → Space n)) [IsProbabilityMeasure ν]
    (horth : ∀ᵐ u ∂ν, Orthonormal ℝ u)
    (hinv : ∀ R : Space n ≃ₗᵢ[ℝ] Space n,
      Measure.map (fun u : Fin (n + 1) → Space n => fun i => R (u i)) ν = ν) :
    ν {u | ⟪u 0, b 0⟫_ℝ = 0} = 0 := by
  let E : ℕ → Set (Fin (n + 1) → Space n) :=
    fun k => {u | ∀ i : Fin (n + 1), i.val < k → ⟪u 0, b i⟫_ℝ = 0}
  have hE_meas : ∀ k : ℕ, MeasurableSet (E k) := by
    intro k
    have heq : E k = ⋂ i ∈ (Finset.univ : Finset (Fin (n + 1))).filter (fun i => i.val < k),
        {u : Fin (n + 1) → Space n | ⟪u 0, b i⟫_ℝ = 0} := by
      ext u; simp [E]
    rw [heq]
    refine Finset.measurableSet_biInter _ (fun i _ => ?_)
    have hcont : Continuous (fun u : Fin (n + 1) → Space n => ⟪u 0, b i⟫_ℝ) :=
      (continuous_apply (0 : Fin (n + 1))).inner continuous_const
    exact (isClosed_eq hcont continuous_const).measurableSet
  have hbase : ν (E (n + 1)) = 0 := by
    have hsub : E (n + 1) ⊆ {u | ¬ Orthonormal ℝ u} := by
      intro u hu hO
      have hu0 : u 0 = 0 := by
        rw [← b.sum_repr' (u 0)]
        refine Finset.sum_eq_zero (fun i _ => ?_)
        have h1 : ⟪b i, u 0⟫_ℝ = 0 := by
          rw [real_inner_comm]
          exact hu i i.2
        rw [h1, zero_smul]
      have hnorm : ‖u 0‖ = 1 := hO.1 0
      rw [hu0, norm_zero] at hnorm
      norm_num at hnorm
    exact measure_mono_null hsub (ae_iff.mp horth)
  have hstep : ∀ k : ℕ, 1 ≤ k → k ≤ n → ν (E (k + 1)) = 0 → ν (E k) = 0 := by
    intro k hk1 hkn hk_zero
    let p : Fin (n + 1) := ⟨k - 1, by omega⟩
    let q : Fin (n + 1) := ⟨k, by omega⟩
    have hpq : p ≠ q := by
      intro h
      have := congrArg Fin.val h
      dsimp [p, q] at this; omega
    let R : ℝ → (Space n ≃ₗᵢ[ℝ] Space n) :=
      fun θ => (b.repr.trans (planeRotCoord p q hpq θ)).trans b.repr.symm
    let rotMap : ℝ → (Fin (n + 1) → Space n) → (Fin (n + 1) → Space n) :=
      fun θ u i => R θ (u i)
    have hR_inner : ∀ (θ : ℝ) (v : Space n) (i : Fin (n + 1)),
        ⟪R θ v, b i⟫_ℝ =
          if i = p then Real.cos θ * ⟪v, b p⟫_ℝ - Real.sin θ * ⟪v, b q⟫_ℝ
          else if i = q then Real.sin θ * ⟪v, b p⟫_ℝ + Real.cos θ * ⟪v, b q⟫_ℝ
          else ⟪v, b i⟫_ℝ := by
      intro θ v i
      have h1 : ∀ w : Space n, ⟪w, b i⟫_ℝ = b.repr w i := fun w => by
        rw [real_inner_comm, b.repr_apply_apply]
      rw [h1 (R θ v), h1 v]
      have h2 : b.repr (R θ v) = planeRotCoord p q hpq θ (b.repr v) := by
        simp [R]
      rw [h2, planeRotCoord_apply]
      have hp' : b.repr v p = ⟪v, b p⟫_ℝ := by rw [real_inner_comm, b.repr_apply_apply]
      have hq' : b.repr v q = ⟪v, b q⟫_ℝ := by rw [real_inner_comm, b.repr_apply_apply]
      rw [hp', hq']
    let ang : ℕ → ℝ := fun m => 1 / ((m : ℝ) + 1)
    let S : ℕ → Set (Fin (n + 1) → Space n) := fun m => (rotMap (ang m)) ⁻¹' (E k)
    let A : ℕ → Set (Fin (n + 1) → Space n) := fun m => S m \ E (k + 1)
    have hrot_meas : ∀ θ : ℝ, Measurable (rotMap θ) := by
      intro θ
      refine Continuous.measurable ?_
      exact continuous_pi (fun i => (R θ).continuous.comp (continuous_apply i))
    have hS_meas : ∀ m : ℕ, MeasurableSet (S m) :=
      fun m => (hE_meas k).preimage (hrot_meas (ang m))
    have hA_meas : ∀ m : ℕ, MeasurableSet (A m) :=
      fun m => (hS_meas m).diff (hE_meas (k + 1))
    have hS_eq : ∀ m : ℕ, ν (S m) = ν (E k) := by
      intro m
      have hmap := hinv (R (ang m))
      have h1 := Measure.map_apply (μ := ν) (hrot_meas (ang m)) (hE_meas k)
      rw [hmap] at h1
      exact h1.symm
    have hA_eq : ∀ m : ℕ, ν (A m) = ν (E k) := by
      intro m
      rw [show A m = S m \ E (k + 1) from rfl, measure_sdiff_null hk_zero, hS_eq m]
    have hdisj : Pairwise (Function.onFun Disjoint A) := by
      intro m₁ m₂ hne
      rw [Function.onFun, Set.disjoint_left]
      intro u hu₁ hu₂
      apply hu₁.2
      intro i hi
      by_cases hip : i.val < k - 1
      · have h1 := hu₁.1 i (by omega)
        have hne_p : i ≠ p := by intro h; have := congrArg Fin.val h; dsimp [p] at this; omega
        have hne_q : i ≠ q := by intro h; have := congrArg Fin.val h; dsimp [q] at this; omega
        dsimp [rotMap] at h1
        rw [hR_inner, if_neg hne_p, if_neg hne_q] at h1
        exact h1
      · have heq₁ := hu₁.1 p (by dsimp [p]; omega)
        have heq₂ := hu₂.1 p (by dsimp [p]; omega)
        dsimp [rotMap] at heq₁ heq₂
        rw [hR_inner, if_pos rfl] at heq₁ heq₂
        have hdet : Real.sin (ang m₂ - ang m₁) ≠ 0 := by
          have ha1_pos : 0 < ang m₁ := by dsimp [ang]; positivity
          have ha2_pos : 0 < ang m₂ := by dsimp [ang]; positivity
          have ha1_le : ang m₁ ≤ 1 := by
            dsimp [ang]; rw [div_le_one (by positivity)]; linarith
          have ha2_le : ang m₂ ≤ 1 := by
            dsimp [ang]; rw [div_le_one (by positivity)]; linarith
          have hne_ang : ang m₁ ≠ ang m₂ := by
            dsimp [ang]
            intro h
            have h1 : (m₁ : ℝ) + 1 = (m₂ : ℝ) + 1 := by
              have := (div_eq_div_iff (by positivity) (by positivity)).mp h
              linarith
            have : (m₁ : ℝ) = (m₂ : ℝ) := by linarith
            exact hne (Nat.cast_injective this)
          rcases lt_or_gt_of_ne hne_ang with hlt | hgt
          · exact (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_gt_three])).ne'
          · have hpos := Real.sin_pos_of_pos_of_lt_pi (x := ang m₁ - ang m₂)
              (by linarith) (by linarith [Real.pi_gt_three])
            have hneg : Real.sin (ang m₂ - ang m₁) = -Real.sin (ang m₁ - ang m₂) := by
              rw [← Real.sin_neg]; congr 1; ring
            rw [hneg]; linarith
        have hsin_sub : Real.sin (ang m₂ - ang m₁) =
            Real.sin (ang m₂) * Real.cos (ang m₁) - Real.cos (ang m₂) * Real.sin (ang m₁) :=
          Real.sin_sub _ _
        have hxp : ⟪u 0, b p⟫_ℝ = 0 := by
          have hcomb : Real.sin (ang m₂ - ang m₁) * ⟪u 0, b p⟫_ℝ = 0 := by
            rw [hsin_sub]
            linear_combination Real.sin (ang m₂) * heq₁ - Real.sin (ang m₁) * heq₂
          exact (mul_eq_zero.mp hcomb).resolve_left hdet
        have hxq : ⟪u 0, b q⟫_ℝ = 0 := by
          have hcomb : Real.sin (ang m₂ - ang m₁) * ⟪u 0, b q⟫_ℝ = 0 := by
            rw [hsin_sub]
            linear_combination Real.cos (ang m₂) * heq₁ - Real.cos (ang m₁) * heq₂
          exact (mul_eq_zero.mp hcomb).resolve_left hdet
        have hipq : i = p ∨ i = q := by
          by_cases h1 : i.val = k - 1
          · left; exact Fin.ext h1
          · right; exact Fin.ext (by dsimp [q]; omega)
        rcases hipq with rfl | rfl
        · exact hxp
        · exact hxq
    have hsum_le : ∀ N : ℕ, (N : ENNReal) * ν (E k) ≤ 1 := by
      intro N
      calc (N : ENNReal) * ν (E k)
          = ∑ m ∈ Finset.range N, ν (A m) := by simp [hA_eq]
        _ = ν (⋃ m ∈ Finset.range N, A m) :=
            (measure_biUnion_finset (fun i _ j _ hij => hdisj hij) (fun m _ => hA_meas m)).symm
        _ ≤ ν Set.univ := measure_mono (Set.subset_univ _)
        _ = 1 := measure_univ
    by_contra hne
    have hlt : ν (E k) ≠ ⊤ := measure_ne_top ν _
    have hpos : 0 < (ν (E k)).toReal := ENNReal.toReal_pos hne hlt
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / (ν (E k)).toReal)
    have hle := hsum_le N
    have hle_real : (N : ℝ) * (ν (E k)).toReal ≤ 1 := by
      have h1 := ENNReal.toReal_mono ENNReal.one_ne_top hle
      simpa [ENNReal.toReal_mul] using h1
    have hgt : 1 < (N : ℝ) * (ν (E k)).toReal := by
      have := (div_lt_iff₀ hpos).mp hN; linarith
    linarith
  have hdown : ∀ j : ℕ, j ≤ n → ν (E (n + 1 - j)) = 0 := by
    intro j
    induction j with
    | zero => intro _; simpa using hbase
    | succ j ih =>
      intro hj
      have hprev := ih (by omega)
      have heq1 : n + 1 - j = (n + 1 - (j + 1)) + 1 := by omega
      rw [heq1] at hprev
      exact hstep (n + 1 - (j + 1)) (by omega) (by omega) hprev
  have h1 := hdown n le_rfl
  rw [show n + 1 - n = 1 by omega] at h1
  have hE1 : E 1 = {u | ⟪u 0, b 0⟫_ℝ = 0} := by
    ext u
    simp only [E, Set.mem_ofPred_eq]
    constructor
    · intro h; exact h 0 (by simp)
    · intro h i hi
      have hi0 : i = 0 := Fin.ext (by change i.val = 0; omega)
      rw [hi0]; exact h
  rwa [hE1] at h1

lemma main_proof : type_of% @OMA.S_mo_233089.main := by
  intro m _hm hc
  obtain ⟨c, hc_pos, hmc⟩ := hc
  rw [Filter.eventually_atTop] at hmc ⊢
  obtain ⟨K₀, hK₀⟩ := hmc
  obtain ⟨K₁, hK₁⟩ := exists_nat_gt (1 / c)
  refine ⟨max K₀ K₁, fun n hn => ?_⟩
  intro b d hd ν hprob horth hinv
  have hr : 1 ≤ m (n + 1) := by
    have hk0 : K₀ ≤ n + 1 := by omega
    have h1 := hK₀ (n + 1) hk0
    have h2 : (1 : ℝ) < c * ((n + 1 : ℕ) : ℝ) := by
      have hK1_le : (K₁ : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by
        exact_mod_cast (show K₁ ≤ n + 1 by omega)
      have hc1 : 1 < c * (K₁ : ℝ) := by have := (div_lt_iff₀ hc_pos).mp hK₁; linarith
      nlinarith
    have h3 : (1 : ℝ) < (m (n + 1) : ℝ) := by linarith
    have : (1 : ℕ) < m (n + 1) := by exact_mod_cast h3
    omega
  have hsub : {u | sInf (energy b d u (m (n + 1)) '' {x | ‖x‖ = 1}) - d 0 = 0} ⊆
      {u | ⟪u 0, b 0⟫_ℝ = 0} :=
    fun u hu => event_subset_orth b d hd (m (n + 1)) hr u hu
  exact measure_mono_null hsub (measure_orth_zero b ν horth hinv)

end OMA_Proof_233089

theorem OMA.solution : type_of% @OMA.S_mo_233089.main := OMA_Proof_233089.main_proof

