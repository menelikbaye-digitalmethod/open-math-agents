import OMAStatements.S_mo_56032
import Mathlib

open OMA.S_mo_56032 AddCircle MeasureTheory Set
open scoped ComplexConjugate

private lemma nullSingletonClass_haarAddCircle {T : ℝ} [hT : Fact (0 < T)] :
    NullSingletonClass (@haarAddCircle T _) := by
  refine ⟨fun x => ?_⟩
  have hvol : (volume : Measure (AddCircle T)) {x} = 0 := by
    simpa [Metric.closedBall_zero] using AddCircle.volume_closedBall (T := T) (x := x) 0
  rw [AddCircle.volume_eq_smul_haarAddCircle, Measure.smul_apply, smul_eq_mul] at hvol
  exact (mul_eq_zero.mp hvol).resolve_left (by simp [hT.out])

private lemma norm_fourier_apply {T : ℝ} (n : ℤ) (x : AddCircle T) :
    ‖fourier (T := T) n x‖ = 1 := by
  rw [fourier_apply, Circle.norm_coe]

private lemma ae_fourier_ne {T : ℝ} [hT : Fact (0 < T)] {k₁ k₂ : ℤ} (h : k₁ ≠ k₂) :
    ∀ᵐ x ∂(@haarAddCircle T _), fourier (-k₁) x ≠ fourier (-k₂) x := by
  have : NullSingletonClass (@haarAddCircle T _) := nullSingletonClass_haarAddCircle
  set n : ℤ := k₂ - k₁
  have hn : n ≠ 0 := sub_ne_zero.mpr h.symm
  have hnR : (n : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hn
  have hsub : {x : AddCircle T | fourier (-k₁) x = fourier (-k₂) x} ⊆
      {x : AddCircle T | n • x = 0} := by
    intro x hx
    have h1 : fourier (T := T) n x = 1 := by
      have hnk : n = -k₁ + k₂ := by omega
      rw [hnk, fourier_add, hx, ← fourier_add, neg_add_cancel, fourier_zero]
    have h2 : toCircle (T := T) (n • x) = toCircle (T := T) (0 : AddCircle T) := by
      apply Subtype.ext
      simpa [fourier_apply, fourier_zero'] using h1
    exact AddCircle.injective_toCircle hT.out.ne' h2
  have hfin : ({x : AddCircle T | n • x = 0}).Finite := by
    refine ((Set.finite_Ico (0 : ℤ) (n.natAbs : ℤ)).image
      (fun r : ℤ => (((r : ℝ) * T / n : ℝ) : AddCircle T))).subset ?_
    intro x hx
    induction x using QuotientAddGroup.induction_on with
    | H y =>
      have hzero : ((n * y : ℝ) : AddCircle T) = 0 := by
        have hsmul : n • (y : AddCircle T) = ((n * y : ℝ) : AddCircle T) := by
          rw [← QuotientAddGroup.mk_zsmul, zsmul_eq_mul]
        rw [← hsmul]
        exact hx
      rw [QuotientAddGroup.eq_zero_iff] at hzero
      obtain ⟨m, hm⟩ := hzero
      have hmy : (m : ℝ) * T = (n : ℝ) * y := by simpa [zsmul_eq_mul] using hm
      refine ⟨m % n, ⟨Int.emod_nonneg m hn, Int.emod_lt m hn⟩, ?_⟩
      have hdiv : (m : ℝ) = (n : ℝ) * ((m / n : ℤ) : ℝ) + ((m % n : ℤ) : ℝ) := by
        exact_mod_cast (Int.mul_ediv_add_emod m n).symm
      have hy : y = ((m / n : ℤ) : ℝ) * T + ((m % n : ℤ) : ℝ) * T / (n : ℝ) := by
        have hmul : (n : ℝ) * y = (n : ℝ) * (((m / n : ℤ) : ℝ) * T) +
            ((m % n : ℤ) : ℝ) * T := by
          rw [← hmy, hdiv]; ring
        field_simp [hnR]
        linarith
      have hq : ((((m / n : ℤ) : ℝ) * T : ℝ) : AddCircle T) = 0 := by
        rw [QuotientAddGroup.eq_zero_iff]
        exact ⟨m / n, by simp [zsmul_eq_mul]⟩
      conv_rhs => rw [hy]
      rw [QuotientAddGroup.mk_add, hq, zero_add]
  have hmeas : haarAddCircle {x : AddCircle T | fourier (-k₁) x = fourier (-k₂) x} = 0 :=
    (hfin.subset hsub).measure_zero _
  rw [ae_iff]
  simpa only [not_not] using hmeas

private lemma complex_eq_norm_of_re_eq_norm {z : ℂ} (h : z.re = ‖z‖) : z = (‖z‖ : ℂ) := by
  have hsq : z.re ^ 2 + z.im ^ 2 = ‖z‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hsq0 : z.im ^ 2 = 0 := by
    rw [h] at hsq
    linarith
  have him : z.im = 0 := sq_eq_zero_iff.mp hsq0
  exact Complex.ext (by simp [h]) (by simp [him])

private lemma norm_fourierLp_one {T : ℝ} [Fact (0 < T)] (k : ℤ) :
    ‖(fourierLp (T := T) 1 k : CircleL1 T)‖ = 1 := by
  rw [L1.norm_eq_integral_norm]
  have h : (fun x => ‖(fourierLp (T := T) 1 k : AddCircle T → ℂ) x‖) =ᵐ[haarAddCircle]
      fun _ => (1 : ℝ) := by
    filter_upwards [coeFn_fourierLp (T := T) 1 k] with x hx
    rw [hx, norm_fourier_apply]
  rw [integral_congr_ae h, integral_const, probReal_univ, smul_eq_mul, mul_one]

private noncomputable def fourierCoeffCLM {T : ℝ} [Fact (0 < T)] (k : ℤ) :
    CircleL1 T →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun u => fourierCoeff (u : AddCircle T → ℂ) k
      map_add' := fun u v => by
        rw [fourierCoeff_congr_ae (Lp.coeFn_add u v)]
        exact congrFun (fourierCoeff.add (L1.integrable_coeFn u) (L1.integrable_coeFn v)) k
      map_smul' := fun c u => by
        rw [fourierCoeff_congr_ae (Lp.coeFn_smul c u), fourierCoeff.const_smul]
        rfl }
    1
    (fun u => by
      rw [one_mul, L1.norm_eq_integral_norm]
      calc ‖fourierCoeff (u : AddCircle T → ℂ) k‖
          ≤ ∫ x, ‖fourier (-k) x • (u : AddCircle T → ℂ) x‖ ∂haarAddCircle :=
            norm_integral_le_integral_norm _
        _ = ∫ x, ‖(u : AddCircle T → ℂ) x‖ ∂haarAddCircle := by
            simp_rw [norm_smul, norm_fourier_apply, one_mul])

private lemma fourierCoeffCLM_fourierLp {T : ℝ} [Fact (0 < T)] (k j : ℤ) :
    fourierCoeffCLM (T := T) k (fourierLp 1 j) = Pi.single (M := fun _ => ℂ) j 1 k := by
  change fourierCoeff ((fourierLp (T := T) 1 j : CircleL1 T) : AddCircle T → ℂ) k = _
  rw [fourierCoeff_congr_ae (coeFn_fourierLp 1 j), fourierCoeff_fourier]

private lemma fourierCoeffCLM_eq_zero_of_mem_outside {T : ℝ} [Fact (0 < T)]
    {F : Finset ℤ} {k : ℤ} (hk : k ∈ F) {v : CircleL1 T} (hv : v ∈ outside F) :
    fourierCoeffCLM k v = 0 := by
  have hker : outside (T := T) F ≤ LinearMap.ker (fourierCoeffCLM (T := T) k).toLinearMap := by
    unfold outside
    apply Submodule.topologicalClosure_minimal
    · rw [Submodule.span_le]
      rintro _ ⟨j, hj, rfl⟩
      change fourierCoeffCLM (T := T) k (fourierLp 1 j) = 0
      rw [fourierCoeffCLM_fourierLp]
      have hkj : k ≠ j := fun h => hj (h ▸ hk)
      simp [hkj]
    · exact isClosed_singleton.preimage (fourierCoeffCLM (T := T) k).continuous
  exact hker hv

private lemma fourierCoeffCLM_sumChars {T : ℝ} [Fact (0 < T)]
    {F : Finset ℤ} {k : ℤ} (hk : k ∈ F) :
    fourierCoeffCLM (T := T) k (sumChars F) = 1 := by
  classical
  simp only [sumChars, map_sum, fourierCoeffCLM_fourierLp, Pi.single_apply]
  rw [Finset.sum_eq_single k]
  · simp
  · intro j _ hjk
    simp [hjk.symm]
  · intro h
    exact absurd hk h

private lemma coeFn_finset_sum_L1 {T : ℝ} [Fact (0 < T)] {ι : Type*} (s : Finset ι)
    (f : ι → CircleL1 T) :
    ((∑ i ∈ s, f i : CircleL1 T) : AddCircle T → ℂ) =ᵐ[haarAddCircle]
      fun x => ∑ i ∈ s, (f i : AddCircle T → ℂ) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    filter_upwards [Lp.coeFn_zero ℂ 1 (@haarAddCircle T _)] with x hx
    simp only [Finset.sum_empty]
    exact hx
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    filter_upwards [Lp.coeFn_add (f a) (∑ i ∈ s, f i), ih] with x hx hsum
    simp only [Pi.add_apply] at hx
    rw [hx, hsum, Finset.sum_insert ha]

private noncomputable def fejerL1 {T : ℝ} [Fact (0 < T)] (N : ℕ) : CircleL1 T :=
  ((N + 1 : ℂ))⁻¹ • ∑ p ∈ Finset.range (N + 1) ×ˢ Finset.range (N + 1),
    fourierLp 1 ((p.1 : ℤ) - p.2)

private lemma norm_fejerL1 {T : ℝ} [Fact (0 < T)] (N : ℕ) :
    ‖fejerL1 (T := T) N‖ = 1 := by
  let S := Finset.range (N + 1) ×ˢ Finset.range (N + 1)
  have hsum_ae : ((∑ p ∈ S, fourierLp (T := T) 1 ((p.1 : ℤ) - p.2) : CircleL1 T) :
      AddCircle T → ℂ) =ᵐ[haarAddCircle]
      fun x => ∑ p ∈ S, fourier (T := T) ((p.1 : ℤ) - p.2) x := by
    have h1 := coeFn_finset_sum_L1 S (fun p => fourierLp (T := T) 1 ((p.1 : ℤ) - p.2))
    have h2 : ∀ᵐ x ∂haarAddCircle, ∀ p ∈ S,
        (fourierLp (T := T) 1 ((p.1 : ℤ) - p.2) : AddCircle T → ℂ) x =
          fourier ((p.1 : ℤ) - p.2) x :=
      (ae_ball_iff S.countable_toSet).mpr fun p _ => coeFn_fourierLp 1 _
    filter_upwards [h1, h2] with x hx hp
    rw [hx]
    exact Finset.sum_congr rfl fun p hps => hp p hps
  have hfejer_ae : (fejerL1 (T := T) N : AddCircle T → ℂ) =ᵐ[haarAddCircle]
      fun x => (((‖∑ j ∈ Finset.range (N + 1), fourier (T := T) (j : ℤ) x‖ ^ 2 /
        (N + 1 : ℝ)) : ℝ) : ℂ) := by
    filter_upwards [Lp.coeFn_smul ((N + 1 : ℂ))⁻¹
      (∑ p ∈ S, fourierLp (T := T) 1 ((p.1 : ℤ) - p.2)), hsum_ae] with x hsmul hsum
    simp only [fejerL1, Pi.smul_apply, smul_eq_mul] at hsmul ⊢
    rw [hsmul, hsum]
    have hprod : ∑ p ∈ S, fourier (T := T) ((p.1 : ℤ) - p.2) x =
        ((‖∑ j ∈ Finset.range (N + 1), fourier (T := T) (j : ℤ) x‖ ^ 2 : ℝ) : ℂ) := by
      rw [Finset.sum_product]
      have hfactor : ∀ a b : ℕ, fourier (T := T) ((a : ℤ) - b) x =
          fourier (a : ℤ) x * conj (fourier (b : ℤ) x) := by
        intro a b
        rw [sub_eq_add_neg, fourier_add, fourier_neg]
      simp_rw [hfactor]
      rw [← Finset.sum_mul_sum, ← map_sum, Complex.mul_conj']
      push_cast
      rfl
    rw [hprod]
    push_cast
    ring
  have hnorm_re : (fun x => ‖(fejerL1 (T := T) N : AddCircle T → ℂ) x‖) =ᵐ[haarAddCircle]
      fun x => ((fejerL1 (T := T) N : AddCircle T → ℂ) x).re := by
    filter_upwards [hfejer_ae] with x hx
    rw [hx, Complex.norm_real, Complex.ofReal_re, Real.norm_of_nonneg (by positivity)]
  have hre_int : ∫ x, ((fejerL1 (T := T) N : AddCircle T → ℂ) x).re ∂haarAddCircle =
      (∫ x, (fejerL1 (T := T) N : AddCircle T → ℂ) x ∂haarAddCircle).re :=
    Complex.reCLM.integral_comp_comm (L1.integrable_coeFn (fejerL1 N))
  rw [L1.norm_eq_integral_norm, integral_congr_ae hnorm_re, hre_int]
  have hzero : ∫ x, (fejerL1 (T := T) N : AddCircle T → ℂ) x ∂haarAddCircle =
      fourierCoeffCLM (T := T) 0 (fejerL1 (T := T) N) := by
    change ∫ x, (fejerL1 (T := T) N : AddCircle T → ℂ) x ∂haarAddCircle =
      ∫ x, fourier (T := T) (-0) x • (fejerL1 (T := T) N : AddCircle T → ℂ) x ∂haarAddCircle
    simp
  rw [hzero]
  have hval : fourierCoeffCLM (T := T) 0 (fejerL1 N) = 1 := by
    simp only [fejerL1, map_smul, map_sum, fourierCoeffCLM_fourierLp, smul_eq_mul,
      Finset.sum_product]
    have hinner : ∀ a ∈ Finset.range (N + 1),
        ∑ b ∈ Finset.range (N + 1), Pi.single (M := fun _ => ℂ) ((a : ℤ) - b) 1 0 = 1 := by
      intro a ha
      rw [Finset.sum_eq_single a]
      · simp
      · intro b _ hba
        have hne : (0 : ℤ) ≠ (a : ℤ) - b := by omega
        simp [hne]
      · intro h
        exact absurd ha h
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    have hpos : ((N + 1 : ℂ)) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero N
    push_cast
    exact inv_mul_cancel₀ hpos
  rw [hval]
  simp

private lemma card_diff_eq (N : ℕ) (k : ℤ) (hk : k.natAbs ≤ N) :
    ((Finset.range (N + 1) ×ˢ Finset.range (N + 1)).filter
      (fun p : ℕ × ℕ => (p.1 : ℤ) - p.2 = k)).card = N + 1 - k.natAbs := by
  by_cases hkn : 0 ≤ k
  · have hkeq : k = (k.natAbs : ℤ) := (Int.natAbs_of_nonneg hkn).symm
    symm
    rw [← Finset.card_range (N + 1 - k.natAbs)]
    refine Finset.card_bij (fun b _ => (b + k.natAbs, b)) ?_ ?_ ?_
    · intro b hb
      simp only [Finset.mem_range] at hb
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      refine ⟨⟨by omega, by omega⟩, by omega⟩
    · intro b₁ _ b₂ _ heq
      exact congrArg Prod.snd heq
    · rintro ⟨a, b⟩ hab
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hab
      refine ⟨b, Finset.mem_range.mpr (by omega), Prod.ext (by omega) rfl⟩
  · have hkeq : k = -(k.natAbs : ℤ) := by omega
    symm
    rw [← Finset.card_range (N + 1 - k.natAbs)]
    refine Finset.card_bij (fun a _ => (a, a + k.natAbs)) ?_ ?_ ?_
    · intro a ha
      simp only [Finset.mem_range] at ha
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      refine ⟨⟨by omega, by omega⟩, by omega⟩
    · intro a₁ _ a₂ _ heq
      exact congrArg Prod.fst heq
    · rintro ⟨a, b⟩ hab
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hab
      refine ⟨a, Finset.mem_range.mpr (by omega), Prod.ext rfl (by omega)⟩

private lemma part1 (T : ℝ) [Fact (0 < T)] (F : Set ℤ) :
    (∃ f : AddCircle T → ℂ, Integrable f haarAddCircle ∧
      (∫ x, ‖f x‖ ∂haarAddCircle) = 1 ∧ ∀ k ∈ F, fourierCoeff f k = 1) ↔ F.Subsingleton := by
  constructor
  · rintro ⟨f, hf_int, hf_norm, hf_coeff⟩
    have hae : ∀ k ∈ F, ∀ᵐ x ∂(@haarAddCircle T _), fourier (-k) x * f x = (‖f x‖ : ℂ) := by
      intro k hk
      let g : AddCircle T → ℂ := fun x => fourier (-k) x * f x
      have hg_int : Integrable g haarAddCircle := by
        simpa [g, smul_eq_mul] using hf_int.fourier_smul (-k)
      have hg_norm : ∀ x, ‖g x‖ = ‖f x‖ := fun x => by
        dsimp only [g]
        rw [norm_mul, norm_fourier_apply, one_mul]
      have hgre_int : Integrable (fun x => (g x).re) haarAddCircle :=
        Complex.reCLM.integrable_comp hg_int
      have hg_re : ∫ x, (g x).re ∂haarAddCircle = 1 := by
        have hcomm : ∫ x, (g x).re ∂haarAddCircle = (∫ x, g x ∂haarAddCircle).re :=
          Complex.reCLM.integral_comp_comm hg_int
        rw [hcomm]
        have hfc : ∫ x, g x ∂haarAddCircle = fourierCoeff f k := rfl
        rw [hfc, hf_coeff k hk]
        simp
      have hsub_nonneg : ∀ x, 0 ≤ ‖f x‖ - (g x).re := fun x => by
        have hle : (g x).re ≤ ‖g x‖ := Complex.re_le_norm (g x)
        linarith [hg_norm x]
      have hsub_int : Integrable (fun x => ‖f x‖ - (g x).re) haarAddCircle :=
        hf_int.norm.sub hgre_int
      have hsub_zero : ∫ x, (‖f x‖ - (g x).re) ∂haarAddCircle = 0 := by
        rw [integral_sub hf_int.norm hgre_int, hf_norm, hg_re, sub_self]
      have hzero_ae : (fun x => ‖f x‖ - (g x).re) =ᵐ[haarAddCircle] 0 :=
        (integral_eq_zero_iff_of_nonneg hsub_nonneg hsub_int).mp hsub_zero
      filter_upwards [hzero_ae] with x hx
      have hre : (g x).re = ‖g x‖ := by
        have h0 : ‖f x‖ - (g x).re = 0 := hx
        linarith [hg_norm x]
      have heq := complex_eq_norm_of_re_eq_norm hre
      rw [hg_norm x] at heq
      exact heq
    intro k₁ hk₁ k₂ hk₂
    by_contra hne
    have hfz : ∀ᵐ x ∂(@haarAddCircle T _), f x = 0 := by
      filter_upwards [hae k₁ hk₁, hae k₂ hk₂, ae_fourier_ne (T := T) hne] with x h1 h2 hdiff
      have hmul : (fourier (-k₁) x - fourier (-k₂) x) * f x = 0 := by
        rw [sub_mul, h1, h2, sub_self]
      exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hdiff)
    have hnorm0 : ∫ x, ‖f x‖ ∂haarAddCircle = 0 := by
      have : (fun x => ‖f x‖) =ᵐ[haarAddCircle] fun _ => (0 : ℝ) := by
        filter_upwards [hfz] with x hx
        simp [hx]
      rw [integral_congr_ae this, integral_zero]
    linarith
  · intro hF
    rcases hF.eq_empty_or_singleton with rfl | ⟨k, rfl⟩
    · refine ⟨fun _ => (1 : ℂ), integrable_const 1, ?_, by simp⟩
      simp
    · refine ⟨fourier k, ?_, ?_, ?_⟩
      · have h1 : Integrable (fun t => fourier (T := T) k t • (1 : ℂ)) haarAddCircle :=
          (integrable_const (1 : ℂ)).fourier_smul k
        simpa only [smul_eq_mul, mul_one] using h1
      · simp_rw [norm_fourier_apply]
        simp
      · rintro j rfl
        simp [fourierCoeff_fourier]

theorem OMA.solution : type_of% @OMA.S_mo_56032.main := by
  intro T _
  refine ⟨part1 T, ?_, ?_, ?_⟩
  · have h0 : sumChars (T := T) ∅ = 0 := by simp [sumChars]
    rw [h0]
    exact Metric.infDist_zero_of_mem (Submodule.zero_mem _)
  · intro F hF
    apply le_antisymm
    · refine le_of_forall_pos_le_add fun ε hε => ?_
      set M : ℝ := ∑ k ∈ F, (k.natAbs : ℝ)
      obtain ⟨N₁, hN₁⟩ := exists_nat_gt (M / ε)
      let N : ℕ := max (F.sup Int.natAbs) N₁
      let g : CircleL1 T := fejerL1 N + ∑ k ∈ F, ((k.natAbs : ℂ) / (N + 1 : ℂ)) • fourierLp 1 k
      let S := Finset.range (N + 1) ×ˢ Finset.range (N + 1)
      have hv_mem : sumChars (T := T) F - g ∈ outside F := by
        have hsplit : ∑ p ∈ S, fourierLp (T := T) 1 ((p.1 : ℤ) - p.2) =
            (∑ p ∈ S.filter (fun p => (p.1 : ℤ) - p.2 ∈ F),
              fourierLp (T := T) 1 ((p.1 : ℤ) - p.2)) +
            (∑ p ∈ S.filter (fun p => (p.1 : ℤ) - p.2 ∉ F),
              fourierLp (T := T) 1 ((p.1 : ℤ) - p.2)) :=
          (Finset.sum_filter_add_sum_filter_not S (fun p => (p.1 : ℤ) - p.2 ∈ F) _).symm
        have hfib : ∑ p ∈ S.filter (fun p => (p.1 : ℤ) - p.2 ∈ F),
              fourierLp (T := T) 1 ((p.1 : ℤ) - p.2) =
            ∑ k ∈ F, ((N + 1 - k.natAbs : ℕ) : ℂ) • fourierLp (T := T) 1 k := by
          rw [← Finset.sum_fiberwise_of_maps_to (g := fun p : ℕ × ℕ => (p.1 : ℤ) - p.2)
            (t := F) (fun p hp => (Finset.mem_filter.mp hp).2)]
          refine Finset.sum_congr rfl fun k hk => ?_
          have hfilt : (S.filter (fun p : ℕ × ℕ => (p.1 : ℤ) - p.2 ∈ F)).filter
              (fun p : ℕ × ℕ => (p.1 : ℤ) - p.2 = k) =
              S.filter (fun p : ℕ × ℕ => (p.1 : ℤ) - p.2 = k) := by
            ext p
            simp only [Finset.mem_filter]
            exact ⟨fun ⟨⟨hp, _⟩, hpk⟩ => ⟨hp, hpk⟩, fun ⟨hp, hpk⟩ => ⟨⟨hp, hpk ▸ hk⟩, hpk⟩⟩
          rw [hfilt]
          have hcongr : ∑ p ∈ S.filter (fun p : ℕ × ℕ => (p.1 : ℤ) - p.2 = k),
              fourierLp (T := T) 1 ((p.1 : ℤ) - p.2) =
              ∑ _p ∈ S.filter (fun p : ℕ × ℕ => (p.1 : ℤ) - p.2 = k),
                fourierLp (T := T) 1 k :=
            Finset.sum_congr rfl fun p hp => by rw [(Finset.mem_filter.mp hp).2]
          rw [hcongr, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℂ]
          have hkle : k.natAbs ≤ N := le_trans (Finset.le_sup (f := Int.natAbs) hk) (le_max_left _ _)
          rw [card_diff_eq N k hkle]
        have hpartF : ((N + 1 : ℂ))⁻¹ •
              (∑ p ∈ S.filter (fun p => (p.1 : ℤ) - p.2 ∈ F),
                fourierLp (T := T) 1 ((p.1 : ℤ) - p.2)) +
            ∑ k ∈ F, ((k.natAbs : ℂ) / (N + 1 : ℂ)) • fourierLp (T := T) 1 k =
            sumChars (T := T) F := by
          rw [hfib, Finset.smul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k hk => ?_
          rw [smul_smul, ← add_smul]
          have hkle : k.natAbs ≤ N := le_trans (Finset.le_sup (f := Int.natAbs) hk) (le_max_left _ _)
          have hN0 : ((N + 1 : ℂ)) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero N
          have hsum1 : ((N + 1 : ℂ))⁻¹ * ((N + 1 - k.natAbs : ℕ) : ℂ) +
              (k.natAbs : ℂ) / (N + 1 : ℂ) = 1 := by
            rw [Nat.cast_sub (by omega : k.natAbs ≤ N + 1)]
            push_cast
            field_simp [hN0]
            ring
          rw [hsum1, one_smul]
        have hdiff_eq : sumChars (T := T) F - g =
            -(((N + 1 : ℂ))⁻¹ • ∑ p ∈ S.filter (fun p => (p.1 : ℤ) - p.2 ∉ F),
              fourierLp (T := T) 1 ((p.1 : ℤ) - p.2)) := by
          simp only [g, fejerL1]
          rw [hsplit, smul_add, add_right_comm, hpartF]
          abel
        rw [hdiff_eq]
        refine Submodule.neg_mem _ (Submodule.smul_mem _ _ (Submodule.sum_mem _ fun p hp => ?_))
        refine Submodule.le_topologicalClosure _ (Submodule.subset_span ?_)
        exact ⟨(p.1 : ℤ) - p.2, (Finset.mem_filter.mp hp).2, rfl⟩
      have hdist_le : Metric.infDist (sumChars (T := T) F) (outside (T := T) F) ≤ ‖g‖ := by
        calc Metric.infDist (sumChars (T := T) F) (outside (T := T) F)
            ≤ dist (sumChars (T := T) F) (sumChars (T := T) F - g) :=
              Metric.infDist_le_dist_of_mem hv_mem
          _ = ‖g‖ := by simp
      have hg_norm : ‖g‖ ≤ 1 + M / (N + 1 : ℝ) := by
        calc ‖g‖
            ≤ ‖fejerL1 (T := T) N‖ +
              ‖∑ k ∈ F, ((k.natAbs : ℂ) / (N + 1 : ℂ)) • fourierLp (T := T) 1 k‖ :=
              norm_add_le _ _
          _ ≤ 1 + ∑ k ∈ F, ‖((k.natAbs : ℂ) / (N + 1 : ℂ)) • fourierLp (T := T) 1 k‖ := by
              rw [norm_fejerL1]
              gcongr
              exact norm_sum_le _ _
          _ = 1 + M / (N + 1 : ℝ) := by
              congr 1
              rw [Finset.sum_div]
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [norm_smul, norm_fourierLp_one, mul_one, norm_div, Complex.norm_natCast]
              have hN : ‖((N + 1 : ℂ))‖ = (N + 1 : ℝ) := by
                have : ((N + 1 : ℂ)) = (((N + 1 : ℝ)) : ℂ) := by push_cast; rfl
                rw [this, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
              rw [hN]
      have hMε : M / (N + 1 : ℝ) ≤ ε := by
        have hNpos : (0 : ℝ) < (N + 1 : ℝ) := by positivity
        have hNge : (N₁ : ℝ) ≤ (N : ℝ) := by exact_mod_cast le_max_right (F.sup Int.natAbs) N₁
        rw [div_le_iff₀ hNpos]
        have hlt : M / ε < (N + 1 : ℝ) := by linarith
        have hmul := (div_lt_iff₀ hε).mp hlt
        linarith
      linarith
    · obtain ⟨k₀, hk₀⟩ := hF
      refine (Metric.le_infDist ⟨0, Submodule.zero_mem _⟩).mpr fun v hv => ?_
      have hfc : fourierCoeffCLM (T := T) k₀ (sumChars F - v) = 1 := by
        rw [map_sub, fourierCoeffCLM_sumChars hk₀, fourierCoeffCLM_eq_zero_of_mem_outside hk₀ hv,
          sub_zero]
      have hle := (fourierCoeffCLM (T := T) k₀).le_opNorm (sumChars F - v)
      have hop : ‖fourierCoeffCLM (T := T) k₀‖ ≤ 1 :=
        LinearMap.mkContinuous_norm_le _ zero_le_one _
      calc (1 : ℝ) = ‖(1 : ℂ)‖ := by simp
        _ = ‖fourierCoeffCLM (T := T) k₀ (sumChars F - v)‖ := by rw [hfc]
        _ ≤ ‖fourierCoeffCLM (T := T) k₀‖ * ‖sumChars F - v‖ := hle
        _ ≤ 1 * ‖sumChars F - v‖ := by gcongr
        _ = dist (sumChars F) v := by rw [one_mul, dist_eq_norm]
  · intro F
    constructor
    · rintro ⟨v, hv, hdist⟩
      refine (part1 T (F : Set ℤ)).mp ⟨((sumChars (T := T) F - v : CircleL1 T) : AddCircle T → ℂ),
        L1.integrable_coeFn _, ?_, ?_⟩
      · rw [← L1.norm_eq_integral_norm, ← dist_eq_norm, hdist]
      · intro k hk
        have hkF : k ∈ F := hk
        change fourierCoeffCLM (T := T) k (sumChars F - v) = 1
        rw [map_sub, fourierCoeffCLM_sumChars hkF, fourierCoeffCLM_eq_zero_of_mem_outside hkF hv,
          sub_zero]
    · intro hF
      rcases hF.eq_empty_or_singleton with h | ⟨k, h⟩
      · have hFe : F = ∅ := Finset.coe_eq_empty.mp h
        subst hFe
        refine ⟨fourierLp 1 (0 : ℤ), ?_, ?_⟩
        · refine Submodule.le_topologicalClosure _ (Submodule.subset_span ?_)
          exact ⟨0, by simp, rfl⟩
        · simp [sumChars, dist_eq_norm, norm_fourierLp_one]
      · have hFs : F = {k} := Finset.coe_eq_singleton.mp h
        subst hFs
        refine ⟨0, Submodule.zero_mem _, ?_⟩
        simp [sumChars, dist_eq_norm, norm_fourierLp_one]
