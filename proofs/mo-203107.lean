import OMAStatements.S_mo_203107
import Mathlib

namespace OMA.P_mo_203107

open OMA.S_mo_203107
open MeasureTheory Filter
open scoped Topology unitInterval

private lemma pt_zero (N : ℕ) : pt N 0 = 0 := by
  ext
  simp [pt]

private lemma pt_self {N : ℕ} (hN : 0 < N) : pt N N = 1 := by
  ext
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  simp [pt, hN']

private lemma pt_mono (N : ℕ) : Monotone (pt N) := by
  intro j k hjk
  change (Set.projIcc (0 : ℝ) 1 zero_le_one ((j : ℝ) / (N : ℝ)) : ℝ) ≤
    (Set.projIcc (0 : ℝ) 1 zero_le_one ((k : ℝ) / (N : ℝ)) : ℝ)
  exact Set.monotone_projIcc (zero_le_one : (0 : ℝ) ≤ 1)
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr hjk : (j : ℝ) ≤ (k : ℝ))
      (Nat.cast_nonneg (α := ℝ) N))

private lemma pt_coe_eq {N k : ℕ} (hk : k ≤ N) : ((pt N k : unitInterval) : ℝ) = (k : ℝ) / (N : ℝ) := by
  have h0 : (0 : ℝ) ≤ (k : ℝ) / (N : ℝ) := by positivity
  have h1 : (k : ℝ) / (N : ℝ) ≤ 1 := by
    by_cases hN : N = 0
    · subst hN; simp
    · exact (div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN))).mpr (Nat.cast_le.mpr hk)
  exact congrArg Subtype.val (Set.projIcc_of_mem (zero_le_one : (0 : ℝ) ≤ 1) ⟨h0, h1⟩)

private lemma dist_pt_succ {N k : ℕ} (hk : k < N) :
    dist (pt N (k + 1)) (pt N k) = 1 / (N : ℝ) := by
  rw [Subtype.dist_eq, Real.dist_eq, pt_coe_eq (Nat.succ_le_of_lt hk), pt_coe_eq (Nat.le_of_lt hk)]
  have hsub : ((k + 1 : ℕ) : ℝ) / (N : ℝ) - (k : ℝ) / (N : ℝ) = 1 / (N : ℝ) := by
    push_cast
    ring
  rw [hsub, abs_of_nonneg (by positivity)]

private lemma integrable_mul_of_memLp_two {Ω : Type} {m : MeasurableSpace Ω} {μ : Measure Ω}
    {f g : Ω → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun ω => f ω * g ω) μ :=
  hf.integrable_mul hg

private lemma integrable_sq_of_memLp_two {Ω : Type} {m : MeasurableSpace Ω} {μ : Measure Ω}
    {f : Ω → ℝ} (hf : MemLp f 2 μ) :
    Integrable (fun ω => f ω ^ 2) μ := by
  convert hf.integrable_mul hf using 1
  ext ω
  simp [Pi.mul_apply, sq]

private lemma measurable_finset_sup' {Ω ι : Type*} [MeasurableSpace Ω]
    (s : Finset ι) (hs : s.Nonempty) (f : ι → Ω → ℝ) (hf : ∀ i ∈ s, Measurable (f i)) :
    Measurable (fun ω => s.sup' hs (fun i => f i ω)) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd hs (by simp)
  | @insert a t hat ih =>
    by_cases ht : t.Nonempty
    · have h_eq : (fun ω => (insert a t).sup' hs (fun i => f i ω)) =
          fun ω => max (f a ω) (t.sup' ht (fun i => f i ω)) := by
        ext ω
        exact Finset.sup'_insert ht (fun i => f i ω)
      rw [h_eq]
      exact (hf a (Finset.mem_insert_self a t)).max
        (ih ht (fun i hi => hf i (Finset.mem_insert_of_mem hi)))
    · rw [Finset.not_nonempty_iff_eq_empty] at ht
      subst ht
      simpa using hf a (Finset.mem_singleton_self a)

private lemma integral_mul_condExp_eq {Ω : Type} {m m₀ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hm : m ≤ m₀) {f g : Ω → ℝ}
    (hg_sm : StronglyMeasurable[m] g) (hg : MemLp g 2 μ) (hf : MemLp f 2 μ) :
    ∫ ω, g ω * μ[f | m] ω ∂μ = ∫ ω, g ω * f ω ∂μ := by
  have hgf : Integrable (g * f) μ := hg.integrable_mul hf
  have hf_int : Integrable f μ := hf.integrable one_le_two
  have h_pull : μ[g * f | m] =ᵐ[μ] g * μ[f | m] :=
    condExp_mul_of_stronglyMeasurable_left hg_sm hgf hf_int
  calc
    ∫ ω, g ω * μ[f | m] ω ∂μ = ∫ ω, (g * μ[f | m]) ω ∂μ := rfl
    _ = ∫ ω, μ[g * f | m] ω ∂μ := (integral_congr_ae h_pull).symm
    _ = ∫ ω, (g * f) ω ∂μ := integral_condExp hm
    _ = ∫ ω, g ω * f ω ∂μ := rfl

private lemma memLp_martingale_two {Ω : Type} {m : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ℱ : Filtration unitInterval m} {M : unitInterval → Ω → ℝ}
    (hM_mart : Martingale M ℱ μ) (hM1_L2 : MemLp (M 1) 2 μ) (t : unitInterval) :
    MemLp (M t) 2 μ :=
  (hM1_L2.condExp (m := ℱ t) one_le_two).ae_eq (hM_mart.condExp_ae_eq t.2.2)

private lemma integrable_A {Ω : Type} {m : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ℱ : Filtration unitInterval m} {M A : unitInterval → Ω → ℝ}
    (hM_mart : Martingale M ℱ μ) (hM1_L2 : MemLp (M 1) 2 μ)
    (hM2A_mart : Martingale (fun t ω => M t ω ^ 2 - A t ω) ℱ μ) (t : unitInterval) :
    Integrable (A t) μ := by
  have hMt : MemLp (M t) 2 μ := memLp_martingale_two hM_mart hM1_L2 t
  have hM2 : Integrable (fun ω => M t ω ^ 2) μ := integrable_sq_of_memLp_two hMt
  have hsub : Integrable (fun ω => M t ω ^ 2 - A t ω) μ := hM2A_mart.integrable t
  have hA : (fun ω => M t ω ^ 2 - (M t ω ^ 2 - A t ω)) = A t := by
    ext ω
    ring
  exact hA ▸ hM2.sub hsub

private lemma condExp_sq_sub_ae_eq {Ω : Type} {m : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ℱ : Filtration unitInterval m} {M A : unitInterval → Ω → ℝ}
    (hM_mart : Martingale M ℱ μ) (hM1_L2 : MemLp (M 1) 2 μ)
    (hA_adapt : Adapted ℱ A)
    (hM2A_mart : Martingale (fun t ω => M t ω ^ 2 - A t ω) ℱ μ)
    {s t : unitInterval} (hst : s ≤ t) :
    μ[fun ω => (M t ω - M s ω) ^ 2 | ℱ s] =ᵐ[μ] μ[fun ω => A t ω - A s ω | ℱ s] := by
  have hMs : MemLp (M s) 2 μ := memLp_martingale_two hM_mart hM1_L2 s
  have hMt : MemLp (M t) 2 μ := memLp_martingale_two hM_mart hM1_L2 t
  have hMst_int : Integrable (M s * M t) μ := hMs.integrable_mul hMt
  have hMs2_int : Integrable (fun ω => M s ω ^ 2) μ := integrable_sq_of_memLp_two hMs
  have hAt_int : Integrable (A t) μ := integrable_A hM_mart hM1_L2 hM2A_mart t
  have hAs_int : Integrable (A s) μ := integrable_A hM_mart hM1_L2 hM2A_mart s
  have hM2At_int : Integrable (fun ω => M t ω ^ 2 - A t ω) μ := hM2A_mart.integrable t
  have hMs_sm : StronglyMeasurable[ℱ s] (M s) := hM_mart.stronglyMeasurable s
  have hMs2_sm : StronglyMeasurable[ℱ s] (fun ω => M s ω ^ 2) := hMs_sm.pow 2
  have hAs_sm : StronglyMeasurable[ℱ s] (A s) := (hA_adapt s).stronglyMeasurable
  have h_pull : μ[M s * M t | ℱ s] =ᵐ[μ] fun ω => M s ω ^ 2 := by
    filter_upwards [condExp_mul_of_stronglyMeasurable_left hMs_sm hMst_int (hM_mart.integrable t),
      hM_mart.condExp_ae_eq hst] with ω h1 h2
    simp only [Pi.mul_apply] at h1
    rw [h1, h2, sq]
  have h_Ms2 : μ[fun ω => M s ω ^ 2 | ℱ s] = fun ω => M s ω ^ 2 :=
    condExp_of_stronglyMeasurable (ℱ.le s) hMs2_sm hMs2_int
  have h_As : μ[A s | ℱ s] = A s :=
    condExp_of_stronglyMeasurable (ℱ.le s) hAs_sm hAs_int
  have h_M2A : μ[fun ω => M t ω ^ 2 - A t ω | ℱ s] =ᵐ[μ] fun ω => M s ω ^ 2 - A s ω :=
    hM2A_mart.condExp_ae_eq hst
  have h_eq_fun : (fun ω => (M t ω - M s ω) ^ 2) =
      (fun ω => ((M t ω ^ 2 - A t ω) + A t ω) - (2 : ℝ) * (M s * M t) ω + M s ω ^ 2) := by
    ext ω
    simp only [Pi.mul_apply]
    ring
  rw [h_eq_fun]
  have h1 : μ[fun ω => ((M t ω ^ 2 - A t ω) + A t ω) - (2 : ℝ) * (M s * M t) ω + M s ω ^ 2 | ℱ s] =ᵐ[μ]
      μ[fun ω => ((M t ω ^ 2 - A t ω) + A t ω) - (2 : ℝ) * (M s * M t) ω | ℱ s] +
      μ[fun ω => M s ω ^ 2 | ℱ s] :=
    condExp_add ((hM2At_int.add hAt_int).sub (hMst_int.const_mul 2)) hMs2_int (ℱ s)
  have h2 : μ[fun ω => ((M t ω ^ 2 - A t ω) + A t ω) - (2 : ℝ) * (M s * M t) ω | ℱ s] =ᵐ[μ]
      μ[fun ω => (M t ω ^ 2 - A t ω) + A t ω | ℱ s] -
      μ[fun ω => (2 : ℝ) * (M s * M t) ω | ℱ s] :=
    condExp_sub (hM2At_int.add hAt_int) (hMst_int.const_mul 2) (ℱ s)
  have h3 : μ[fun ω => (M t ω ^ 2 - A t ω) + A t ω | ℱ s] =ᵐ[μ]
      μ[fun ω => M t ω ^ 2 - A t ω | ℱ s] + μ[A t | ℱ s] :=
    condExp_add hM2At_int hAt_int (ℱ s)
  have h4 : μ[fun ω => (2 : ℝ) * (M s * M t) ω | ℱ s] =ᵐ[μ]
      fun ω => (2 : ℝ) * μ[M s * M t | ℱ s] ω := by
    have heq : (fun ω => (2 : ℝ) * (M s * M t) ω) = (2 : ℝ) • (M s * M t) := by
      ext ω; simp [smul_eq_mul]
    rw [heq]
    have hsmul : μ[(2 : ℝ) • (M s * M t) | ℱ s] =ᵐ[μ] (2 : ℝ) • μ[M s * M t | ℱ s] :=
      condExp_smul (2 : ℝ) (M s * M t) (ℱ s)
    filter_upwards [hsmul] with ω hω
    simpa [smul_eq_mul] using hω
  have h5 : μ[fun ω => A t ω - A s ω | ℱ s] =ᵐ[μ] μ[A t | ℱ s] - μ[A s | ℱ s] :=
    condExp_sub hAt_int hAs_int (ℱ s)
  filter_upwards [h1, h2, h3, h4, h5, h_M2A, h_pull] with ω e1 e2 e3 e4 e5 eM2A epull
  simp only [Pi.add_apply, Pi.sub_apply] at e1 e2 e3 e5
  rw [e1, e2, e3, e4, e5, eM2A, epull, h_Ms2, h_As]
  ring

private lemma predVarDisc_ae_eq {Ω : Type} {m : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ℱ : Filtration unitInterval m} {M A : unitInterval → Ω → ℝ}
    (hM_mart : Martingale M ℱ μ) (hM1_L2 : MemLp (M 1) 2 μ)
    (hA_adapt : Adapted ℱ A)
    (hM2A_mart : Martingale (fun t ω => M t ω ^ 2 - A t ω) ℱ μ) (N : ℕ) :
    predVarDisc μ ℱ M N =ᵐ[μ]
      fun ω => ∑ k ∈ Finset.range N,
        μ[fun ω => A (pt N (k + 1)) ω - A (pt N k) ω | ℱ (pt N k)] ω := by
  have hall : ∀ k ∈ Finset.range N,
      μ[fun ω => (M (pt N (k + 1)) ω - M (pt N k) ω) ^ 2 | ℱ (pt N k)] =ᵐ[μ]
      μ[fun ω => A (pt N (k + 1)) ω - A (pt N k) ω | ℱ (pt N k)] :=
    fun k _ => condExp_sq_sub_ae_eq hM_mart hM1_L2 hA_adapt hM2A_mart (pt_mono N (Nat.le_succ k))
  have hfin : ∀ᵐ ω ∂μ, ∀ k ∈ Finset.range N,
      μ[fun ω => (M (pt N (k + 1)) ω - M (pt N k) ω) ^ 2 | ℱ (pt N k)] ω =
      μ[fun ω => A (pt N (k + 1)) ω - A (pt N k) ω | ℱ (pt N k)] ω :=
    (ae_ball_iff (Finset.countable_toSet _)).mpr hall
  filter_upwards [hfin] with ω hω
  simp only [predVarDisc, Finset.sum_apply]
  exact Finset.sum_congr rfl hω

private def AC {Ω : Type} (A : unitInterval → Ω → ℝ) (C : ℝ) (t : unitInterval) (ω : Ω) : ℝ :=
  min (A t ω) C

private def R {Ω : Type} (A : unitInterval → Ω → ℝ) (C : ℝ) (t : unitInterval) (ω : Ω) : ℝ :=
  A t ω - min (A t ω) C

private lemma A_nonneg {Ω : Type} {A : unitInterval → Ω → ℝ}
    (hA_mono : ∀ ω, Monotone fun t => A t ω) (hA_zero : ∀ ω, A 0 ω = 0)
    (t : unitInterval) (ω : Ω) : 0 ≤ A t ω := by
  rw [← hA_zero ω]
  exact hA_mono ω t.2.1

private lemma AC_zero {Ω : Type} {A : unitInterval → Ω → ℝ}
    (hA_zero : ∀ ω, A 0 ω = 0) {C : ℝ} (hC : 0 ≤ C) (ω : Ω) : AC A C 0 ω = 0 := by
  simp [AC, hA_zero ω, min_eq_left hC]

private lemma R_zero {Ω : Type} {A : unitInterval → Ω → ℝ}
    (hA_zero : ∀ ω, A 0 ω = 0) {C : ℝ} (hC : 0 ≤ C) (ω : Ω) : R A C 0 ω = 0 := by
  simp [R, hA_zero ω, min_eq_left hC]

private lemma AC_nonneg {Ω : Type} {A : unitInterval → Ω → ℝ}
    (hA_mono : ∀ ω, Monotone fun t => A t ω) (hA_zero : ∀ ω, A 0 ω = 0)
    {C : ℝ} (hC : 0 ≤ C) (t : unitInterval) (ω : Ω) : 0 ≤ AC A C t ω :=
  le_min (A_nonneg hA_mono hA_zero t ω) hC

private lemma AC_le {Ω : Type} (A : unitInterval → Ω → ℝ) (C : ℝ) (t : unitInterval) (ω : Ω) :
    AC A C t ω ≤ C :=
  min_le_right _ _

private lemma AC_mono {Ω : Type} {A : unitInterval → Ω → ℝ}
    (hA_mono : ∀ ω, Monotone fun t => A t ω) (C : ℝ) (ω : Ω) :
    Monotone fun t => AC A C t ω :=
  fun _ _ hst => min_le_min_right C (hA_mono ω hst)

private lemma R_eq_max {Ω : Type} (A : unitInterval → Ω → ℝ) (C : ℝ) (t : unitInterval) (ω : Ω) :
    R A C t ω = max (A t ω - C) 0 := by
  unfold R
  rcases le_total (A t ω) C with h | h
  · rw [min_eq_left h, max_eq_right (by linarith)]; ring
  · rw [min_eq_right h, max_eq_left (by linarith)]

private lemma R_nonneg {Ω : Type} (A : unitInterval → Ω → ℝ) (C : ℝ) (t : unitInterval) (ω : Ω) :
    0 ≤ R A C t ω := by
  rw [R_eq_max]; exact le_max_right _ _

private lemma R_le_A {Ω : Type} {A : unitInterval → Ω → ℝ}
    (hA_mono : ∀ ω, Monotone fun t => A t ω) (hA_zero : ∀ ω, A 0 ω = 0)
    {C : ℝ} (hC : 0 ≤ C) (t : unitInterval) (ω : Ω) : R A C t ω ≤ A t ω := by
  unfold R
  have := AC_nonneg hA_mono hA_zero hC t ω
  unfold AC at this
  linarith

private lemma R_mono {Ω : Type} {A : unitInterval → Ω → ℝ}
    (hA_mono : ∀ ω, Monotone fun t => A t ω) (C : ℝ) (ω : Ω) :
    Monotone fun t => R A C t ω := by
  intro s t hst
  dsimp only
  rw [R_eq_max, R_eq_max]
  exact max_le_max_right 0 (sub_le_sub_right (hA_mono ω hst) C)

private lemma AC_stronglyMeasurable {Ω : Type} {m : MeasurableSpace Ω}
    {ℱ : Filtration unitInterval m} {A : unitInterval → Ω → ℝ}
    (hA_adapt : Adapted ℱ A) (C : ℝ) (t : unitInterval) :
    StronglyMeasurable[ℱ t] (AC A C t) :=
  ((hA_adapt t).min measurable_const).stronglyMeasurable

private lemma AC_memLp_two {Ω : Type} {m : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ℱ : Filtration unitInterval m} {A : unitInterval → Ω → ℝ}
    (hA_adapt : Adapted ℱ A) (hA_mono : ∀ ω, Monotone fun t => A t ω)
    (hA_zero : ∀ ω, A 0 ω = 0) {C : ℝ} (hC : 0 ≤ C) (t : unitInterval) :
    MemLp (AC A C t) 2 μ := by
  refine MemLp.of_bound ((AC_stronglyMeasurable hA_adapt C t).mono (ℱ.le t)).aestronglyMeasurable C ?_
  filter_upwards with ω
  rw [Real.norm_eq_abs, abs_of_nonneg (AC_nonneg hA_mono hA_zero hC t ω)]
  exact AC_le A C t ω

private lemma R_integrable {Ω : Type} {m : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ℱ : Filtration unitInterval m} {A : unitInterval → Ω → ℝ}
    (hA_adapt : Adapted ℱ A) (hA_mono : ∀ ω, Monotone fun t => A t ω)
    (hA_zero : ∀ ω, A 0 ω = 0) (hA_int : ∀ t, Integrable (A t) μ)
    {C : ℝ} (hC : 0 ≤ C) (t : unitInterval) :
    Integrable (R A C t) μ :=
  (hA_int t).sub ((AC_memLp_two hA_adapt hA_mono hA_zero hC t).integrable one_le_two)

private lemma integral_abs_sum_condExp_R {Ω : Type} {m : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ℱ : Filtration unitInterval m} {A : unitInterval → Ω → ℝ}
    (hA_adapt : Adapted ℱ A) (hA_mono : ∀ ω, Monotone fun t => A t ω)
    (hA_zero : ∀ ω, A 0 ω = 0) (hA_int : ∀ t, Integrable (A t) μ)
    {C : ℝ} (hC : 0 ≤ C) {N : ℕ} (hN : 0 < N) :
    ∫ ω, |∑ k ∈ Finset.range N,
      μ[fun ω => R A C (pt N (k + 1)) ω - R A C (pt N k) ω | ℱ (pt N k)] ω| ∂μ =
    ∫ ω, R A C 1 ω ∂μ := by
  have hnonneg : ∀ k ∈ Finset.range N,
      0 ≤ᵐ[μ] μ[fun ω => R A C (pt N (k + 1)) ω - R A C (pt N k) ω | ℱ (pt N k)] := by
    intro k _
    exact condExp_nonneg (ae_of_all μ fun ω =>
      sub_nonneg.mpr (R_mono hA_mono C ω (pt_mono N (Nat.le_succ k))))
  have hsum_nonneg : ∀ᵐ ω ∂μ, 0 ≤ ∑ k ∈ Finset.range N,
      μ[fun ω => R A C (pt N (k + 1)) ω - R A C (pt N k) ω | ℱ (pt N k)] ω := by
    have hall := (ae_ball_iff (Finset.countable_toSet (Finset.range N))).mpr hnonneg
    filter_upwards [hall] with ω hω
    exact Finset.sum_nonneg hω
  have habs : ∫ ω, |∑ k ∈ Finset.range N,
      μ[fun ω => R A C (pt N (k + 1)) ω - R A C (pt N k) ω | ℱ (pt N k)] ω| ∂μ =
      ∫ ω, ∑ k ∈ Finset.range N,
      μ[fun ω => R A C (pt N (k + 1)) ω - R A C (pt N k) ω | ℱ (pt N k)] ω ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [hsum_nonneg] with ω hω
    exact abs_of_nonneg hω
  rw [habs, integral_finsetSum _ (fun k _ => integrable_condExp)]
  have hstep : ∀ k ∈ Finset.range N,
      ∫ ω, μ[fun ω => R A C (pt N (k + 1)) ω - R A C (pt N k) ω | ℱ (pt N k)] ω ∂μ =
      ∫ ω, (R A C (pt N (k + 1)) ω - R A C (pt N k) ω) ∂μ :=
    fun k _ => integral_condExp (ℱ.le (pt N k))
  rw [Finset.sum_congr rfl hstep]
  have hint_diff : ∀ k ∈ Finset.range N,
      Integrable (fun ω => R A C (pt N (k + 1)) ω - R A C (pt N k) ω) μ :=
    fun k _ => (R_integrable hA_adapt hA_mono hA_zero hA_int hC _).sub
      (R_integrable hA_adapt hA_mono hA_zero hA_int hC _)
  rw [← integral_finsetSum _ hint_diff]
  refine integral_congr_ae (ae_of_all μ fun ω => ?_)
  dsimp only
  rw [Finset.sum_range_sub (fun k => R A C (pt N k) ω) N, pt_self hN, pt_zero, R_zero hA_zero hC ω, sub_zero]

private lemma tendsto_integral_R {Ω : Type} {m : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ℱ : Filtration unitInterval m} {A : unitInterval → Ω → ℝ}
    (hA_adapt : Adapted ℱ A) (hA_mono : ∀ ω, Monotone fun t => A t ω)
    (hA_zero : ∀ ω, A 0 ω = 0) (hA_int : ∀ t, Integrable (A t) μ) :
    Tendsto (fun n : ℕ => ∫ ω, R A (n : ℝ) 1 ω ∂μ) atTop (𝓝 0) := by
  have h0 : ∫ _ : Ω, (0 : ℝ) ∂μ = 0 := integral_zero Ω ℝ
  rw [← h0]
  refine tendsto_integral_of_dominated_convergence (A 1) ?_ (hA_int 1) ?_ ?_
  · intro n
    exact (R_integrable hA_adapt hA_mono hA_zero hA_int (Nat.cast_nonneg n) 1).aestronglyMeasurable
  · intro n
    refine ae_of_all μ fun ω => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (R_nonneg A (n : ℝ) 1 ω)]
    exact R_le_A hA_mono hA_zero (Nat.cast_nonneg n) 1 ω
  · refine ae_of_all μ fun ω => ?_
    refine tendsto_atTop_of_eventually_const (i₀ := Nat.ceil (A 1 ω)) fun n hn => ?_
    have hle : A 1 ω ≤ (n : ℝ) := (Nat.le_ceil (A 1 ω)).trans (Nat.cast_le.mpr hn)
    simp [R, min_eq_left hle]

private noncomputable def osc {Ω : Type} (A : unitInterval → Ω → ℝ) (C : ℝ) (N : ℕ) (ω : Ω) : ℝ :=
  if h : N = 0 then 0
  else (Finset.range N).sup' (Finset.nonempty_range_iff.mpr h)
    (fun k => AC A C (pt N (k + 1)) ω - AC A C (pt N k) ω)

private lemma osc_nonneg {Ω : Type} {A : unitInterval → Ω → ℝ}
    (hA_mono : ∀ ω, Monotone fun t => A t ω) (C : ℝ) (N : ℕ) (ω : Ω) :
    0 ≤ osc A C N ω := by
  unfold osc
  split_ifs with h
  · exact le_refl 0
  · refine le_trans ?_ (Finset.le_sup' (fun k => AC A C (pt N (k + 1)) ω - AC A C (pt N k) ω)
      (Finset.mem_range.mpr (Nat.pos_of_ne_zero h)))
    exact sub_nonneg.mpr (AC_mono hA_mono C ω (pt_mono N (Nat.le_succ 0)))

private lemma osc_le {Ω : Type} {A : unitInterval → Ω → ℝ}
    (hA_mono : ∀ ω, Monotone fun t => A t ω) (hA_zero : ∀ ω, A 0 ω = 0)
    {C : ℝ} (hC : 0 ≤ C) (N : ℕ) (ω : Ω) :
    osc A C N ω ≤ C := by
  unfold osc
  split_ifs with h
  · exact hC
  · refine Finset.sup'_le _ _ fun k _ => ?_
    have h1 : AC A C (pt N (k + 1)) ω ≤ C := AC_le A C _ ω
    have h2 : 0 ≤ AC A C (pt N k) ω := AC_nonneg hA_mono hA_zero hC _ ω
    linarith

private lemma le_osc {Ω : Type} (A : unitInterval → Ω → ℝ) (C : ℝ) {N k : ℕ} (hk : k < N) (ω : Ω) :
    AC A C (pt N (k + 1)) ω - AC A C (pt N k) ω ≤ osc A C N ω := by
  have hN : N ≠ 0 := (Nat.pos_of_ne_zero (by omega)).ne'
  unfold osc
  rw [dif_neg hN]
  exact Finset.le_sup' (fun k => AC A C (pt N (k + 1)) ω - AC A C (pt N k) ω)
    (Finset.mem_range.mpr hk)

private lemma osc_measurable {Ω : Type} {m : MeasurableSpace Ω}
    {ℱ : Filtration unitInterval m} {A : unitInterval → Ω → ℝ}
    (hA_adapt : Adapted ℱ A) (C : ℝ) (N : ℕ) :
    Measurable (osc A C N) := by
  unfold osc
  split_ifs with h
  · exact measurable_const
  · refine measurable_finset_sup' _ _ _ fun k _ => ?_
    have hm1 : Measurable (AC A C (pt N (k + 1))) :=
      ((AC_stronglyMeasurable hA_adapt C (pt N (k + 1))).mono (ℱ.le _)).measurable
    have hm2 : Measurable (AC A C (pt N k)) :=
      ((AC_stronglyMeasurable hA_adapt C (pt N k)).mono (ℱ.le _)).measurable
    exact hm1.sub hm2

private lemma osc_tendsto_zero {Ω : Type} {A : unitInterval → Ω → ℝ}
    (hA_cont : ∀ ω, Continuous fun t => A t ω) (hA_mono : ∀ ω, Monotone fun t => A t ω)
    (C : ℝ) (ω : Ω) :
    Tendsto (fun N => osc A C N ω) atTop (𝓝 0) := by
  have hcont : Continuous (fun t => AC A C t ω) := (hA_cont ω).min continuous_const
  have huc : UniformContinuous (fun t => AC A C t ω) :=
    CompactSpace.uniformContinuous_of_continuous hcont
  rw [Metric.tendsto_atTop]
  intro ε hε
  rw [Metric.uniformContinuous_iff] at huc
  obtain ⟨δ, hδ, hδ_spec⟩ := huc ε hε
  obtain ⟨N₀, hN₀⟩ := exists_nat_one_div_lt hδ
  refine ⟨N₀ + 1, fun N hN => ?_⟩
  have hN_pos : 0 < N := by omega
  have hN_ne : N ≠ 0 := hN_pos.ne'
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (osc_nonneg hA_mono C N ω)]
  unfold osc
  rw [dif_neg hN_ne, Finset.sup'_lt_iff]
  intro k hk
  rw [Finset.mem_range] at hk
  have hdist : dist (pt N (k + 1)) (pt N k) < δ := by
    rw [dist_pt_succ hk]
    have hle : (1 : ℝ) / (N : ℝ) ≤ 1 / ((N₀ : ℝ) + 1) := by
      refine one_div_le_one_div_of_le (by positivity) ?_
      exact_mod_cast hN
    exact lt_of_le_of_lt hle hN₀
  have hspec := hδ_spec hdist
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (AC_mono hA_mono C ω (pt_mono N (Nat.le_succ k))))] at hspec
  exact hspec

private lemma tendsto_integral_osc {Ω : Type} {m : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ℱ : Filtration unitInterval m} {A : unitInterval → Ω → ℝ}
    (hA_adapt : Adapted ℱ A) (hA_cont : ∀ ω, Continuous fun t => A t ω)
    (hA_mono : ∀ ω, Monotone fun t => A t ω) (hA_zero : ∀ ω, A 0 ω = 0)
    {C : ℝ} (hC : 0 ≤ C) :
    Tendsto (fun N => ∫ ω, osc A C N ω ∂μ) atTop (𝓝 0) := by
  have h0 : ∫ _ : Ω, (0 : ℝ) ∂μ = 0 := integral_zero Ω ℝ
  rw [← h0]
  refine tendsto_integral_of_dominated_convergence (fun _ => C) ?_ (integrable_const C) ?_ ?_
  · intro N
    exact (osc_measurable hA_adapt C N).aestronglyMeasurable
  · intro N
    refine ae_of_all μ fun ω => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (osc_nonneg hA_mono C N ω)]
    exact osc_le hA_mono hA_zero hC N ω
  · exact ae_of_all μ fun ω => osc_tendsto_zero hA_cont hA_mono C ω

private lemma integral_sq_sub_sum_condExp_AC_le {Ω : Type} {m : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ℱ : Filtration unitInterval m} {A : unitInterval → Ω → ℝ}
    (hA_adapt : Adapted ℱ A) (hA_mono : ∀ ω, Monotone fun t => A t ω)
    (hA_zero : ∀ ω, A 0 ω = 0) {C : ℝ} (hC : 0 ≤ C) {N : ℕ} (hN : 0 < N) :
    ∫ ω, (AC A C 1 ω - ∑ k ∈ Finset.range N,
      μ[fun ω => AC A C (pt N (k + 1)) ω - AC A C (pt N k) ω | ℱ (pt N k)] ω) ^ 2 ∂μ ≤
    (∫ ω, osc A C N ω ∂μ) * C := by
  let Δ : ℕ → Ω → ℝ := fun k ω => AC A C (pt N (k + 1)) ω - AC A C (pt N k) ω
  let Y : ℕ → Ω → ℝ := fun k => μ[Δ k | ℱ (pt N k)]
  let D : ℕ → Ω → ℝ := fun k ω => Δ k ω - Y k ω
  have hΔ_L2 : ∀ k, MemLp (Δ k) 2 μ := fun k =>
    (AC_memLp_two hA_adapt hA_mono hA_zero hC _).sub (AC_memLp_two hA_adapt hA_mono hA_zero hC _)
  have hY_L2 : ∀ k, MemLp (Y k) 2 μ := fun k =>
    (hΔ_L2 k).condExp (m := ℱ (pt N k)) one_le_two
  have hD_L2 : ∀ k, MemLp (D k) 2 μ := fun k => (hΔ_L2 k).sub (hY_L2 k)
  have hD_sm : ∀ k, StronglyMeasurable[ℱ (pt N (k + 1))] (D k) := by
    intro k
    have hle : ℱ (pt N k) ≤ ℱ (pt N (k + 1)) := ℱ.mono (pt_mono N (Nat.le_succ k))
    have hΔ_sm : StronglyMeasurable[ℱ (pt N (k + 1))] (Δ k) :=
      (AC_stronglyMeasurable hA_adapt C (pt N (k + 1))).sub
        ((AC_stronglyMeasurable hA_adapt C (pt N k)).mono hle)
    have hY_sm : StronglyMeasurable[ℱ (pt N (k + 1))] (Y k) :=
      stronglyMeasurable_condExp.mono hle
    exact hΔ_sm.sub hY_sm
  have horth_lt : ∀ j k, j < k → ∫ ω, D j ω * D k ω ∂μ = 0 := by
    intro j k hjk
    have hle : ℱ (pt N (j + 1)) ≤ ℱ (pt N k) := ℱ.mono (pt_mono N (Nat.succ_le_of_lt hjk))
    have hDj_sm : StronglyMeasurable[ℱ (pt N k)] (D j) := (hD_sm j).mono hle
    have h_eq : ∫ ω, D j ω * Y k ω ∂μ = ∫ ω, D j ω * Δ k ω ∂μ :=
      integral_mul_condExp_eq (ℱ.le (pt N k)) hDj_sm (hD_L2 j) (hΔ_L2 k)
    have h1 : Integrable (fun ω => D j ω * Δ k ω) μ := (hD_L2 j).integrable_mul (hΔ_L2 k)
    have h2 : Integrable (fun ω => D j ω * Y k ω) μ := (hD_L2 j).integrable_mul (hY_L2 k)
    have hsub : (fun ω => D j ω * D k ω) = fun ω => D j ω * Δ k ω - D j ω * Y k ω := by
      ext ω; simp only [D]; ring
    rw [hsub, integral_sub h1 h2, h_eq, sub_self]
  have horth : ∀ j k, j ≠ k → ∫ ω, D j ω * D k ω ∂μ = 0 := by
    intro j k hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact horth_lt j k hlt
    · simpa [mul_comm] using horth_lt k j hgt
  have hvar : ∀ k, ∫ ω, D k ω ^ 2 ∂μ ≤ ∫ ω, Δ k ω ^ 2 ∂μ := by
    intro k
    have hY_sm : StronglyMeasurable[ℱ (pt N k)] (Y k) := stronglyMeasurable_condExp
    have h_eq : ∫ ω, Y k ω * Y k ω ∂μ = ∫ ω, Y k ω * Δ k ω ∂μ :=
      integral_mul_condExp_eq (ℱ.le (pt N k)) hY_sm (hY_L2 k) (hΔ_L2 k)
    have hΔ2_int : Integrable (fun ω => Δ k ω ^ 2) μ := integrable_sq_of_memLp_two (hΔ_L2 k)
    have hY2_int : Integrable (fun ω => Y k ω ^ 2) μ := integrable_sq_of_memLp_two (hY_L2 k)
    have hYΔ_int : Integrable (fun ω => Y k ω * Δ k ω) μ :=
      integrable_mul_of_memLp_two (hY_L2 k) (hΔ_L2 k)
    have h2YΔ_int : Integrable (fun ω => 2 * (Y k ω * Δ k ω)) μ := hYΔ_int.const_mul 2
    have h12_int : Integrable (fun ω => Δ k ω ^ 2 - 2 * (Y k ω * Δ k ω)) μ :=
      hΔ2_int.sub h2YΔ_int
    have hexp : (fun ω => D k ω ^ 2) = fun ω => (Δ k ω ^ 2 - 2 * (Y k ω * Δ k ω)) + Y k ω ^ 2 := by
      ext ω; simp only [D]; ring
    rw [hexp, integral_add h12_int hY2_int, integral_sub hΔ2_int h2YΔ_int, integral_const_mul]
    have hY2_eq : ∫ ω, Y k ω ^ 2 ∂μ = ∫ ω, Y k ω * Y k ω ∂μ := by
      congr 1; ext ω; ring
    have hY2_nonneg : 0 ≤ ∫ ω, Y k ω ^ 2 ∂μ := integral_nonneg fun ω => sq_nonneg _
    linarith
  have htelesc : ∀ ω, AC A C 1 ω - ∑ k ∈ Finset.range N, Y k ω = ∑ k ∈ Finset.range N, D k ω := by
    intro ω
    have hsum : ∑ k ∈ Finset.range N, Δ k ω = AC A C 1 ω := by
      simp only [Δ]
      rw [Finset.sum_range_sub (fun k => AC A C (pt N k) ω) N, pt_self hN, pt_zero, AC_zero hA_zero hC ω, sub_zero]
    rw [← hsum, ← Finset.sum_sub_distrib]
  have hsq_eq : ∫ ω, (AC A C 1 ω - ∑ k ∈ Finset.range N, Y k ω) ^ 2 ∂μ =
      ∑ k ∈ Finset.range N, ∫ ω, D k ω ^ 2 ∂μ := by
    have hfun : (fun ω => (AC A C 1 ω - ∑ k ∈ Finset.range N, Y k ω) ^ 2) =
        fun ω => ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N, D j ω * D k ω := by
      ext ω
      rw [htelesc ω, sq, Finset.sum_mul_sum]
    rw [hfun]
    have hinner_int : ∀ j ∈ Finset.range N, Integrable (fun ω => ∑ k ∈ Finset.range N, D j ω * D k ω) μ :=
      fun j _ => integrable_finsetSum _ fun k _ => integrable_mul_of_memLp_two (hD_L2 j) (hD_L2 k)
    rw [integral_finsetSum _ hinner_int]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [integral_finsetSum _ (fun k _ => integrable_mul_of_memLp_two (hD_L2 j) (hD_L2 k))]
    rw [Finset.sum_eq_single j]
    · congr 1; ext ω; ring
    · intro k _ hkj
      exact horth j k (Ne.symm hkj)
    · intro hnot
      exact absurd hj hnot
  have hΔ2_int : ∀ k ∈ Finset.range N, Integrable (fun ω => Δ k ω ^ 2) μ := fun k _ =>
    integrable_sq_of_memLp_two (hΔ_L2 k)
  have hosc_int : Integrable (osc A C N) μ := by
    refine Integrable.of_bound (osc_measurable hA_adapt C N).aestronglyMeasurable C (ae_of_all μ fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (osc_nonneg hA_mono C N ω)]
    exact osc_le hA_mono hA_zero hC N ω
  calc
    ∫ ω, (AC A C 1 ω - ∑ k ∈ Finset.range N, Y k ω) ^ 2 ∂μ
        = ∑ k ∈ Finset.range N, ∫ ω, D k ω ^ 2 ∂μ := hsq_eq
    _ ≤ ∑ k ∈ Finset.range N, ∫ ω, Δ k ω ^ 2 ∂μ := Finset.sum_le_sum fun k _ => hvar k
    _ = ∫ ω, ∑ k ∈ Finset.range N, Δ k ω ^ 2 ∂μ := (integral_finsetSum _ hΔ2_int).symm
    _ ≤ ∫ ω, osc A C N ω * C ∂μ := by
        refine integral_mono (integrable_finsetSum _ hΔ2_int) (hosc_int.mul_const C) fun ω => ?_
        have hsum_Δ : ∑ k ∈ Finset.range N, Δ k ω = AC A C 1 ω := by
          simp only [Δ]
          rw [Finset.sum_range_sub (fun k => AC A C (pt N k) ω) N, pt_self hN, pt_zero,
            AC_zero hA_zero hC ω, sub_zero]
        calc
          ∑ k ∈ Finset.range N, Δ k ω ^ 2
              ≤ ∑ k ∈ Finset.range N, osc A C N ω * Δ k ω := by
                refine Finset.sum_le_sum fun k hk => ?_
                have hΔ_nonneg : 0 ≤ Δ k ω :=
                  sub_nonneg.mpr (AC_mono hA_mono C ω (pt_mono N (Nat.le_succ k)))
                have hΔ_le : Δ k ω ≤ osc A C N ω := le_osc A C (Finset.mem_range.mp hk) ω
                rw [sq]
                exact mul_le_mul_of_nonneg_right hΔ_le hΔ_nonneg
          _ = osc A C N ω * ∑ k ∈ Finset.range N, Δ k ω := (Finset.mul_sum _ _ _).symm
          _ = osc A C N ω * AC A C 1 ω := by rw [hsum_Δ]
          _ ≤ osc A C N ω * C :=
              mul_le_mul_of_nonneg_left (AC_le A C 1 ω) (osc_nonneg hA_mono C N ω)
    _ = (∫ ω, osc A C N ω ∂μ) * C := integral_mul_const C _

private lemma tendsto_integral_abs_sub_sum_condExp_AC {Ω : Type} {m : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration unitInterval m}
    {A : unitInterval → Ω → ℝ}
    (hA_adapt : Adapted ℱ A) (hA_cont : ∀ ω, Continuous fun t => A t ω)
    (hA_mono : ∀ ω, Monotone fun t => A t ω) (hA_zero : ∀ ω, A 0 ω = 0)
    {C : ℝ} (hC : 0 ≤ C) :
    Tendsto (fun N => ∫ ω, |AC A C 1 ω - ∑ k ∈ Finset.range N,
      μ[fun ω => AC A C (pt N (k + 1)) ω - AC A C (pt N k) ω | ℱ (pt N k)] ω| ∂μ) atTop (𝓝 0) := by
  let F : ℕ → Ω → ℝ := fun N ω => AC A C 1 ω - ∑ k ∈ Finset.range N,
    μ[fun ω => AC A C (pt N (k + 1)) ω - AC A C (pt N k) ω | ℱ (pt N k)] ω
  have hF_L2 : ∀ N, MemLp (F N) 2 μ := by
    intro N
    refine (AC_memLp_two hA_adapt hA_mono hA_zero hC 1).sub ?_
    refine memLp_finsetSum _ fun k _ => ?_
    exact ((AC_memLp_two hA_adapt hA_mono hA_zero hC _).sub
      (AC_memLp_two hA_adapt hA_mono hA_zero hC _)).condExp one_le_two
  have hsq_tendsto : Tendsto (fun N => ∫ ω, F N ω ^ 2 ∂μ) atTop (𝓝 0) := by
    have hmul : Tendsto (fun N => (∫ ω, osc A C N ω ∂μ) * C) atTop (𝓝 0) := by
      simpa using (tendsto_integral_osc hA_adapt hA_cont hA_mono hA_zero hC).mul_const C
    refine squeeze_zero' (Eventually.of_forall fun N => integral_nonneg fun ω => sq_nonneg _)
      (eventually_atTop.mpr ⟨1, fun N hN => integral_sq_sub_sum_condExp_AC_le hA_adapt hA_mono hA_zero hC hN⟩)
      hmul
  rw [Metric.tendsto_atTop]
  intro ε hε
  rw [Metric.tendsto_atTop] at hsq_tendsto
  obtain ⟨N₀, hN₀⟩ := hsq_tendsto (ε * ε) (mul_pos hε hε)
  refine ⟨N₀, fun N hN => ?_⟩
  have hnonneg : 0 ≤ ∫ ω, |F N ω| ∂μ := integral_nonneg fun ω => abs_nonneg _
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg]
  have hsq_lt : ∫ ω, F N ω ^ 2 ∂μ < ε * ε := by
    have h := hN₀ N hN
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun ω => sq_nonneg _)] at h
    exact h
  have hF_abs_int : Integrable (fun ω => |F N ω|) μ := ((hF_L2 N).integrable one_le_two).abs
  have hF_sq_int : Integrable (fun ω => F N ω ^ 2) μ := integrable_sq_of_memLp_two (hF_L2 N)
  have hbound : ∫ ω, |F N ω| ∂μ ≤ ∫ ω, (ε / 2 + F N ω ^ 2 / (2 * ε)) ∂μ := by
    refine integral_mono hF_abs_int ((integrable_const _).add (hF_sq_int.div_const _)) fun ω => ?_
    have hsq : 0 ≤ (|F N ω| - ε) ^ 2 := sq_nonneg _
    have habs_sq : |F N ω| ^ 2 = F N ω ^ 2 := sq_abs _
    have h2ε : 0 < 2 * ε := by positivity
    have hmul_le : 2 * ε * |F N ω| ≤ ε * ε + F N ω ^ 2 := by nlinarith
    have : |F N ω| ≤ (ε * ε + F N ω ^ 2) / (2 * ε) := (le_div_iff₀' h2ε).mpr hmul_le
    calc
      |F N ω| ≤ (ε * ε + F N ω ^ 2) / (2 * ε) := this
      _ = ε / 2 + F N ω ^ 2 / (2 * ε) := by field_simp
  have hcalc : ∫ ω, (ε / 2 + F N ω ^ 2 / (2 * ε)) ∂μ = ε / 2 + (∫ ω, F N ω ^ 2 ∂μ) / (2 * ε) := by
    rw [integral_add (integrable_const _) (hF_sq_int.div_const _), integral_const,
      probReal_univ, one_smul, integral_div]
  rw [hcalc] at hbound
  have hlt2 : (∫ ω, F N ω ^ 2 ∂μ) / (2 * ε) < ε / 2 := by
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * ε)]
    nlinarith
  linarith

theorem main_proof : type_of% @OMA.S_mo_203107.main := by
  intro Ω m μ _ ℱ M hM_mart _ hM1_L2 A hA_adapt hA_cont hA_mono hA_zero hM2A_mart
  have hA_int : ∀ t, Integrable (A t) μ := fun t => integrable_A hM_mart hM1_L2 hM2A_mart t
  have hpred_int : ∀ N, Integrable (predVarDisc μ ℱ M N) μ := by
    intro N
    have h_eq : predVarDisc μ ℱ M N = fun ω => ∑ k ∈ Finset.range N,
        μ[fun ω => (M (pt N (k + 1)) ω - M (pt N k) ω) ^ 2 | ℱ (pt N k)] ω := by
      ext ω
      simp [predVarDisc, Finset.sum_apply]
    rw [h_eq]
    exact integrable_finsetSum _ fun k _ => integrable_condExp
  have hL1 : Tendsto (fun N => ∫ ω, ‖predVarDisc μ ℱ M N ω - A 1 ω‖ ∂μ) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hR_tendsto := tendsto_integral_R hA_adapt hA_mono hA_zero hA_int
    rw [Metric.tendsto_atTop] at hR_tendsto
    obtain ⟨m₀, hm₀⟩ := hR_tendsto (ε / 4) (by positivity)
    let C : ℝ := (m₀ : ℝ)
    have hC : 0 ≤ C := Nat.cast_nonneg m₀
    have hR_lt : ∫ ω, R A C 1 ω ∂μ < ε / 4 := by
      have h := hm₀ m₀ le_rfl
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun ω => R_nonneg A C 1 ω)] at h
      exact h
    have hAC_tendsto := tendsto_integral_abs_sub_sum_condExp_AC (μ := μ) hA_adapt hA_cont hA_mono hA_zero hC
    rw [Metric.tendsto_atTop] at hAC_tendsto
    obtain ⟨N₀, hN₀⟩ := hAC_tendsto (ε / 2) (by positivity)
    refine ⟨max 1 N₀, fun N hN => ?_⟩
    have hN1 : 0 < N := lt_of_lt_of_le Nat.zero_lt_one (le_of_max_le_left hN)
    have hNN0 : N₀ ≤ N := le_of_max_le_right hN
    have hnonneg : 0 ≤ ∫ ω, ‖predVarDisc μ ℱ M N ω - A 1 ω‖ ∂μ :=
      integral_nonneg fun ω => norm_nonneg _
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg]
    have hAC_lt : ∫ ω, |AC A C 1 ω - ∑ k ∈ Finset.range N,
        μ[fun ω => AC A C (pt N (k + 1)) ω - AC A C (pt N k) ω | ℱ (pt N k)] ω| ∂μ < ε / 2 := by
      have h := hN₀ N hNN0
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun ω => abs_nonneg _)] at h
      exact h
    have hsplit : ∀ k ∈ Finset.range N,
        μ[fun ω => A (pt N (k + 1)) ω - A (pt N k) ω | ℱ (pt N k)] =ᵐ[μ]
        μ[fun ω => AC A C (pt N (k + 1)) ω - AC A C (pt N k) ω | ℱ (pt N k)] +
        μ[fun ω => R A C (pt N (k + 1)) ω - R A C (pt N k) ω | ℱ (pt N k)] := by
      intro k _
      have hfun : (fun ω => A (pt N (k + 1)) ω - A (pt N k) ω) =
          (fun ω => (AC A C (pt N (k + 1)) ω - AC A C (pt N k) ω) +
            (R A C (pt N (k + 1)) ω - R A C (pt N k) ω)) := by
        ext ω; simp only [AC, R]; ring
      rw [hfun]
      exact condExp_add
        (((AC_memLp_two hA_adapt hA_mono hA_zero hC _).sub
          (AC_memLp_two hA_adapt hA_mono hA_zero hC _)).integrable one_le_two)
        ((R_integrable hA_adapt hA_mono hA_zero hA_int hC _).sub
          (R_integrable hA_adapt hA_mono hA_zero hA_int hC _)) _
    have hsplit_all : ∀ᵐ ω ∂μ, ∀ k ∈ Finset.range N,
        μ[fun ω => A (pt N (k + 1)) ω - A (pt N k) ω | ℱ (pt N k)] ω =
        μ[fun ω => AC A C (pt N (k + 1)) ω - AC A C (pt N k) ω | ℱ (pt N k)] ω +
        μ[fun ω => R A C (pt N (k + 1)) ω - R A C (pt N k) ω | ℱ (pt N k)] ω :=
      (ae_ball_iff (Finset.countable_toSet _)).mpr hsplit
    have hpw : ∀ᵐ ω ∂μ,
        ‖predVarDisc μ ℱ M N ω - A 1 ω‖ ≤
        |AC A C 1 ω - ∑ k ∈ Finset.range N,
          μ[fun ω => AC A C (pt N (k + 1)) ω - AC A C (pt N k) ω | ℱ (pt N k)] ω| +
        |∑ k ∈ Finset.range N,
          μ[fun ω => R A C (pt N (k + 1)) ω - R A C (pt N k) ω | ℱ (pt N k)] ω| +
        R A C 1 ω := by
      filter_upwards [predVarDisc_ae_eq hM_mart hM1_L2 hA_adapt hM2A_mart N, hsplit_all] with ω hpred hsp
      rw [hpred, Real.norm_eq_abs]
      have hsum_eq : ∑ k ∈ Finset.range N, μ[fun ω => A (pt N (k + 1)) ω - A (pt N k) ω | ℱ (pt N k)] ω =
          (∑ k ∈ Finset.range N, μ[fun ω => AC A C (pt N (k + 1)) ω - AC A C (pt N k) ω | ℱ (pt N k)] ω) +
          (∑ k ∈ Finset.range N, μ[fun ω => R A C (pt N (k + 1)) ω - R A C (pt N k) ω | ℱ (pt N k)] ω) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl hsp
      rw [hsum_eq]
      have hA1 : A 1 ω = AC A C 1 ω + R A C 1 ω := by simp [AC, R]
      have hR1 : 0 ≤ R A C 1 ω := R_nonneg A C 1 ω
      have hdiff :
          (∑ k ∈ Finset.range N, μ[fun ω => AC A C (pt N (k + 1)) ω - AC A C (pt N k) ω | ℱ (pt N k)] ω +
            ∑ k ∈ Finset.range N, μ[fun ω => R A C (pt N (k + 1)) ω - R A C (pt N k) ω | ℱ (pt N k)] ω) -
            A 1 ω =
          -(AC A C 1 ω - ∑ k ∈ Finset.range N,
              μ[fun ω => AC A C (pt N (k + 1)) ω - AC A C (pt N k) ω | ℱ (pt N k)] ω) +
          (∑ k ∈ Finset.range N,
              μ[fun ω => R A C (pt N (k + 1)) ω - R A C (pt N k) ω | ℱ (pt N k)] ω) +
          (-R A C 1 ω) := by
        rw [hA1]; ring
      rw [hdiff]
      calc
        |-(AC A C 1 ω - ∑ k ∈ Finset.range N,
              μ[fun ω => AC A C (pt N (k + 1)) ω - AC A C (pt N k) ω | ℱ (pt N k)] ω) +
            (∑ k ∈ Finset.range N,
              μ[fun ω => R A C (pt N (k + 1)) ω - R A C (pt N k) ω | ℱ (pt N k)] ω) +
            (-R A C 1 ω)|
            ≤ |-(AC A C 1 ω - ∑ k ∈ Finset.range N,
              μ[fun ω => AC A C (pt N (k + 1)) ω - AC A C (pt N k) ω | ℱ (pt N k)] ω) +
              (∑ k ∈ Finset.range N,
              μ[fun ω => R A C (pt N (k + 1)) ω - R A C (pt N k) ω | ℱ (pt N k)] ω)| + |-R A C 1 ω| :=
              abs_add_le _ _
        _ ≤ |-(AC A C 1 ω - ∑ k ∈ Finset.range N,
              μ[fun ω => AC A C (pt N (k + 1)) ω - AC A C (pt N k) ω | ℱ (pt N k)] ω)| +
            |∑ k ∈ Finset.range N,
              μ[fun ω => R A C (pt N (k + 1)) ω - R A C (pt N k) ω | ℱ (pt N k)] ω| + |-R A C 1 ω| :=
              add_le_add (abs_add_le _ _) le_rfl
        _ = |AC A C 1 ω - ∑ k ∈ Finset.range N,
              μ[fun ω => AC A C (pt N (k + 1)) ω - AC A C (pt N k) ω | ℱ (pt N k)] ω| +
            |∑ k ∈ Finset.range N,
              μ[fun ω => R A C (pt N (k + 1)) ω - R A C (pt N k) ω | ℱ (pt N k)] ω| + R A C 1 ω := by
              rw [abs_neg, abs_neg, abs_of_nonneg hR1]
    have hint1 : Integrable (fun ω => |AC A C 1 ω - ∑ k ∈ Finset.range N,
        μ[fun ω => AC A C (pt N (k + 1)) ω - AC A C (pt N k) ω | ℱ (pt N k)] ω|) μ :=
      (((AC_memLp_two hA_adapt hA_mono hA_zero hC 1).integrable one_le_two).sub
        (integrable_finsetSum _ fun _ _ => integrable_condExp)).abs
    have hint2 : Integrable (fun ω => |∑ k ∈ Finset.range N,
        μ[fun ω => R A C (pt N (k + 1)) ω - R A C (pt N k) ω | ℱ (pt N k)] ω|) μ :=
      (integrable_finsetSum _ fun _ _ => integrable_condExp).abs
    have hint12 : Integrable (fun ω => |AC A C 1 ω - ∑ k ∈ Finset.range N,
        μ[fun ω => AC A C (pt N (k + 1)) ω - AC A C (pt N k) ω | ℱ (pt N k)] ω| +
        |∑ k ∈ Finset.range N,
        μ[fun ω => R A C (pt N (k + 1)) ω - R A C (pt N k) ω | ℱ (pt N k)] ω|) μ :=
      hint1.add hint2
    have hint3 : Integrable (R A C 1) μ := R_integrable hA_adapt hA_mono hA_zero hA_int hC 1
    have hle : ∫ ω, ‖predVarDisc μ ℱ M N ω - A 1 ω‖ ∂μ ≤
        (∫ ω, |AC A C 1 ω - ∑ k ∈ Finset.range N,
          μ[fun ω => AC A C (pt N (k + 1)) ω - AC A C (pt N k) ω | ℱ (pt N k)] ω| ∂μ) +
        (∫ ω, |∑ k ∈ Finset.range N,
          μ[fun ω => R A C (pt N (k + 1)) ω - R A C (pt N k) ω | ℱ (pt N k)] ω| ∂μ) +
        (∫ ω, R A C 1 ω ∂μ) := by
      calc
        ∫ ω, ‖predVarDisc μ ℱ M N ω - A 1 ω‖ ∂μ
            ≤ ∫ ω, (|AC A C 1 ω - ∑ k ∈ Finset.range N,
                μ[fun ω => AC A C (pt N (k + 1)) ω - AC A C (pt N k) ω | ℱ (pt N k)] ω| +
              |∑ k ∈ Finset.range N,
                μ[fun ω => R A C (pt N (k + 1)) ω - R A C (pt N k) ω | ℱ (pt N k)] ω| +
              R A C 1 ω) ∂μ :=
            integral_mono_ae ((hpred_int N).sub (hA_int 1)).norm (hint12.add hint3) hpw
        _ = (∫ ω, |AC A C 1 ω - ∑ k ∈ Finset.range N,
              μ[fun ω => AC A C (pt N (k + 1)) ω - AC A C (pt N k) ω | ℱ (pt N k)] ω| ∂μ) +
            (∫ ω, |∑ k ∈ Finset.range N,
              μ[fun ω => R A C (pt N (k + 1)) ω - R A C (pt N k) ω | ℱ (pt N k)] ω| ∂μ) +
            (∫ ω, R A C 1 ω ∂μ) := by
            rw [integral_add hint12 hint3, integral_add hint1 hint2]
    rw [integral_abs_sum_condExp_R hA_adapt hA_mono hA_zero hA_int hC hN1] at hle
    linarith
  rw [tendstoInMeasure_iff_measureReal_norm]
  intro ε hε
  refine squeeze_zero (fun N => measureReal_nonneg) (fun N => ?_)
    (by simpa using hL1.div_const ε)
  rw [le_div_iff₀' hε]
  exact mul_meas_ge_le_integral_of_nonneg (ae_of_all μ fun ω => norm_nonneg _)
    ((hpred_int N).sub (hA_int 1)).norm ε

end OMA.P_mo_203107

theorem OMA.solution : type_of% @OMA.S_mo_203107.main :=
  OMA.P_mo_203107.main_proof
