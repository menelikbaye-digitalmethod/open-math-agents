import OMAStatements.S_mo_497485
import Mathlib

/-!
Proof of MO 497485 (infinite-dimensional Banach-space Hartman-Grobman conjugacy and
surjectivity without Brouwer's fixed point theorem).
Credit: @Andyi955
-/

namespace HartmanGrobman497485

private lemma norm_eq_zero_of_le_pow_mul {c D r : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1)
    (hr0 : 0 ≤ r) (h : ∀ n : ℕ, r ≤ c ^ n * D) : r = 0 := by
  have hlim : Filter.Tendsto (fun n : ℕ => c ^ n * D) Filter.atTop (nhds (0 * D)) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hc0 hc1).mul_const D
  simp only [zero_mul] at hlim
  have hle : r ≤ 0 := ge_of_tendsto' hlim h
  exact le_antisymm hle hr0

private noncomputable def mkBCF {X E : Type} [TopologicalSpace X] [NormedAddCommGroup E]
    (f : X → E) (hf : Continuous f) (C : ℝ) (hC : ∀ x, ‖f x‖ ≤ C) :
    BoundedContinuousFunction X E :=
  BoundedContinuousFunction.mkOfBound ⟨f, hf⟩ (2 * C) fun x y => by
    rw [dist_eq_norm]
    change ‖f x - f y‖ ≤ 2 * C
    linarith [norm_sub_le (f x) (f y), hC x, hC y]

private lemma mkBCF_apply {X E : Type} [TopologicalSpace X] [NormedAddCommGroup E]
    (f : X → E) (hf : Continuous f) (C : ℝ) (hC : ∀ x, ‖f x‖ ≤ C) (x : X) :
    mkBCF f hf C hC x = f x := rfl

section Helpers

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

/-- Invert `F = A + ψ` via Banach contraction when `‖A⁻¹‖ * δ ≤ 1 / 2`. -/
private lemma exists_Finv
    (A : X ≃L[ℝ] X) (ψ : X → X) (δ : NNReal)
    (hAinv_δ : ‖A.symm.toContinuousLinearMap‖ * (δ : ℝ) ≤ 1 / 2)
    (hψ0 : ψ 0 = 0)
    (hψ_dist : ∀ x y, ‖ψ x - ψ y‖ ≤ (δ : ℝ) * ‖x - y‖) :
    ∃ Finv : X → X,
      Continuous Finv ∧
      Finv 0 = 0 ∧
      (∀ y, A (Finv y) + ψ (Finv y) = y) ∧
      (∀ x, Finv (A x + ψ x) = x) := by
  set half : NNReal := ⟨1 / 2, by norm_num⟩
  have hstep_contr : ∀ y : X, ContractingWith half (fun x => A.symm y - A.symm (ψ x)) := by
    intro y
    refine ⟨by change (1 / 2 : ℝ) < 1; norm_num, ?_⟩
    refine LipschitzWith.of_dist_le_mul fun x₁ x₂ => ?_
    rw [dist_eq_norm, dist_eq_norm]
    have hsub : (A.symm y - A.symm (ψ x₁)) - (A.symm y - A.symm (ψ x₂)) =
        A.symm (ψ x₂ - ψ x₁) := by
      rw [map_sub]
      abel
    rw [hsub]
    calc ‖A.symm (ψ x₂ - ψ x₁)‖
        ≤ ‖A.symm.toContinuousLinearMap‖ * ‖ψ x₂ - ψ x₁‖ :=
          A.symm.toContinuousLinearMap.le_opNorm _
      _ ≤ ‖A.symm.toContinuousLinearMap‖ * ((δ : ℝ) * ‖x₂ - x₁‖) :=
          mul_le_mul_of_nonneg_left (hψ_dist x₂ x₁) (norm_nonneg _)
      _ = (‖A.symm.toContinuousLinearMap‖ * (δ : ℝ)) * ‖x₁ - x₂‖ := by
          rw [norm_sub_rev, mul_assoc]
      _ ≤ (half : ℝ) * ‖x₁ - x₂‖ :=
          mul_le_mul_of_nonneg_right hAinv_δ (norm_nonneg _)
  let Finv : X → X := fun y =>
    (hstep_contr y).fixedPoint (fun x => A.symm y - A.symm (ψ x))
  have hFinv_eq : ∀ y, Finv y = A.symm y - A.symm (ψ (Finv y)) := fun y =>
    ((hstep_contr y).fixedPoint_isFixedPt).symm
  have hF_Finv : ∀ y, A (Finv y) + ψ (Finv y) = y := by
    intro y
    have h1 : A (Finv y) = y - ψ (Finv y) := by
      have h2 := congrArg A (hFinv_eq y)
      simpa [map_sub] using h2
    rw [h1, sub_add_cancel]
  have hFinv_F : ∀ x, Finv (A x + ψ x) = x := by
    intro x
    have hfix : A.symm (A x + ψ x) - A.symm (ψ x) = x := by
      rw [map_add, A.symm_apply_apply, add_sub_cancel_right]
    exact ((hstep_contr (A x + ψ x)).fixedPoint_unique hfix).symm
  have hFinv0 : Finv 0 = 0 := by
    have hF0 : A 0 + ψ 0 = 0 := by simp [hψ0]
    calc Finv 0 = Finv (A 0 + ψ 0) := by rw [hF0]
      _ = 0 := hFinv_F 0
  have hFinv_lip : ∀ y₁ y₂, ‖Finv y₁ - Finv y₂‖ ≤ 2 * ‖A.symm.toContinuousLinearMap‖ * ‖y₁ - y₂‖ := by
    intro y₁ y₂
    have hsub : Finv y₁ - Finv y₂ =
        A.symm (y₁ - y₂) - A.symm (ψ (Finv y₁) - ψ (Finv y₂)) := by
      have he1 := hFinv_eq y₁
      have he2 := hFinv_eq y₂
      calc Finv y₁ - Finv y₂
          = (A.symm y₁ - A.symm (ψ (Finv y₁))) - (A.symm y₂ - A.symm (ψ (Finv y₂))) := by
            rw [← he1, ← he2]
        _ = (A.symm y₁ - A.symm y₂) - (A.symm (ψ (Finv y₁)) - A.symm (ψ (Finv y₂))) := by abel
        _ = A.symm (y₁ - y₂) - A.symm (ψ (Finv y₁) - ψ (Finv y₂)) := by
            rw [map_sub, map_sub]
    have h1 : ‖Finv y₁ - Finv y₂‖ ≤
        ‖A.symm (y₁ - y₂)‖ + ‖A.symm (ψ (Finv y₁) - ψ (Finv y₂))‖ := by
      rw [hsub]
      exact norm_sub_le _ _
    have h2 : ‖A.symm (y₁ - y₂)‖ ≤ ‖A.symm.toContinuousLinearMap‖ * ‖y₁ - y₂‖ :=
      A.symm.toContinuousLinearMap.le_opNorm _
    have h3 : ‖A.symm (ψ (Finv y₁) - ψ (Finv y₂))‖ ≤ (1 / 2 : ℝ) * ‖Finv y₁ - Finv y₂‖ :=
      calc ‖A.symm (ψ (Finv y₁) - ψ (Finv y₂))‖
          ≤ ‖A.symm.toContinuousLinearMap‖ * ‖ψ (Finv y₁) - ψ (Finv y₂)‖ :=
            A.symm.toContinuousLinearMap.le_opNorm _
        _ ≤ ‖A.symm.toContinuousLinearMap‖ * ((δ : ℝ) * ‖Finv y₁ - Finv y₂‖) :=
            mul_le_mul_of_nonneg_left (hψ_dist _ _) (norm_nonneg _)
        _ = (‖A.symm.toContinuousLinearMap‖ * (δ : ℝ)) * ‖Finv y₁ - Finv y₂‖ := by ring
        _ ≤ (1 / 2 : ℝ) * ‖Finv y₁ - Finv y₂‖ :=
            mul_le_mul_of_nonneg_right hAinv_δ (norm_nonneg _)
    linarith
  have hFinv_cont : Continuous Finv := by
    refine (LipschitzWith.of_dist_le_mul
      (K := ⟨2 * ‖A.symm.toContinuousLinearMap‖, by positivity⟩) ?_).continuous
    intro y₁ y₂
    rw [dist_eq_norm, dist_eq_norm]
    exact hFinv_lip y₁ y₂
  exact ⟨Finv, hFinv_cont, hFinv0, hF_Finv, hFinv_F⟩

/-- Construct a bounded continuous conjugacy perturbation `Φ₀` with `Φ₀ 0 = 0` solving
`A (x + Φ₀ x) = F x + Φ₀ (F x)`. -/
private lemma exists_conj_phi
    (A : X ≃L[ℝ] X) (Ps Pu : X →L[ℝ] X) (c : ℝ)
    (hc0 : 0 ≤ c) (hc1 : c < 1)
    (hsum : ∀ x, Ps x + Pu x = x)
    (hPu_Ps : ∀ x, Pu (Ps x) = 0)
    (hPs_Pu : ∀ x, Ps (Pu x) = 0)
    (hPs_comm : ∀ x, Ps (A x) = A (Ps x))
    (hPu_comm : ∀ x, Pu (A x) = A (Pu x))
    (hPs_symm : ∀ x, Ps (A.symm x) = A.symm (Ps x))
    (hAs : ∀ x, ‖A (Ps x)‖ ≤ c * ‖Ps x‖)
    (hAu : ∀ x, ‖A.symm (Pu x)‖ ≤ c * ‖Pu x‖)
    (ψ Finv : X → X) (Mψ : ℝ)
    (hψ0 : ψ 0 = 0)
    (hψ_cont : Continuous ψ)
    (hψ_bound : ∀ x, ‖ψ x‖ ≤ Mψ)
    (hFinv_cont : Continuous Finv)
    (hFinv0 : Finv 0 = 0)
    (hFinv_F : ∀ x, Finv (A x + ψ x) = x) :
    ∃ Φ₀ : X → X,
      Continuous Φ₀ ∧
      Φ₀ 0 = 0 ∧
      Bornology.IsBounded (Set.range Φ₀) ∧
      ∀ x, A (x + Φ₀ x) = (A x + ψ x) + Φ₀ (A x + ψ x) := by
  let F : X → X := fun x => A x + ψ x
  have hF_cont : Continuous F := A.continuous.add hψ_cont
  have hF0 : F 0 = 0 := by simp [F, hψ0]
  let η : X → X := fun y => - A.symm (ψ (Finv y))
  have hη_F : ∀ x, η (F x) = - A.symm (ψ x) := fun x => by
    dsimp only [η, F]
    rw [hFinv_F]
  have hη0 : η 0 = 0 := by simp [η, hFinv0, hψ0]
  have hη_cont : Continuous η := (A.symm.continuous.comp (hψ_cont.comp hFinv_cont)).neg
  have hη_bound : ∀ y, ‖η y‖ ≤ ‖A.symm.toContinuousLinearMap‖ * Mψ := fun y => by
    dsimp only [η]
    rw [norm_neg]
    exact (A.symm.toContinuousLinearMap.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (hψ_bound _) (norm_nonneg _))

  have hEs_closed : IsClosed (Pu.ker : Set X) := isClosed_singleton.preimage Pu.continuous
  have hEu_closed : IsClosed (Ps.ker : Set X) := isClosed_singleton.preimage Ps.continuous
  have : CompleteSpace Pu.ker := hEs_closed.completeSpace_coe
  have : CompleteSpace Ps.ker := hEu_closed.completeSpace_coe

  have hEs_A_norm : ∀ v : Pu.ker, ‖A v.1‖ ≤ c * ‖v‖ := fun v => by
    have hPs : Ps v.1 = v.1 := by
      have h1 := hsum v.1
      have h2 : Pu v.1 = 0 := v.2
      rw [h2, add_zero] at h1
      exact h1
    simpa [hPs] using hAs v.1
  have hEu_Ainv_norm : ∀ v : Ps.ker, ‖A.symm v.1‖ ≤ c * ‖v‖ := fun v => by
    have hPu : Pu v.1 = v.1 := by
      have h1 := hsum v.1
      have h2 : Ps v.1 = 0 := v.2
      rw [h2, zero_add] at h1
      exact h1
    simpa [hPu] using hAu v.1

  let S1 : (BoundedContinuousFunction X Pu.ker × BoundedContinuousFunction X Ps.ker) →
      BoundedContinuousFunction X Pu.ker := fun p =>
    let f1 : X → Pu.ker := fun x =>
      ⟨A (p.1 (Finv x)).1 + A (Ps (η x)), by
        change Pu (A (p.1 (Finv x)).1 + A (Ps (η x))) = 0
        have h1 : Pu (p.1 (Finv x)).1 = 0 := (p.1 (Finv x)).2
        rw [map_add, hPu_comm, hPu_comm, h1, hPu_Ps, map_zero, add_zero]⟩
    have hf1 : Continuous f1 :=
      Continuous.subtype_mk
        ((A.continuous.comp (continuous_subtype_val.comp (p.1.continuous.comp hFinv_cont))).add
          (A.continuous.comp (Ps.continuous.comp hη_cont)))
        (fun x => (f1 x).2)
    let C1 : ℝ :=
      c * ‖p.1‖ + ‖A.toContinuousLinearMap‖ * (‖Ps‖ * (‖A.symm.toContinuousLinearMap‖ * Mψ))
    have hC1 : ∀ x, ‖f1 x‖ ≤ C1 := fun x =>
      (norm_add_le (A (p.1 (Finv x)).1) (A (Ps (η x)))).trans
        (add_le_add
          ((hEs_A_norm (p.1 (Finv x))).trans
            (mul_le_mul_of_nonneg_left (p.1.norm_coe_le_norm (Finv x)) hc0))
          ((A.toContinuousLinearMap.le_opNorm (Ps (η x))).trans
            (mul_le_mul_of_nonneg_left
              ((Ps.le_opNorm (η x)).trans (mul_le_mul_of_nonneg_left (hη_bound x) (norm_nonneg _)))
              (norm_nonneg _))))
    mkBCF f1 hf1 C1 hC1
  let S2 : (BoundedContinuousFunction X Pu.ker × BoundedContinuousFunction X Ps.ker) →
      BoundedContinuousFunction X Ps.ker := fun p =>
    let f2 : X → Ps.ker := fun x =>
      ⟨A.symm (p.2 (F x)).1 + A.symm (Pu (ψ x)), by
        change Ps (A.symm (p.2 (F x)).1 + A.symm (Pu (ψ x))) = 0
        have h1 : Ps (p.2 (F x)).1 = 0 := (p.2 (F x)).2
        rw [map_add, hPs_symm, hPs_symm, h1, hPs_Pu, map_zero, add_zero]⟩
    have hf2 : Continuous f2 :=
      Continuous.subtype_mk
        ((A.symm.continuous.comp (continuous_subtype_val.comp (p.2.continuous.comp hF_cont))).add
          (A.symm.continuous.comp (Pu.continuous.comp hψ_cont)))
        (fun x => (f2 x).2)
    let C2 : ℝ := c * ‖p.2‖ + ‖A.symm.toContinuousLinearMap‖ * (‖Pu‖ * Mψ)
    have hC2 : ∀ x, ‖f2 x‖ ≤ C2 := fun x =>
      (norm_add_le (A.symm (p.2 (F x)).1) (A.symm (Pu (ψ x)))).trans
        (add_le_add
          ((hEu_Ainv_norm (p.2 (F x))).trans
            (mul_le_mul_of_nonneg_left (p.2.norm_coe_le_norm (F x)) hc0))
          ((A.symm.toContinuousLinearMap.le_opNorm (Pu (ψ x))).trans
            (mul_le_mul_of_nonneg_left
              ((Pu.le_opNorm (ψ x)).trans (mul_le_mul_of_nonneg_left (hψ_bound x) (norm_nonneg _)))
              (norm_nonneg _))))
    mkBCF f2 hf2 C2 hC2
  let Smap : (BoundedContinuousFunction X Pu.ker × BoundedContinuousFunction X Ps.ker) →
      (BoundedContinuousFunction X Pu.ker × BoundedContinuousFunction X Ps.ker) :=
    fun p => (S1 p, S2 p)

  set cNN : NNReal := ⟨c, hc0⟩
  have hS_contr : ContractingWith cNN Smap := by
    refine ⟨hc1, LipschitzWith.of_dist_le_mul fun p₁ p₂ => ?_⟩
    rw [dist_eq_norm, dist_eq_norm]
    have hnorm_nonneg : 0 ≤ c * ‖p₁ - p₂‖ := mul_nonneg hc0 (norm_nonneg _)
    rw [Prod.norm_def]
    refine max_le ?_ ?_
    · refine (BoundedContinuousFunction.norm_le hnorm_nonneg).mpr fun x => ?_
      change ‖(A (p₁.1 (Finv x)).1 + A (Ps (η x))) - (A (p₂.1 (Finv x)).1 + A (Ps (η x)))‖ ≤ _
      rw [add_sub_add_right_eq_sub, ← map_sub]
      have hmem : (p₁.1 (Finv x) - p₂.1 (Finv x) : Pu.ker).1 =
          (p₁.1 (Finv x)).1 - (p₂.1 (Finv x)).1 := rfl
      calc ‖A ((p₁.1 (Finv x)).1 - (p₂.1 (Finv x)).1)‖
          = ‖A (p₁.1 (Finv x) - p₂.1 (Finv x) : Pu.ker).1‖ := by rw [hmem]
        _ ≤ c * ‖(p₁.1 - p₂.1) (Finv x)‖ := hEs_A_norm (p₁.1 (Finv x) - p₂.1 (Finv x))
        _ ≤ c * ‖p₁.1 - p₂.1‖ := mul_le_mul_of_nonneg_left ((p₁.1 - p₂.1).norm_coe_le_norm _) hc0
        _ ≤ c * ‖p₁ - p₂‖ := mul_le_mul_of_nonneg_left (norm_fst_le (p₁ - p₂)) hc0
    · refine (BoundedContinuousFunction.norm_le hnorm_nonneg).mpr fun x => ?_
      change ‖(A.symm (p₁.2 (F x)).1 + A.symm (Pu (ψ x))) -
          (A.symm (p₂.2 (F x)).1 + A.symm (Pu (ψ x)))‖ ≤ _
      rw [add_sub_add_right_eq_sub, ← map_sub]
      have hmem : (p₁.2 (F x) - p₂.2 (F x) : Ps.ker).1 =
          (p₁.2 (F x)).1 - (p₂.2 (F x)).1 := rfl
      calc ‖A.symm ((p₁.2 (F x)).1 - (p₂.2 (F x)).1)‖
          = ‖A.symm (p₁.2 (F x) - p₂.2 (F x) : Ps.ker).1‖ := by rw [hmem]
        _ ≤ c * ‖(p₁.2 - p₂.2) (F x)‖ := hEu_Ainv_norm (p₁.2 (F x) - p₂.2 (F x))
        _ ≤ c * ‖p₁.2 - p₂.2‖ := mul_le_mul_of_nonneg_left ((p₁.2 - p₂.2).norm_coe_le_norm _) hc0
        _ ≤ c * ‖p₁ - p₂‖ := mul_le_mul_of_nonneg_left (norm_snd_le (p₁ - p₂)) hc0

  let pΦ := hS_contr.fixedPoint Smap
  have hpΦ_fix : Smap pΦ = pΦ := hS_contr.fixedPoint_isFixedPt
  have hpΦ1 : ∀ x, (pΦ.1 x).1 = A (pΦ.1 (Finv x)).1 + A (Ps (η x)) := fun x =>
    (congrArg (fun p : BoundedContinuousFunction X Pu.ker × BoundedContinuousFunction X Ps.ker =>
      (p.1 x).1) hpΦ_fix).symm
  have hpΦ2 : ∀ x, (pΦ.2 x).1 = A.symm (pΦ.2 (F x)).1 + A.symm (Pu (ψ x)) := fun x =>
    (congrArg (fun p : BoundedContinuousFunction X Pu.ker × BoundedContinuousFunction X Ps.ker =>
      (p.2 x).1) hpΦ_fix).symm

  let Φ₀ : X → X := fun x => (pΦ.1 x).1 + (pΦ.2 x).1
  have hΦ₀_cont : Continuous Φ₀ :=
    (continuous_subtype_val.comp pΦ.1.continuous).add (continuous_subtype_val.comp pΦ.2.continuous)
  have hΦ₀_bdd : Bornology.IsBounded (Set.range Φ₀) := by
    refine isBounded_iff_forall_norm_le.mpr ⟨‖pΦ.1‖ + ‖pΦ.2‖, ?_⟩
    rintro _ ⟨x, rfl⟩
    exact (norm_add_le _ _).trans (add_le_add (pΦ.1.norm_coe_le_norm x) (pΦ.2.norm_coe_le_norm x))
  have hΦ₀_conj : ∀ x, A (x + Φ₀ x) = F x + Φ₀ (F x) := by
    intro x
    have hAη : A (Ps (η (F x))) = - Ps (ψ x) := by
      rw [hη_F, map_neg, map_neg, ← hPs_comm, A.apply_symm_apply]
    have hs : (pΦ.1 (F x)).1 = A (pΦ.1 x).1 - Ps (ψ x) := by
      rw [hpΦ1 (F x), hFinv_F, hAη, sub_eq_add_neg]
    have hu : (pΦ.2 (F x)).1 = A (pΦ.2 x).1 - Pu (ψ x) := by
      have h1 := congrArg A (hpΦ2 x)
      rw [map_add, A.apply_symm_apply, A.apply_symm_apply] at h1
      exact eq_sub_of_add_eq h1.symm
    have hsumΦ : Φ₀ (F x) = A (Φ₀ x) - ψ x := by
      dsimp only [Φ₀]
      rw [hs, hu, map_add]
      have hψsum := hsum (ψ x)
      calc A (pΦ.1 x).1 - Ps (ψ x) + (A (pΦ.2 x).1 - Pu (ψ x))
          = A (pΦ.1 x).1 + A (pΦ.2 x).1 - (Ps (ψ x) + Pu (ψ x)) := by abel
        _ = A (pΦ.1 x).1 + A (pΦ.2 x).1 - ψ x := by rw [hψsum]
    dsimp only [F]
    rw [hsumΦ, map_add]
    abel
  have hΦ₀_zero : Φ₀ 0 = 0 := by
    have hs0 : (pΦ.1 0).1 = 0 := by
      have h1 : (pΦ.1 0).1 = A (pΦ.1 0).1 := by simpa [hFinv0, hη0] using hpΦ1 0
      have h2 : ‖(pΦ.1 0).1‖ ≤ c * ‖(pΦ.1 0).1‖ := by
        conv_lhs => rw [h1]
        exact hEs_A_norm (pΦ.1 0)
      have h3 : ‖(pΦ.1 0).1‖ = 0 := by nlinarith [norm_nonneg (pΦ.1 0).1]
      exact norm_eq_zero.mp h3
    have hu0 : (pΦ.2 0).1 = 0 := by
      have h1 : (pΦ.2 0).1 = A.symm (pΦ.2 0).1 := by simpa [hF0, hψ0] using hpΦ2 0
      have h2 : ‖(pΦ.2 0).1‖ ≤ c * ‖(pΦ.2 0).1‖ := by
        conv_lhs => rw [h1]
        exact hEu_Ainv_norm (pΦ.2 0)
      have h3 : ‖(pΦ.2 0).1‖ = 0 := by nlinarith [norm_nonneg (pΦ.2 0).1]
      exact norm_eq_zero.mp h3
    dsimp only [Φ₀]
    rw [hs0, hu0, add_zero]
  exact ⟨Φ₀, hΦ₀_cont, hΦ₀_zero, hΦ₀_bdd, hΦ₀_conj⟩

/-- Construct a bounded continuous inverse conjugacy `g = id + Ψ` solving `F (g x) = g (A x)`. -/
private lemma exists_inv_conj_g
    (A : X ≃L[ℝ] X) (Ps Pu : X →L[ℝ] X) (c q : ℝ) (δ : NNReal)
    (hc0 : 0 ≤ c) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hsum : ∀ x, Ps x + Pu x = x)
    (hPu_Ps : ∀ x, Pu (Ps x) = 0)
    (hPs_Pu : ∀ x, Ps (Pu x) = 0)
    (hPu_comm : ∀ x, Pu (A x) = A (Pu x))
    (hPs_symm : ∀ x, Ps (A.symm x) = A.symm (Ps x))
    (hAs : ∀ x, ‖A (Ps x)‖ ≤ c * ‖Ps x‖)
    (hAu : ∀ x, ‖A.symm (Pu x)‖ ≤ c * ‖Pu x‖)
    (hPs_δ : c + 2 * ‖Ps‖ * (δ : ℝ) ≤ q)
    (hPu_δ : c + 2 * (‖A.symm.toContinuousLinearMap‖ * ‖Pu‖) * (δ : ℝ) ≤ q)
    (ψ : X → X) (Mψ : ℝ)
    (hψ_cont : Continuous ψ)
    (hψ_bound : ∀ x, ‖ψ x‖ ≤ Mψ)
    (hψ_dist : ∀ x y, ‖ψ x - ψ y‖ ≤ (δ : ℝ) * ‖x - y‖) :
    ∃ Ψ : X → X,
      Continuous Ψ ∧
      (∃ MΨ : ℝ, 0 ≤ MΨ ∧ ∀ x, ‖Ψ x‖ ≤ MΨ) ∧
      ∀ x, A (x + Ψ x) + ψ (x + Ψ x) = A x + Ψ (A x) := by
  have hEs_closed : IsClosed (Pu.ker : Set X) := isClosed_singleton.preimage Pu.continuous
  have hEu_closed : IsClosed (Ps.ker : Set X) := isClosed_singleton.preimage Ps.continuous
  have : CompleteSpace Pu.ker := hEs_closed.completeSpace_coe
  have : CompleteSpace Ps.ker := hEu_closed.completeSpace_coe

  have hEs_A_norm : ∀ v : Pu.ker, ‖A v.1‖ ≤ c * ‖v‖ := fun v => by
    have hPs : Ps v.1 = v.1 := by
      have h1 := hsum v.1
      have h2 : Pu v.1 = 0 := v.2
      rw [h2, add_zero] at h1
      exact h1
    simpa [hPs] using hAs v.1
  have hEu_Ainv_norm : ∀ v : Ps.ker, ‖A.symm v.1‖ ≤ c * ‖v‖ := fun v => by
    have hPu : Pu v.1 = v.1 := by
      have h1 := hsum v.1
      have h2 : Ps v.1 = 0 := v.2
      rw [h2, zero_add] at h1
      exact h1
    simpa [hPu] using hAu v.1

  let T1 : (BoundedContinuousFunction X Pu.ker × BoundedContinuousFunction X Ps.ker) →
      BoundedContinuousFunction X Pu.ker := fun p =>
    let f1 : X → Pu.ker := fun x =>
      ⟨A (p.1 (A.symm x)).1 +
        Ps (ψ (A.symm x + (p.1 (A.symm x)).1 + (p.2 (A.symm x)).1)), by
        change Pu _ = 0
        have h1 : Pu (p.1 (A.symm x)).1 = 0 := (p.1 (A.symm x)).2
        rw [map_add, hPu_comm, h1, hPu_Ps, map_zero, add_zero]⟩
    have hf1 : Continuous f1 :=
      Continuous.subtype_mk
        ((A.continuous.comp (continuous_subtype_val.comp (p.1.continuous.comp A.symm.continuous))).add
          (Ps.continuous.comp (hψ_cont.comp
            (((A.symm.continuous.add
              (continuous_subtype_val.comp (p.1.continuous.comp A.symm.continuous))).add
              (continuous_subtype_val.comp (p.2.continuous.comp A.symm.continuous)))))))
        (fun x => (f1 x).2)
    let C1 : ℝ := c * ‖p.1‖ + ‖Ps‖ * Mψ
    have hC1 : ∀ x, ‖f1 x‖ ≤ C1 := fun x =>
      (norm_add_le (A (p.1 (A.symm x)).1)
        (Ps (ψ (A.symm x + (p.1 (A.symm x)).1 + (p.2 (A.symm x)).1)))).trans
        (add_le_add
          ((hEs_A_norm (p.1 (A.symm x))).trans
            (mul_le_mul_of_nonneg_left (p.1.norm_coe_le_norm (A.symm x)) hc0))
          ((Ps.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hψ_bound _) (norm_nonneg _))))
    mkBCF f1 hf1 C1 hC1
  let T2 : (BoundedContinuousFunction X Pu.ker × BoundedContinuousFunction X Ps.ker) →
      BoundedContinuousFunction X Ps.ker := fun p =>
    let f2 : X → Ps.ker := fun x =>
      ⟨A.symm (p.2 (A x)).1 -
        A.symm (Pu (ψ (x + (p.1 x).1 + (p.2 x).1))), by
        change Ps _ = 0
        have h1 : Ps (p.2 (A x)).1 = 0 := (p.2 (A x)).2
        rw [map_sub, hPs_symm, hPs_symm, h1, hPs_Pu, map_zero, sub_zero]⟩
    have hf2 : Continuous f2 :=
      Continuous.subtype_mk
        ((A.symm.continuous.comp (continuous_subtype_val.comp (p.2.continuous.comp A.continuous))).sub
          (A.symm.continuous.comp (Pu.continuous.comp (hψ_cont.comp
            ((continuous_id.add (continuous_subtype_val.comp p.1.continuous)).add
              (continuous_subtype_val.comp p.2.continuous))))))
        (fun x => (f2 x).2)
    let C2 : ℝ := c * ‖p.2‖ + ‖A.symm.toContinuousLinearMap‖ * (‖Pu‖ * Mψ)
    have hC2 : ∀ x, ‖f2 x‖ ≤ C2 := fun x =>
      (norm_sub_le (A.symm (p.2 (A x)).1)
        (A.symm (Pu (ψ (x + (p.1 x).1 + (p.2 x).1))))).trans
        (add_le_add
          ((hEu_Ainv_norm (p.2 (A x))).trans
            (mul_le_mul_of_nonneg_left (p.2.norm_coe_le_norm (A x)) hc0))
          ((A.symm.toContinuousLinearMap.le_opNorm _).trans
            (mul_le_mul_of_nonneg_left
              ((Pu.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hψ_bound _) (norm_nonneg _)))
              (norm_nonneg _))))
    mkBCF f2 hf2 C2 hC2
  let Tmap : (BoundedContinuousFunction X Pu.ker × BoundedContinuousFunction X Ps.ker) →
      (BoundedContinuousFunction X Pu.ker × BoundedContinuousFunction X Ps.ker) :=
    fun p => (T1 p, T2 p)

  set qNN : NNReal := ⟨q, hq0⟩
  have hT_contr : ContractingWith qNN Tmap := by
    refine ⟨hq1, LipschitzWith.of_dist_le_mul fun p₁ p₂ => ?_⟩
    rw [dist_eq_norm, dist_eq_norm]
    have hnorm_nonneg : 0 ≤ q * ‖p₁ - p₂‖ := mul_nonneg hq0 (norm_nonneg _)
    rw [Prod.norm_def]
    refine max_le ?_ ?_
    · refine (BoundedContinuousFunction.norm_le hnorm_nonneg).mpr fun x => ?_
      set y := A.symm x
      change ‖(A (p₁.1 y).1 + Ps (ψ (y + (p₁.1 y).1 + (p₁.2 y).1))) -
          (A (p₂.1 y).1 + Ps (ψ (y + (p₂.1 y).1 + (p₂.2 y).1)))‖ ≤ _
      have hrew : (A (p₁.1 y).1 + Ps (ψ (y + (p₁.1 y).1 + (p₁.2 y).1))) -
          (A (p₂.1 y).1 + Ps (ψ (y + (p₂.1 y).1 + (p₂.2 y).1))) =
          A (p₁.1 y - p₂.1 y : Pu.ker).1 +
          Ps (ψ (y + (p₁.1 y).1 + (p₁.2 y).1) - ψ (y + (p₂.1 y).1 + (p₂.2 y).1)) := by
        rw [Submodule.coe_sub, map_sub, map_sub]
        abel
      rw [hrew]
      have hterm1 : ‖A (p₁.1 y - p₂.1 y : Pu.ker).1‖ ≤ c * ‖p₁ - p₂‖ :=
        (hEs_A_norm (p₁.1 y - p₂.1 y)).trans
          (mul_le_mul_of_nonneg_left
            (((p₁.1 - p₂.1).norm_coe_le_norm y).trans (norm_fst_le (p₁ - p₂))) hc0)
      have harg : ‖(y + (p₁.1 y).1 + (p₁.2 y).1) - (y + (p₂.1 y).1 + (p₂.2 y).1)‖ ≤
          2 * ‖p₁ - p₂‖ := by
        have hs : (y + (p₁.1 y).1 + (p₁.2 y).1) - (y + (p₂.1 y).1 + (p₂.2 y).1) =
            ((p₁.1 - p₂.1) y).1 + ((p₁.2 - p₂.2) y).1 := by
          change _ = ((p₁.1 y).1 - (p₂.1 y).1) + ((p₁.2 y).1 - (p₂.2 y).1)
          abel
        rw [hs]
        have h1 : ‖((p₁.1 - p₂.1) y).1‖ ≤ ‖p₁ - p₂‖ :=
          ((p₁.1 - p₂.1).norm_coe_le_norm y).trans (norm_fst_le (p₁ - p₂))
        have h2 : ‖((p₁.2 - p₂.2) y).1‖ ≤ ‖p₁ - p₂‖ :=
          ((p₁.2 - p₂.2).norm_coe_le_norm y).trans (norm_snd_le (p₁ - p₂))
        linarith [norm_add_le ((p₁.1 - p₂.1) y).1 ((p₁.2 - p₂.2) y).1]
      have hterm2 : ‖Ps (ψ (y + (p₁.1 y).1 + (p₁.2 y).1) -
          ψ (y + (p₂.1 y).1 + (p₂.2 y).1))‖ ≤ 2 * ‖Ps‖ * (δ : ℝ) * ‖p₁ - p₂‖ :=
        calc ‖Ps (ψ _ - ψ _)‖
            ≤ ‖Ps‖ * ‖ψ _ - ψ _‖ := Ps.le_opNorm _
          _ ≤ ‖Ps‖ * ((δ : ℝ) * ‖(y + (p₁.1 y).1 + (p₁.2 y).1) -
                (y + (p₂.1 y).1 + (p₂.2 y).1)‖) :=
              mul_le_mul_of_nonneg_left (hψ_dist _ _) (norm_nonneg _)
          _ ≤ ‖Ps‖ * ((δ : ℝ) * (2 * ‖p₁ - p₂‖)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left harg (NNReal.coe_nonneg δ))
                (norm_nonneg _)
          _ = 2 * ‖Ps‖ * (δ : ℝ) * ‖p₁ - p₂‖ := by ring
      calc ‖A (p₁.1 y - p₂.1 y : Pu.ker).1 + Ps (ψ _ - ψ _)‖
          ≤ c * ‖p₁ - p₂‖ + 2 * ‖Ps‖ * (δ : ℝ) * ‖p₁ - p₂‖ :=
            (norm_add_le _ _).trans (add_le_add hterm1 hterm2)
        _ = (c + 2 * ‖Ps‖ * (δ : ℝ)) * ‖p₁ - p₂‖ := by ring
        _ ≤ q * ‖p₁ - p₂‖ := mul_le_mul_of_nonneg_right hPs_δ (norm_nonneg _)
    · refine (BoundedContinuousFunction.norm_le hnorm_nonneg).mpr fun x => ?_
      change ‖(A.symm (p₁.2 (A x)).1 - A.symm (Pu (ψ (x + (p₁.1 x).1 + (p₁.2 x).1)))) -
          (A.symm (p₂.2 (A x)).1 - A.symm (Pu (ψ (x + (p₂.1 x).1 + (p₂.2 x).1))))‖ ≤ _
      have hrew : (A.symm (p₁.2 (A x)).1 - A.symm (Pu (ψ (x + (p₁.1 x).1 + (p₁.2 x).1)))) -
          (A.symm (p₂.2 (A x)).1 - A.symm (Pu (ψ (x + (p₂.1 x).1 + (p₂.2 x).1)))) =
          A.symm (p₁.2 (A x) - p₂.2 (A x) : Ps.ker).1 -
          A.symm (Pu (ψ (x + (p₁.1 x).1 + (p₁.2 x).1) - ψ (x + (p₂.1 x).1 + (p₂.2 x).1))) := by
        rw [Submodule.coe_sub, map_sub, map_sub, map_sub]
        abel
      rw [hrew]
      have hterm1 : ‖A.symm (p₁.2 (A x) - p₂.2 (A x) : Ps.ker).1‖ ≤ c * ‖p₁ - p₂‖ :=
        (hEu_Ainv_norm (p₁.2 (A x) - p₂.2 (A x))).trans
          (mul_le_mul_of_nonneg_left
            (((p₁.2 - p₂.2).norm_coe_le_norm (A x)).trans (norm_snd_le (p₁ - p₂))) hc0)
      have harg : ‖(x + (p₁.1 x).1 + (p₁.2 x).1) - (x + (p₂.1 x).1 + (p₂.2 x).1)‖ ≤
          2 * ‖p₁ - p₂‖ := by
        have hs : (x + (p₁.1 x).1 + (p₁.2 x).1) - (x + (p₂.1 x).1 + (p₂.2 x).1) =
            ((p₁.1 - p₂.1) x).1 + ((p₁.2 - p₂.2) x).1 := by
          change _ = ((p₁.1 x).1 - (p₂.1 x).1) + ((p₁.2 x).1 - (p₂.2 x).1)
          abel
        rw [hs]
        have h1 : ‖((p₁.1 - p₂.1) x).1‖ ≤ ‖p₁ - p₂‖ :=
          ((p₁.1 - p₂.1).norm_coe_le_norm x).trans (norm_fst_le (p₁ - p₂))
        have h2 : ‖((p₁.2 - p₂.2) x).1‖ ≤ ‖p₁ - p₂‖ :=
          ((p₁.2 - p₂.2).norm_coe_le_norm x).trans (norm_snd_le (p₁ - p₂))
        linarith [norm_add_le ((p₁.1 - p₂.1) x).1 ((p₁.2 - p₂.2) x).1]
      have hterm2 : ‖A.symm (Pu (ψ (x + (p₁.1 x).1 + (p₁.2 x).1) -
          ψ (x + (p₂.1 x).1 + (p₂.2 x).1)))‖ ≤
          2 * (‖A.symm.toContinuousLinearMap‖ * ‖Pu‖) * (δ : ℝ) * ‖p₁ - p₂‖ :=
        calc ‖A.symm (Pu (ψ _ - ψ _))‖
            ≤ ‖A.symm.toContinuousLinearMap‖ * ‖Pu (ψ _ - ψ _)‖ :=
              A.symm.toContinuousLinearMap.le_opNorm _
          _ ≤ ‖A.symm.toContinuousLinearMap‖ * (‖Pu‖ * ‖ψ _ - ψ _‖) :=
              mul_le_mul_of_nonneg_left (Pu.le_opNorm _) (norm_nonneg _)
          _ ≤ ‖A.symm.toContinuousLinearMap‖ * (‖Pu‖ * ((δ : ℝ) *
                ‖(x + (p₁.1 x).1 + (p₁.2 x).1) - (x + (p₂.1 x).1 + (p₂.2 x).1)‖)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hψ_dist _ _) (norm_nonneg _))
                (norm_nonneg _)
          _ ≤ ‖A.symm.toContinuousLinearMap‖ * (‖Pu‖ * ((δ : ℝ) * (2 * ‖p₁ - p₂‖))) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left harg (NNReal.coe_nonneg δ)) (norm_nonneg _))
                (norm_nonneg _)
          _ = 2 * (‖A.symm.toContinuousLinearMap‖ * ‖Pu‖) * (δ : ℝ) * ‖p₁ - p₂‖ := by ring
      calc ‖A.symm (p₁.2 (A x) - p₂.2 (A x) : Ps.ker).1 - A.symm (Pu (ψ _ - ψ _))‖
          ≤ c * ‖p₁ - p₂‖ + 2 * (‖A.symm.toContinuousLinearMap‖ * ‖Pu‖) * (δ : ℝ) * ‖p₁ - p₂‖ :=
            (norm_sub_le _ _).trans (add_le_add hterm1 hterm2)
        _ = (c + 2 * (‖A.symm.toContinuousLinearMap‖ * ‖Pu‖) * (δ : ℝ)) * ‖p₁ - p₂‖ := by ring
        _ ≤ q * ‖p₁ - p₂‖ := mul_le_mul_of_nonneg_right hPu_δ (norm_nonneg _)

  let pΨ := hT_contr.fixedPoint Tmap
  have hpΨ_fix : Tmap pΨ = pΨ := hT_contr.fixedPoint_isFixedPt
  let Ψ : X → X := fun x => (pΨ.1 x).1 + (pΨ.2 x).1
  have hΨ_cont : Continuous Ψ :=
    (continuous_subtype_val.comp pΨ.1.continuous).add (continuous_subtype_val.comp pΨ.2.continuous)
  have hΨ_bound : ∀ x, ‖Ψ x‖ ≤ ‖pΨ.1‖ + ‖pΨ.2‖ := fun x =>
    (norm_add_le _ _).trans (add_le_add (pΨ.1.norm_coe_le_norm x) (pΨ.2.norm_coe_le_norm x))
  have hg_conj : ∀ x, A (x + Ψ x) + ψ (x + Ψ x) = A x + Ψ (A x) := by
    intro x
    have hs : (pΨ.1 (A x)).1 = A (pΨ.1 x).1 + Ps (ψ (x + Ψ x)) := by
      have h1 : A (pΨ.1 (A.symm (A x))).1 +
          Ps (ψ (A.symm (A x) + (pΨ.1 (A.symm (A x))).1 + (pΨ.2 (A.symm (A x))).1)) =
          (pΨ.1 (A x)).1 :=
        congrArg
          (fun p : BoundedContinuousFunction X Pu.ker × BoundedContinuousFunction X Ps.ker =>
            (p.1 (A x)).1) hpΨ_fix
      rw [A.symm_apply_apply] at h1
      have harg : x + (pΨ.1 x).1 + (pΨ.2 x).1 = x + Ψ x := by
        dsimp only [Ψ]
        abel
      rw [harg] at h1
      exact h1.symm
    have hu : (pΨ.2 (A x)).1 = A (pΨ.2 x).1 + Pu (ψ (x + Ψ x)) := by
      have h1 : A.symm (pΨ.2 (A x)).1 -
          A.symm (Pu (ψ (x + (pΨ.1 x).1 + (pΨ.2 x).1))) = (pΨ.2 x).1 :=
        congrArg
          (fun p : BoundedContinuousFunction X Pu.ker × BoundedContinuousFunction X Ps.ker =>
            (p.2 x).1) hpΨ_fix
      have harg : x + (pΨ.1 x).1 + (pΨ.2 x).1 = x + Ψ x := by
        dsimp only [Ψ]
        abel
      rw [harg] at h1
      have h2 := congrArg A h1
      rw [map_sub, A.apply_symm_apply, A.apply_symm_apply] at h2
      exact eq_add_of_sub_eq h2
    have hsumΨ : Ψ (A x) = A (Ψ x) + ψ (x + Ψ x) := by
      dsimp only [Ψ]
      rw [hs, hu, map_add]
      have hψsum := hsum (ψ (x + Ψ x))
      calc A (pΨ.1 x).1 + Ps (ψ (x + Ψ x)) + (A (pΨ.2 x).1 + Pu (ψ (x + Ψ x)))
          = A (pΨ.1 x).1 + A (pΨ.2 x).1 + (Ps (ψ (x + Ψ x)) + Pu (ψ (x + Ψ x))) := by abel
        _ = A (pΨ.1 x).1 + A (pΨ.2 x).1 + ψ (x + Ψ x) := by rw [hψsum]
    rw [hsumΨ, map_add]
    abel
  exact ⟨Ψ, hΨ_cont, ⟨‖pΨ.1‖ + ‖pΨ.2‖, add_nonneg (norm_nonneg _) (norm_nonneg _), hΨ_bound⟩, hg_conj⟩

omit [CompleteSpace X] in
/-- Any bounded `Φ` with `A ∘ (id + Φ) = (id + Φ) ∘ F` is two-sided inverse to `g = id + Ψ`. -/
private lemma conj_two_sided_inv
    (A : X ≃L[ℝ] X) (Ps Pu : X →L[ℝ] X) (c q : ℝ) (δ : NNReal)
    (hc0 : 0 ≤ c) (hc1 : c < 1) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hsum : ∀ x, Ps x + Pu x = x)
    (hPs_comm : ∀ x, Ps (A x) = A (Ps x))
    (hPu_comm : ∀ x, Pu (A x) = A (Pu x))
    (hPu_symm : ∀ x, Pu (A.symm x) = A.symm (Pu x))
    (hAs : ∀ x, ‖A (Ps x)‖ ≤ c * ‖Ps x‖)
    (hAu : ∀ x, ‖A.symm (Pu x)‖ ≤ c * ‖Pu x‖)
    (hPs_δ : c + 2 * ‖Ps‖ * (δ : ℝ) ≤ q)
    (hPu_δ : c + 2 * (‖A.symm.toContinuousLinearMap‖ * ‖Pu‖) * (δ : ℝ) ≤ q)
    (ψ Finv Ψ Φ : X → X) (MΨ : ℝ)
    (hψ_dist : ∀ x y, ‖ψ x - ψ y‖ ≤ (δ : ℝ) * ‖x - y‖)
    (hF_Finv : ∀ y, A (Finv y) + ψ (Finv y) = y)
    (hΨ_bound : ∀ x, ‖Ψ x‖ ≤ MΨ)
    (hg_conj : ∀ x, A (x + Ψ x) + ψ (x + Ψ x) = A x + Ψ (A x))
    (hΦ_bdd : Bornology.IsBounded (Set.range Φ))
    (hΦ_conj : ∀ x, A (x + Φ x) = (A x + ψ x) + Φ (A x + ψ x)) :
    (∀ x, (x + Ψ x) + Φ (x + Ψ x) = x) ∧ (∀ x, (x + Φ x) + Ψ (x + Φ x) = x) := by
  obtain ⟨MΦ0, hMΦ0⟩ := isBounded_iff_forall_norm_le.mp hΦ_bdd
  set MΦ : ℝ := max MΦ0 0
  have hΦ_bound : ∀ x, ‖Φ x‖ ≤ MΦ := fun x =>
    (hMΦ0 (Φ x) ⟨x, rfl⟩).trans (le_max_left _ _)
  let F : X → X := fun x => A x + ψ x
  let h : X → X := fun x => x + Φ x
  let g : X → X := fun x => x + Ψ x
  have hh_conj : ∀ x, A (h x) = h (F x) := hΦ_conj
  have hgf_conj : ∀ x, F (g x) = g (A x) := hg_conj

  -- Part A: h (g x) = x via Δ x = h (g x) - x
  have hright : ∀ x, h (g x) = x := by
    let Δ : X → X := fun x => h (g x) - x
    have hΔ_bound : ∀ x, ‖Δ x‖ ≤ MΨ + MΦ := fun x => by
      have hrew : Δ x = Ψ x + Φ (g x) := by
        dsimp only [Δ, h, g]
        abel
      rw [hrew]
      exact (norm_add_le _ _).trans (add_le_add (hΨ_bound x) (hΦ_bound (g x)))
    have hΔ_comm : ∀ x, A (Δ x) = Δ (A x) := fun x => by
      dsimp only [Δ]
      rw [map_sub, hh_conj, hgf_conj]
    have hPs_iter : ∀ n : ℕ, ∀ x, ‖Ps (Δ x)‖ ≤ c ^ n * (‖Ps‖ * (MΨ + MΦ)) := by
      intro n
      induction n with
      | zero =>
        intro x
        rw [pow_zero, one_mul]
        exact (Ps.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hΔ_bound x) (norm_nonneg _))
      | succ n ih =>
        intro x
        have h1 : Ps (Δ x) = A (Ps (Δ (A.symm x))) := by
          rw [← hPs_comm, hΔ_comm, A.apply_symm_apply]
        rw [h1, pow_succ']
        calc ‖A (Ps (Δ (A.symm x)))‖
            ≤ c * ‖Ps (Δ (A.symm x))‖ := hAs _
          _ ≤ c * (c ^ n * (‖Ps‖ * (MΨ + MΦ))) :=
              mul_le_mul_of_nonneg_left (ih (A.symm x)) hc0
          _ = c * c ^ n * (‖Ps‖ * (MΨ + MΦ)) := by ring
    have hPu_iter : ∀ n : ℕ, ∀ x, ‖Pu (Δ x)‖ ≤ c ^ n * (‖Pu‖ * (MΨ + MΦ)) := by
      intro n
      induction n with
      | zero =>
        intro x
        rw [pow_zero, one_mul]
        exact (Pu.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hΔ_bound x) (norm_nonneg _))
      | succ n ih =>
        intro x
        have h1 : Pu (Δ x) = A.symm (Pu (Δ (A x))) := by
          rw [← hPu_symm, ← hΔ_comm, A.symm_apply_apply]
        rw [h1, pow_succ']
        calc ‖A.symm (Pu (Δ (A x)))‖
            ≤ c * ‖Pu (Δ (A x))‖ := hAu _
          _ ≤ c * (c ^ n * (‖Pu‖ * (MΨ + MΦ))) :=
              mul_le_mul_of_nonneg_left (ih (A x)) hc0
          _ = c * c ^ n * (‖Pu‖ * (MΨ + MΦ)) := by ring
    intro x
    have hPs0 : Ps (Δ x) = 0 := norm_eq_zero.mp
      (norm_eq_zero_of_le_pow_mul hc0 hc1 (norm_nonneg _) fun n => hPs_iter n x)
    have hPu0 : Pu (Δ x) = 0 := norm_eq_zero.mp
      (norm_eq_zero_of_le_pow_mul hc0 hc1 (norm_nonneg _) fun n => hPu_iter n x)
    have hΔ0 : Δ x = 0 := by
      rw [← hsum (Δ x), hPs0, hPu0, add_zero]
    exact sub_eq_zero.mp hΔ0

  -- Part B: g (h x) = x via Θ x = g (h x) - x
  have hleft : ∀ x, g (h x) = x := by
    let Θ : X → X := fun x => g (h x) - x
    have hΘ_bound : ∀ x, ‖Θ x‖ ≤ MΦ + MΨ := fun x => by
      have hrew : Θ x = Φ x + Ψ (h x) := by
        dsimp only [Θ, h, g]
        abel
      rw [hrew]
      exact (norm_add_le _ _).trans (add_le_add (hΦ_bound x) (hΨ_bound (h x)))
    have hΘ_rel : ∀ x, Θ (F x) - A (Θ x) = ψ (x + Θ x) - ψ x := fun x => by
      have hgh : x + Θ x = g (h x) := by dsimp only [Θ]; abel
      have h1 : F (g (h x)) = g (h (F x)) := by
        rw [hgf_conj, hh_conj]
      have h2 : A (x + Θ x) + ψ (x + Θ x) = F x + Θ (F x) := by
        rw [hgh]
        have h3 : g (h (F x)) = F x + Θ (F x) := by dsimp only [Θ]; abel
        exact h1.trans h3
      dsimp only [F] at h2
      rw [map_add] at h2
      have h4 : A (Θ x) + ψ (x + Θ x) = ψ x + Θ (F x) := by
        apply add_left_cancel (a := A x)
        simpa [add_assoc] using h2
      calc Θ (F x) - A (Θ x)
          = (ψ x + Θ (F x)) - (A (Θ x) + ψ x) := by abel
        _ = (A (Θ x) + ψ (x + Θ x)) - (A (Θ x) + ψ x) := by rw [← h4]
        _ = ψ (x + Θ x) - ψ x := by abel
    set D : ℝ := max ‖Ps‖ ‖Pu‖ * (MΦ + MΨ)
    have hΘ_iter : ∀ n : ℕ, ∀ x, max ‖Ps (Θ x)‖ ‖Pu (Θ x)‖ ≤ q ^ n * D := by
      intro n
      induction n with
      | zero =>
        intro x
        rw [pow_zero, one_mul]
        refine max_le ?_ ?_
        · calc ‖Ps (Θ x)‖
              ≤ ‖Ps‖ * ‖Θ x‖ := Ps.le_opNorm _
            _ ≤ max ‖Ps‖ ‖Pu‖ * (MΦ + MΨ) :=
                mul_le_mul (le_max_left _ _) (hΘ_bound x) (norm_nonneg _)
                  (le_trans (norm_nonneg _) (le_max_left _ _))
        · calc ‖Pu (Θ x)‖
              ≤ ‖Pu‖ * ‖Θ x‖ := Pu.le_opNorm _
            _ ≤ max ‖Ps‖ ‖Pu‖ * (MΦ + MΨ) :=
                mul_le_mul (le_max_right _ _) (hΘ_bound x) (norm_nonneg _)
                  (le_trans (norm_nonneg _) (le_max_left _ _))
      | succ n ih =>
        intro x
        set R : ℝ := q ^ n * D
        have hR_nonneg : 0 ≤ R :=
          le_trans (le_max_of_le_left (norm_nonneg _)) (ih 0)
        have hΘ_le_2R : ∀ y, ‖Θ y‖ ≤ 2 * R := fun y => by
          have hy := ih y
          have h1 : ‖Ps (Θ y)‖ ≤ R := le_trans (le_max_left _ _) hy
          have h2 : ‖Pu (Θ y)‖ ≤ R := le_trans (le_max_right _ _) hy
          rw [← hsum (Θ y)]
          linarith [norm_add_le (Ps (Θ y)) (Pu (Θ y))]
        rw [pow_succ']
        refine max_le ?_ ?_
        · set y := Finv x
          have hPs_eq : Ps (Θ x) = A (Ps (Θ y)) + Ps (ψ (y + Θ y) - ψ y) := by
            have h1 := congrArg Ps (hΘ_rel y)
            dsimp only [F] at h1
            rw [hF_Finv, map_sub, hPs_comm] at h1
            exact eq_add_of_sub_eq' h1
          rw [hPs_eq]
          have h1 : ‖A (Ps (Θ y))‖ ≤ c * R :=
            (hAs _).trans (mul_le_mul_of_nonneg_left (le_trans (le_max_left _ _) (ih y)) hc0)
          have h2 : ‖Ps (ψ (y + Θ y) - ψ y)‖ ≤ 2 * ‖Ps‖ * (δ : ℝ) * R :=
            calc ‖Ps (ψ (y + Θ y) - ψ y)‖
                ≤ ‖Ps‖ * ‖ψ (y + Θ y) - ψ y‖ := Ps.le_opNorm _
              _ ≤ ‖Ps‖ * ((δ : ℝ) * ‖(y + Θ y) - y‖) :=
                  mul_le_mul_of_nonneg_left (hψ_dist _ _) (norm_nonneg _)
              _ = ‖Ps‖ * ((δ : ℝ) * ‖Θ y‖) := by rw [add_sub_cancel_left]
              _ ≤ ‖Ps‖ * ((δ : ℝ) * (2 * R)) :=
                  mul_le_mul_of_nonneg_left
                    (mul_le_mul_of_nonneg_left (hΘ_le_2R y) (NNReal.coe_nonneg δ))
                    (norm_nonneg _)
              _ = 2 * ‖Ps‖ * (δ : ℝ) * R := by ring
          calc ‖A (Ps (Θ y)) + Ps (ψ (y + Θ y) - ψ y)‖
              ≤ c * R + 2 * ‖Ps‖ * (δ : ℝ) * R := (norm_add_le _ _).trans (add_le_add h1 h2)
            _ = (c + 2 * ‖Ps‖ * (δ : ℝ)) * R := by ring
            _ ≤ q * R := mul_le_mul_of_nonneg_right hPs_δ hR_nonneg
            _ = q * q ^ n * D := by dsimp only [R]; ring
        · have hPu_eq : Pu (Θ x) = A.symm (Pu (Θ (F x))) - A.symm (Pu (ψ (x + Θ x) - ψ x)) := by
            have h1 := congrArg (fun v => A.symm (Pu v)) (hΘ_rel x)
            rw [map_sub, map_sub, hPu_comm, A.symm_apply_apply] at h1
            exact (sub_eq_iff_eq_add.mp h1).symm ▸ by abel
          rw [hPu_eq]
          have h1 : ‖A.symm (Pu (Θ (F x)))‖ ≤ c * R :=
            (hAu _).trans
              (mul_le_mul_of_nonneg_left (le_trans (le_max_right _ _) (ih (F x))) hc0)
          have h2 : ‖A.symm (Pu (ψ (x + Θ x) - ψ x))‖ ≤
              2 * (‖A.symm.toContinuousLinearMap‖ * ‖Pu‖) * (δ : ℝ) * R :=
            calc ‖A.symm (Pu (ψ (x + Θ x) - ψ x))‖
                ≤ ‖A.symm.toContinuousLinearMap‖ * ‖Pu (ψ (x + Θ x) - ψ x)‖ :=
                  A.symm.toContinuousLinearMap.le_opNorm _
              _ ≤ ‖A.symm.toContinuousLinearMap‖ * (‖Pu‖ * ‖ψ (x + Θ x) - ψ x‖) :=
                  mul_le_mul_of_nonneg_left (Pu.le_opNorm _) (norm_nonneg _)
              _ ≤ ‖A.symm.toContinuousLinearMap‖ * (‖Pu‖ * ((δ : ℝ) * ‖(x + Θ x) - x‖)) :=
                  mul_le_mul_of_nonneg_left
                    (mul_le_mul_of_nonneg_left (hψ_dist _ _) (norm_nonneg _))
                    (norm_nonneg _)
              _ = ‖A.symm.toContinuousLinearMap‖ * (‖Pu‖ * ((δ : ℝ) * ‖Θ x‖)) := by
                  rw [add_sub_cancel_left]
              _ ≤ ‖A.symm.toContinuousLinearMap‖ * (‖Pu‖ * ((δ : ℝ) * (2 * R))) :=
                  mul_le_mul_of_nonneg_left
                    (mul_le_mul_of_nonneg_left
                      (mul_le_mul_of_nonneg_left (hΘ_le_2R x) (NNReal.coe_nonneg δ))
                      (norm_nonneg _))
                    (norm_nonneg _)
              _ = 2 * (‖A.symm.toContinuousLinearMap‖ * ‖Pu‖) * (δ : ℝ) * R := by ring
          calc ‖A.symm (Pu (Θ (F x))) - A.symm (Pu (ψ (x + Θ x) - ψ x))‖
              ≤ c * R + 2 * (‖A.symm.toContinuousLinearMap‖ * ‖Pu‖) * (δ : ℝ) * R :=
                (norm_sub_le _ _).trans (add_le_add h1 h2)
            _ = (c + 2 * (‖A.symm.toContinuousLinearMap‖ * ‖Pu‖) * (δ : ℝ)) * R := by ring
            _ ≤ q * R := mul_le_mul_of_nonneg_right hPu_δ hR_nonneg
            _ = q * q ^ n * D := by dsimp only [R]; ring
    intro x
    have hmax0 : max ‖Ps (Θ x)‖ ‖Pu (Θ x)‖ = 0 :=
      norm_eq_zero_of_le_pow_mul hq0 hq1 (le_max_of_le_left (norm_nonneg _))
        fun n => hΘ_iter n x
    have hPs0 : Ps (Θ x) = 0 :=
      norm_eq_zero.mp (le_antisymm (le_trans (le_max_left _ _) (le_of_eq hmax0)) (norm_nonneg _))
    have hPu0 : Pu (Θ x) = 0 :=
      norm_eq_zero.mp (le_antisymm (le_trans (le_max_right _ _) (le_of_eq hmax0)) (norm_nonneg _))
    have hΘ0 : Θ x = 0 := by
      rw [← hsum (Θ x), hPs0, hPu0, add_zero]
    exact sub_eq_zero.mp hΘ0
  exact ⟨hright, hleft⟩

private theorem hartman_grobman_banach
    (A : X ≃L[ℝ] X) (Ps Pu : X →L[ℝ] X) (c : ℝ)
    (hc0 : 0 ≤ c) (hc1 : c < 1)
    (hsum : ∀ x, Ps x + Pu x = x)
    (hPs_idem : ∀ x, Ps (Ps x) = Ps x)
    (hPs_comm : ∀ x, Ps (A x) = A (Ps x))
    (hAs : ∀ x, ‖A (Ps x)‖ ≤ c * ‖Ps x‖)
    (hAu : ∀ x, ‖A.symm (Pu x)‖ ≤ c * ‖Pu x‖) :
    ∃ δ : NNReal, 0 < δ ∧
      ∀ (ψ : X → X),
        ψ 0 = 0 →
        Bornology.IsBounded (Set.range ψ) →
        LipschitzWith δ ψ →
        let F : X → X := fun x => A x + ψ x
        (∃ Φ : X → X, Continuous Φ ∧ Φ 0 = 0 ∧ Bornology.IsBounded (Set.range Φ) ∧
          ∀ x, A (x + Φ x) = F x + Φ (F x)) ∧
        (∀ Φ : X → X, Bornology.IsBounded (Set.range Φ) →
          (∀ x, A (x + Φ x) = F x + Φ (F x)) →
          Function.Surjective (fun x => x + Φ x) ∧
          ∃ h : X ≃ₜ X, ∀ x, h x = x + Φ x) := by
  have hPu_Ps : ∀ x, Pu (Ps x) = 0 := by
    intro x
    have h1 := hsum (Ps x)
    rw [hPs_idem] at h1
    exact add_left_cancel (h1.trans (add_zero (Ps x)).symm)
  have hPs_Pu : ∀ x, Ps (Pu x) = 0 := by
    intro x
    have h1 : Ps (Ps x + Pu x) = Ps x := congrArg Ps (hsum x)
    rw [map_add, hPs_idem] at h1
    exact add_left_cancel (h1.trans (add_zero (Ps x)).symm)
  have hPu_comm : ∀ x, Pu (A x) = A (Pu x) := by
    intro x
    have h1 : Ps (A x) + Pu (A x) = A (Ps x) + A (Pu x) := by
      rw [hsum, ← map_add, hsum]
    rw [hPs_comm] at h1
    exact add_left_cancel h1
  have hPs_symm : ∀ x, Ps (A.symm x) = A.symm (Ps x) := by
    intro x
    apply A.injective
    rw [← hPs_comm, A.apply_symm_apply, A.apply_symm_apply]
  have hPu_symm : ∀ x, Pu (A.symm x) = A.symm (Pu x) := by
    intro x
    apply A.injective
    rw [← hPu_comm, A.apply_symm_apply, A.apply_symm_apply]

  set K : ℝ :=
    1 + ‖A.symm.toContinuousLinearMap‖ + ‖Ps‖ + ‖A.symm.toContinuousLinearMap‖ * ‖Pu‖
  have hK_pos : 0 < K := by
    have h1 : 0 ≤ ‖A.symm.toContinuousLinearMap‖ := norm_nonneg _
    have h2 : 0 ≤ ‖Ps‖ := norm_nonneg _
    have h3 : 0 ≤ ‖A.symm.toContinuousLinearMap‖ * ‖Pu‖ := mul_nonneg h1 (norm_nonneg _)
    linarith
  have hAinv_le_K : ‖A.symm.toContinuousLinearMap‖ ≤ K := by
    have h2 : 0 ≤ ‖Ps‖ := norm_nonneg _
    have h3 : 0 ≤ ‖A.symm.toContinuousLinearMap‖ * ‖Pu‖ :=
      mul_nonneg (norm_nonneg _) (norm_nonneg _)
    linarith
  have hPs_le_K : ‖Ps‖ ≤ K := by
    have h1 : 0 ≤ ‖A.symm.toContinuousLinearMap‖ := norm_nonneg _
    have h3 : 0 ≤ ‖A.symm.toContinuousLinearMap‖ * ‖Pu‖ := mul_nonneg h1 (norm_nonneg _)
    linarith
  have hAinvPu_le_K : ‖A.symm.toContinuousLinearMap‖ * ‖Pu‖ ≤ K := by
    have h1 : 0 ≤ ‖A.symm.toContinuousLinearMap‖ := norm_nonneg _
    have h2 : 0 ≤ ‖Ps‖ := norm_nonneg _
    linarith

  set δr : ℝ := (1 - c) / (4 * K)
  have hδr_pos : 0 < δr := div_pos (by linarith) (by linarith)
  set δ : NNReal := ⟨δr, le_of_lt hδr_pos⟩
  have hδ_pos : 0 < δ := hδr_pos

  set q : ℝ := (1 + c) / 2
  have hq0 : 0 ≤ q := by dsimp only [q]; linarith
  have hq1 : q < 1 := by dsimp only [q]; linarith

  have hKδ : K * δr = (1 - c) / 4 := by
    dsimp only [δr]
    field_simp [ne_of_gt hK_pos]
  have hAinv_δ : ‖A.symm.toContinuousLinearMap‖ * (δ : ℝ) ≤ 1 / 2 := by
    have h1 : ‖A.symm.toContinuousLinearMap‖ * δr ≤ K * δr :=
      mul_le_mul_of_nonneg_right hAinv_le_K (le_of_lt hδr_pos)
    change ‖A.symm.toContinuousLinearMap‖ * δr ≤ 1 / 2
    linarith
  have hPs_δ : c + 2 * ‖Ps‖ * (δ : ℝ) ≤ q := by
    have h1 : ‖Ps‖ * δr ≤ K * δr :=
      mul_le_mul_of_nonneg_right hPs_le_K (le_of_lt hδr_pos)
    change c + 2 * ‖Ps‖ * δr ≤ (1 + c) / 2
    linarith
  have hPu_δ : c + 2 * (‖A.symm.toContinuousLinearMap‖ * ‖Pu‖) * (δ : ℝ) ≤ q := by
    have h1 : (‖A.symm.toContinuousLinearMap‖ * ‖Pu‖) * δr ≤ K * δr :=
      mul_le_mul_of_nonneg_right hAinvPu_le_K (le_of_lt hδr_pos)
    change c + 2 * (‖A.symm.toContinuousLinearMap‖ * ‖Pu‖) * δr ≤ (1 + c) / 2
    linarith

  refine ⟨δ, hδ_pos, ?_⟩
  intro ψ hψ0 hψ_bdd hψ_lip
  dsimp only
  obtain ⟨Mψ0, hMψ0⟩ := isBounded_iff_forall_norm_le.mp hψ_bdd
  set Mψ : ℝ := max Mψ0 0
  have hψ_bound : ∀ x, ‖ψ x‖ ≤ Mψ := fun x =>
    (hMψ0 (ψ x) ⟨x, rfl⟩).trans (le_max_left _ _)
  have hψ_dist : ∀ x y, ‖ψ x - ψ y‖ ≤ (δ : ℝ) * ‖x - y‖ := fun x y => by
    simpa only [dist_eq_norm] using hψ_lip.dist_le_mul x y
  have hψ_cont : Continuous ψ := hψ_lip.continuous

  obtain ⟨Finv, hFinv_cont, hFinv0, hF_Finv, hFinv_F⟩ :=
    exists_Finv A ψ δ hAinv_δ hψ0 hψ_dist
  obtain ⟨Φ₀, hΦ₀_cont, hΦ₀_zero, hΦ₀_bdd, hΦ₀_conj⟩ :=
    exists_conj_phi A Ps Pu c hc0 hc1 hsum hPu_Ps hPs_Pu hPs_comm hPu_comm hPs_symm hAs hAu
      ψ Finv Mψ hψ0 hψ_cont hψ_bound hFinv_cont hFinv0 hFinv_F
  obtain ⟨Ψ, hΨ_cont, ⟨MΨ, _, hΨ_bound⟩, hg_conj⟩ :=
    exists_inv_conj_g A Ps Pu c q δ hc0 hq0 hq1 hsum hPu_Ps hPs_Pu hPu_comm hPs_symm hAs hAu
      hPs_δ hPu_δ ψ Mψ hψ_cont hψ_bound hψ_dist
  have hg_cont : Continuous (fun x => x + Ψ x) := continuous_id.add hΨ_cont

  have hΦ₀_inv :=
    conj_two_sided_inv A Ps Pu c q δ hc0 hc1 hq0 hq1 hsum hPs_comm hPu_comm hPu_symm hAs hAu
      hPs_δ hPu_δ ψ Finv Ψ Φ₀ MΨ hψ_dist hF_Finv hΨ_bound hg_conj hΦ₀_bdd hΦ₀_conj

  refine ⟨⟨Φ₀, hΦ₀_cont, hΦ₀_zero, hΦ₀_bdd, hΦ₀_conj⟩, ?_⟩
  intro Φ hΦ_bdd hΦ_conj
  have hΦ_inv :=
    conj_two_sided_inv A Ps Pu c q δ hc0 hc1 hq0 hq1 hsum hPs_comm hPu_comm hPu_symm hAs hAu
      hPs_δ hPu_δ ψ Finv Ψ Φ MΨ hψ_dist hF_Finv hΨ_bound hg_conj hΦ_bdd hΦ_conj
  have h_eq_Φ₀ : ∀ x, x + Φ x = x + Φ₀ x := fun x => by
    calc x + Φ x
        = ((x + Φ x) + Ψ (x + Φ x)) + Φ₀ ((x + Φ x) + Ψ (x + Φ x)) :=
          (hΦ₀_inv.1 (x + Φ x)).symm
      _ = x + Φ₀ x := by rw [hΦ_inv.2 x]
  have h_cont : Continuous (fun x => x + Φ x) := by
    have hfun : (fun x => x + Φ x) = (fun x => x + Φ₀ x) := funext h_eq_Φ₀
    rw [hfun]
    exact continuous_id.add hΦ₀_cont
  refine ⟨fun y => ⟨y + Ψ y, hΦ_inv.1 y⟩, ?_⟩
  exact ⟨{
    toFun := fun x => x + Φ x
    invFun := fun y => y + Ψ y
    left_inv := hΦ_inv.2
    right_inv := hΦ_inv.1
    continuous_toFun := h_cont
    continuous_invFun := hg_cont
  }, fun _ => rfl⟩

end Helpers

end HartmanGrobman497485

theorem OMA.solution : type_of% @OMA.S_mo_497485.main := by
  intro X _ _ _ A Ps Pu c hc0 hc1 hsum hPs_idem hPs_comm hAs hAu
  exact HartmanGrobman497485.hartman_grobman_banach A Ps Pu c hc0 hc1 hsum hPs_idem hPs_comm hAs hAu
