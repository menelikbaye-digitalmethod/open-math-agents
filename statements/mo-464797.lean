import Mathlib

/-!
# Orthogonal decomposition of L^2(ℝ, 𝒮) by dilated Hilbert-Schmidt projections

Source: https://mathoverflow.net/questions/464797

Let `𝒮` denote the space of Hilbert-Schmidt operators on `L^2(ℝ)` and consider `L^2(ℝ, 𝒮)`.
Given an orthonormal basis `{e_n}_{n ≥ 0}` of `L^2(ℝ)`, define for each `λ ∈ ℝ` the rescaled
vectors `e_n^λ(x) = |λ|^{1/2} e_n(λ x)` and the rank-one orthogonal projections `P_n^λ` onto
`Span{e_n^λ}`. Define the subspaces
`H_n = { λ ↦ f(λ) P_n^λ : f ∈ L^2(ℝ) } ⊆ L^2(ℝ, 𝒮)`.

Question: Is it true that `L^2(ℝ, 𝒮) = ⨁_{n=0}^∞ H_n`?
-/

noncomputable section

namespace OMA.S_mo_464797

open MeasureTheory Complex Filter
open scoped InnerProductSpace ENNReal

/-- Complex `L^2(ℝ)` with respect to Lebesgue measure. -/
abbrev L2R : Type := Lp ℂ 2 (volume : Measure ℝ)

/-- Unitary dilation `v^λ(x) = |λ|^{1/2} v(λ x)` on `L^2(ℝ)` (set to `0` at `λ = 0`). -/
def scaleVec (a : ℝ) (v : L2R) : L2R :=
  if ha : a = 0 then 0 else
    have hmap : Measure.map (fun x : ℝ => a * x) volume = ENNReal.ofReal |a⁻¹| • volume := by
      ext s hs
      rw [Measure.map_apply (measurable_const_mul a) hs, Real.volume_preimage_mul_left ha,
        Measure.smul_apply, smul_eq_mul]
    have heLp : eLpNorm (fun x : ℝ => (Real.sqrt |a| : ℂ) * v (a * x)) 2 volume =
        eLpNorm (v : ℝ → ℂ) 2 volume := by
      have hm : AEMeasurable (fun x : ℝ => a * x) volume := (measurable_const_mul a).aemeasurable
      have h0 : (fun x : ℝ => (Real.sqrt |a| : ℂ) * v (a * x)) =
          (Real.sqrt |a| : ℂ) • ((v : ℝ → ℂ) ∘ (fun x : ℝ => a * x)) := rfl
      rw [h0, eLpNorm_const_smul,
        ← eLpNorm_map_measure (Lp.stronglyMeasurable v).aestronglyMeasurable hm, hmap,
        eLpNorm_smul_measure_of_ne_zero (by simp [ha]), smul_eq_mul, ← mul_assoc]
      have h1 : ‖((Real.sqrt |a| : ℝ) : ℂ)‖ₑ * ENNReal.ofReal |a⁻¹| ^ (1 / (2 : ℝ≥0∞)).toReal = 1 := by
        rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
        have hp : (1 / (2 : ℝ≥0∞)).toReal = (1 / 2 : ℝ) := by norm_num
        rw [hp, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num),
          ← Real.sqrt_eq_rpow, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _),
          ← Real.sqrt_mul (abs_nonneg _), abs_inv, mul_inv_cancel₀ (abs_ne_zero.mpr ha),
          Real.sqrt_one, ENNReal.ofReal_one]
      rw [h1, one_mul]
    have hmem : MemLp (fun x : ℝ => (Real.sqrt |a| : ℂ) * v (a * x)) 2 volume :=
      ⟨((Lp.stronglyMeasurable v).comp_measurable
        (measurable_const_mul a)).const_mul _ |>.aestronglyMeasurable,
        by rw [heLp]; exact (Lp.memLp v).eLpNorm_lt_top⟩
    hmem.toLp _

/-- Hilbert-Schmidt operators on `L^2(ℝ)` relative to an orthonormal basis `e`. -/
structure HSOp (e : HilbertBasis ℕ ℂ L2R) where
  toCLM : L2R →L[ℂ] L2R
  summable_norm_sq : Summable (fun n : ℕ => ‖toCLM (e n)‖ ^ 2)

section HSOpInstances
variable (e : HilbertBasis ℕ ℂ L2R)

instance : Zero (HSOp e) := ⟨⟨0, by simp⟩⟩
instance : Neg (HSOp e) := ⟨fun T => ⟨-T.toCLM, by simpa using T.summable_norm_sq⟩⟩
instance : Add (HSOp e) := ⟨fun S T => ⟨S.toCLM + T.toCLM, by
  refine ((S.summable_norm_sq.add T.summable_norm_sq).mul_left 2).of_nonneg_of_le
    (fun n => sq_nonneg _) (fun n => ?_)
  have h1 : ‖(S.toCLM + T.toCLM) (e n)‖ ≤ ‖S.toCLM (e n)‖ + ‖T.toCLM (e n)‖ := norm_add_le _ _
  have h2 : 0 ≤ ‖(S.toCLM + T.toCLM) (e n)‖ := norm_nonneg _
  nlinarith [sq_nonneg (‖S.toCLM (e n)‖ - ‖T.toCLM (e n)‖)]⟩⟩
instance : SMul ℂ (HSOp e) := ⟨fun c T => ⟨c • T.toCLM, by
  simpa [norm_smul, mul_pow] using T.summable_norm_sq.mul_left (‖c‖ ^ 2)⟩⟩

instance : AddCommGroup (HSOp e) where
  add := (· + ·)
  add_assoc a b c := by
    cases a; cases b; cases c; change HSOp.mk _ _ = HSOp.mk _ _; congr 1; exact add_assoc _ _ _
  zero := 0
  zero_add a := by
    cases a; change HSOp.mk _ _ = HSOp.mk _ _; congr 1; exact zero_add _
  add_zero a := by
    cases a; change HSOp.mk _ _ = HSOp.mk _ _; congr 1; exact add_zero _
  nsmul := nsmulRec
  neg := Neg.neg
  zsmul := zsmulRec
  neg_add_cancel a := by
    cases a; change HSOp.mk _ _ = HSOp.mk _ _; congr 1; exact neg_add_cancel _
  add_comm a b := by
    cases a; cases b; change HSOp.mk _ _ = HSOp.mk _ _; congr 1; exact add_comm _ _

instance : Module ℂ (HSOp e) where
  smul := (· • ·)
  one_smul a := by
    cases a; change HSOp.mk _ _ = HSOp.mk _ _; congr 1; exact one_smul ℂ _
  mul_smul c d a := by
    cases a; change HSOp.mk _ _ = HSOp.mk _ _; congr 1; exact mul_smul c d _
  smul_zero c := by
    change HSOp.mk _ _ = HSOp.mk _ _; congr 1; exact smul_zero c
  smul_add c a b := by
    cases a; cases b; change HSOp.mk _ _ = HSOp.mk _ _; congr 1; exact smul_add c _ _
  add_smul c d a := by
    cases a; change HSOp.mk _ _ = HSOp.mk _ _; congr 1; exact add_smul c d _
  zero_smul a := by
    cases a; change HSOp.mk _ _ = HSOp.mk _ _; congr 1; exact zero_smul ℂ _

/-- Hilbert-Schmidt inner product `⟪S, T⟫_{HS} = ∑' n, ⟪S (e n), T (e n)⟫`. -/
def hsInner (S T : HSOp e) : ℂ :=
  ∑' n : ℕ, inner ℂ (S.toCLM (e n)) (T.toCLM (e n))

instance : NormedAddCommGroup (HSOp e) :=
  have hsum : ∀ S T : HSOp e,
      Summable (fun n : ℕ => inner ℂ (S.toCLM (e n)) (T.toCLM (e n))) := by
    intro S T
    refine .of_norm_bounded ((S.summable_norm_sq.add T.summable_norm_sq).mul_left (1 / 2 : ℝ)) ?_
    intro n
    have hcs := norm_inner_le_norm (𝕜 := ℂ) (S.toCLM (e n)) (T.toCLM (e n))
    nlinarith [sq_nonneg (‖S.toCLM (e n)‖ - ‖T.toCLM (e n)‖)]
  InnerProductSpace.Core.toNormedAddCommGroup (cd :=
    { inner := hsInner e
      conj_inner_symm := fun S T => by
        unfold hsInner
        rw [← Complex.conjCLE_apply, Complex.conjCLE.map_tsum]
        congr 1; ext n
        exact inner_conj_symm _ _
      re_inner_nonneg := fun S => by
        unfold hsInner
        have h := Complex.reCLM.map_tsum (hsum S S)
        change (∑' n : ℕ, inner ℂ (S.toCLM (e n)) (S.toCLM (e n))).re =
          ∑' n : ℕ, (inner ℂ (S.toCLM (e n)) (S.toCLM (e n))).re at h
        change 0 ≤ (∑' n : ℕ, inner ℂ (S.toCLM (e n)) (S.toCLM (e n))).re
        rw [h]
        exact tsum_nonneg fun n => by
          have hnn : 0 ≤ RCLike.re (inner ℂ (S.toCLM (e n)) (S.toCLM (e n))) := inner_self_nonneg
          simpa using hnn
      add_left := fun S₁ S₂ T => by
        unfold hsInner
        rw [← (hsum S₁ T).tsum_add (hsum S₂ T)]
        congr 1; ext n
        change inner ℂ (S₁.toCLM (e n) + S₂.toCLM (e n)) (T.toCLM (e n)) = _
        simp [inner_add_left]
      smul_left := fun S T c => by
        unfold hsInner
        rw [← tsum_mul_left]
        congr 1; ext n
        change inner ℂ (c • S.toCLM (e n)) (T.toCLM (e n)) = _
        simp [inner_smul_left]
      definite := fun S hS => by
        have hre : ∑' n : ℕ, ‖S.toCLM (e n)‖ ^ 2 = 0 := by
          have h := Complex.reCLM.map_tsum (hsum S S)
          change (hsInner e S S).re =
            ∑' n : ℕ, (inner ℂ (S.toCLM (e n)) (S.toCLM (e n))).re at h
          rw [hS, Complex.zero_re] at h
          rw [tsum_congr fun n => InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) (S.toCLM (e n))]
          exact h.symm
        have hzero : ∀ n : ℕ, S.toCLM (e n) = 0 := fun n => by
          have hle : ‖S.toCLM (e n)‖ ^ 2 ≤ ∑' k : ℕ, ‖S.toCLM (e k)‖ ^ 2 :=
            S.summable_norm_sq.le_tsum n (fun _ _ => sq_nonneg _)
          rw [hre] at hle
          exact norm_eq_zero.mp <| sq_eq_zero_iff.mp <| le_antisymm hle (sq_nonneg _)
        cases S with | mk f hf =>
        have hfun : f = 0 := by
          ext1 x
          have hx : x ∈ (Submodule.span ℂ (Set.range e)).topologicalClosure := by
            rw [e.dense_span]; trivial
          have hle : (Submodule.span ℂ (Set.range e)).topologicalClosure ≤
              LinearMap.ker f.toLinearMap := by
            apply Submodule.topologicalClosure_minimal
            · rw [Submodule.span_le]
              rintro y ⟨n, rfl⟩
              exact hzero n
            · exact isClosed_eq f.continuous continuous_const
          exact hle hx
        subst hfun
        rfl })

instance : InnerProductSpace ℂ (HSOp e) :=
  have hsum : ∀ S T : HSOp e,
      Summable (fun n : ℕ => inner ℂ (S.toCLM (e n)) (T.toCLM (e n))) := by
    intro S T
    refine .of_norm_bounded ((S.summable_norm_sq.add T.summable_norm_sq).mul_left (1 / 2 : ℝ)) ?_
    intro n
    have hcs := norm_inner_le_norm (𝕜 := ℂ) (S.toCLM (e n)) (T.toCLM (e n))
    nlinarith [sq_nonneg (‖S.toCLM (e n)‖ - ‖T.toCLM (e n)‖)]
  InnerProductSpace.ofCore (cd :=
    { inner := hsInner e
      conj_inner_symm := fun S T => by
        unfold hsInner
        rw [← Complex.conjCLE_apply, Complex.conjCLE.map_tsum]
        congr 1; ext n
        exact inner_conj_symm _ _
      re_inner_nonneg := fun S => by
        unfold hsInner
        have h := Complex.reCLM.map_tsum (hsum S S)
        change (∑' n : ℕ, inner ℂ (S.toCLM (e n)) (S.toCLM (e n))).re =
          ∑' n : ℕ, (inner ℂ (S.toCLM (e n)) (S.toCLM (e n))).re at h
        change 0 ≤ (∑' n : ℕ, inner ℂ (S.toCLM (e n)) (S.toCLM (e n))).re
        rw [h]
        exact tsum_nonneg fun n => by
          have hnn : 0 ≤ RCLike.re (inner ℂ (S.toCLM (e n)) (S.toCLM (e n))) := inner_self_nonneg
          simpa using hnn
      add_left := fun S₁ S₂ T => by
        unfold hsInner
        rw [← (hsum S₁ T).tsum_add (hsum S₂ T)]
        congr 1; ext n
        change inner ℂ (S₁.toCLM (e n) + S₂.toCLM (e n)) (T.toCLM (e n)) = _
        simp [inner_add_left]
      smul_left := fun S T c => by
        unfold hsInner
        rw [← tsum_mul_left]
        congr 1; ext n
        change inner ℂ (c • S.toCLM (e n)) (T.toCLM (e n)) = _
        simp [inner_smul_left] })

end HSOpInstances

/-- Rank-one Hilbert-Schmidt operator `w ↦ ⟪v, w⟫ • u`. -/
def rankOneOp (e : HilbertBasis ℕ ℂ L2R) (u v : L2R) : HSOp e where
  toCLM := InnerProductSpace.rankOne ℂ u v
  summable_norm_sq := by
    have hs : Summable (fun k : ℕ => inner ℂ v (e k) * inner ℂ (e k) v) :=
      e.summable_inner_mul_inner v v
    have hre : Summable (fun k : ℕ => ‖inner ℂ v (e k)‖ ^ 2) := by
      have hsub := Complex.reCLM.summable hs
      refine hsub.congr fun k => ?_
      change (inner ℂ v (e k) * inner ℂ (e k) v).re = ‖inner ℂ v (e k)‖ ^ 2
      rw [← inner_conj_symm (e k) v, Complex.mul_conj']
      norm_cast
    simpa [InnerProductSpace.rankOne_apply, norm_smul, mul_pow] using hre.mul_right (‖u‖ ^ 2)

/-- Projection operator `P_n^λ` onto `Span{e_n^λ}`. -/
def projOp (e : HilbertBasis ℕ ℂ L2R) (n : ℕ) (lam : ℝ) : HSOp e :=
  rankOneOp e (scaleVec lam (e n)) (scaleVec lam (e n))

/-- The subspace `H_n = { λ ↦ f(λ) P_n^λ : f ∈ L^2(ℝ) } ⊆ L^2(ℝ, 𝒮)`. -/
def HSubspace (e : HilbertBasis ℕ ℂ L2R) (n : ℕ) :
    Submodule ℂ (Lp (HSOp e) 2 (volume : Measure ℝ)) where
  carrier := { T : Lp (HSOp e) 2 (volume : Measure ℝ) |
    ∃ f : L2R, ∀ᵐ lam ∂volume, T lam = (f lam) • projOp e n lam }
  zero_mem' := ⟨0, by
    filter_upwards [Lp.coeFn_zero (HSOp e) 2 volume, Lp.coeFn_zero ℂ 2 volume] with lam h1 h2
    rw [h1, h2, Pi.zero_apply, Pi.zero_apply, zero_smul]⟩
  add_mem' := by
    rintro a b ⟨f, hf⟩ ⟨g, hg⟩
    refine ⟨f + g, ?_⟩
    filter_upwards [hf, hg, Lp.coeFn_add a b, Lp.coeFn_add f g] with lam ha hb hab hfg
    simp only [Pi.add_apply] at hab hfg
    rw [hab, ha, hb, hfg, add_smul]
  smul_mem' := by
    rintro c a ⟨f, hf⟩
    refine ⟨c • f, ?_⟩
    filter_upwards [hf, Lp.coeFn_smul c a, Lp.coeFn_smul c f] with lam ha hca hcf
    simp only [Pi.smul_apply] at hca hcf
    rw [hca, ha, hcf, smul_assoc]

/-- Is it true that `L^2(ℝ, 𝒮) = ⨁_{n=0}^∞ H_n`? -/
theorem main :
    ∀ (e : HilbertBasis ℕ ℂ L2R), (⨆ n : ℕ, HSubspace e n).topologicalClosure = ⊤ := by
  sorry

end OMA.S_mo_464797

end
