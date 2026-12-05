import OMAStatements.S_mo_482456

open CategoryTheory CategoryTheory.Limits UniformSpace
open OMA.S_mo_482456

namespace BanachColimitProof

universe u
noncomputable section

/-- The completion of the polynomial algebra with Gauss radius two contains
monomials of norm `2 ^ n`, even when the norm on the base field is trivial. -/
private theorem exists_unbounded_alg (K : Type u) [NormedField K] [IsUltrametricDist K] :
    ∃ B : BanachAlg K, ∀ t : ℝ, ∃ b : B.carrier, t < ‖b‖ := by
  let v := NormedField.toAbsoluteValue K
  have hv : IsNonarchimedean v := IsUltrametricDist.isNonarchimedean_norm
  let : IsAbsoluteValue (Polynomial.gaussNorm v 2) :=
    Polynomial.gaussNorm_isAbsoluteValue hv (by norm_num)
  let w := IsAbsoluteValue.toAbsoluteValue (Polynomial.gaussNorm v 2)
  let : NormedCommRing (Polynomial K) :=
    { w.toNormedRing, (inferInstance : CommRing (Polynomial K)) with }
  let : NormedAlgebra K (Polynomial K) :=
    { (inferInstance : Algebra K (Polynomial K)) with
      norm_smul_le := by
        intro c p
        rw [Algebra.smul_def]
        change w (Polynomial.C c * p) ≤ ‖c‖ * w p
        rw [map_mul]
        exact le_of_eq (congrArg (· * w p) (Polynomial.gaussNorm_C v 2 c)) }
  have hpoly (p q : Polynomial K) : ‖p + q‖ ≤ max ‖p‖ ‖q‖ :=
    Polynomial.isNonarchimedean_gaussNorm v hv (by norm_num : (0 : ℝ) ≤ 2) p q
  let : IsUltrametricDist (Completion (Polynomial K)) :=
    IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm (by
      intro x y
      induction x, y using Completion.induction_on₂ with
      | hp => apply isClosed_le <;> fun_prop
      | ih p q => simpa only [← Completion.coe_add, Completion.norm_coe] using hpoly p q)
  refine ⟨⟨Completion (Polynomial K)⟩, ?_⟩
  intro t
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt t (by norm_num : (1 : ℝ) < 2)
  refine ⟨((Polynomial.monomial n (1 : K) : Polynomial K) : Completion (Polynomial K)), ?_⟩
  change t < ‖((_ : Polynomial K) : Completion (Polynomial K))‖
  rw [Completion.norm_coe]
  change t < Polynomial.gaussNorm v 2 (Polynomial.monomial n 1)
  simpa only [Polynomial.gaussNorm_monomial, map_one, one_mul] using hn

/-- Use the maximum of the two coefficient norms on the dual numbers. -/
private def dualAlg (K R : Type u) [NormedField K] [NormedCommRing R] [NormedAlgebra K R]
    [CompleteSpace R] [IsUltrametricDist R] : BanachAlg K := by
  let nr : NormedCommRing (DualNumber R) :=
    { (inferInstance : CommRing (DualNumber R)),
      (inferInstance : NormedAddCommGroup (R × R)) with
      norm_mul_le := by
        intro x y
        change max ‖x.fst * y.fst‖ ‖x.fst * y.snd + x.snd * y.fst‖ ≤
          max ‖x.fst‖ ‖x.snd‖ * max ‖y.fst‖ ‖y.snd‖
        apply max_le
        · exact (norm_mul_le ..).trans (mul_le_mul (le_max_left ..) (le_max_left ..)
            (norm_nonneg _) (le_trans (norm_nonneg _) (le_max_left ..)))
        · apply (IsUltrametricDist.norm_add_le_max ..).trans
          apply max_le
          · exact (norm_mul_le ..).trans (mul_le_mul (le_max_left ..) (le_max_right ..)
              (norm_nonneg _) (le_trans (norm_nonneg _) (le_max_left ..)))
          · exact (norm_mul_le ..).trans (mul_le_mul (le_max_right ..) (le_max_left ..)
              (norm_nonneg _) (le_trans (norm_nonneg _) (le_max_left ..))) }
  refine @BanachAlg.mk K _ (DualNumber R) nr ?_ ?_ ?_
  · refine @NormedAlgebra.mk K (DualNumber R) _
      (@NormedCommRing.toSeminormedCommRing _ nr).toSeminormedRing
      (inferInstance : Algebra K (DualNumber R)) ?_
    intro c x
    change max ‖c • x.fst‖ ‖c • x.snd‖ ≤ ‖c‖ * max ‖x.fst‖ ‖x.snd‖
    simp [norm_smul, mul_max_of_nonneg _ _ (norm_nonneg c)]
  · apply @IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm (DualNumber R)
      (inferInstance : SeminormedAddGroup (R × R))
    intro x y
    change max ‖x.fst + y.fst‖ ‖x.snd + y.snd‖ ≤
        max (max ‖x.fst‖ ‖x.snd‖) (max ‖y.fst‖ ‖y.snd‖)
    have hf := IsUltrametricDist.norm_add_le_max x.fst y.fst
    have hs := IsUltrametricDist.norm_add_le_max x.snd y.snd
    exact (max_le_max hf hs).trans_eq (max_max_max_comm ..)
  · exact inferInstanceAs (CompleteSpace (R × R))

/-- Every square-zero element determines a bounded unital map from the dual numbers. -/
private theorem realize_nilpotent {K : Type u} [NormedField K] [CompleteSpace K]
    [IsUltrametricDist K] (B : BanachAlg K) (z : B.carrier) (hz : z * z = 0) :
    ∃ f : dualAlg K K ⟶ B, f.val (DualNumber.eps : DualNumber K) = z := by
  let e : {fe : (K →ₐ[K] B.carrier) × B.carrier // fe.2 * fe.2 = 0 ∧
      ∀ a, Commute fe.2 (fe.1 a)} := ⟨(Algebra.ofId K B.carrier, z), hz, fun _ => Commute.all ..⟩
  let f := DualNumber.lift e
  refine ⟨⟨f, ‖(1 : B.carrier)‖ * (1 + ‖z‖), by positivity, ?_⟩, DualNumber.lift_apply_eps e⟩
  intro x
  change DualNumber K at x
  change ‖algebraMap K B.carrier x.fst + algebraMap K B.carrier x.snd * z‖ ≤
    ‖(1 : B.carrier)‖ * (1 + ‖z‖) * max ‖x.fst‖ ‖x.snd‖
  calc
    _ ≤ ‖algebraMap K B.carrier x.fst‖ + ‖algebraMap K B.carrier x.snd‖ * ‖z‖ :=
      (norm_add_le ..).trans (add_le_add (le_refl _) (norm_mul_le ..))
    _ ≤ _ := by
      rw [norm_algebraMap, norm_algebraMap]
      have h₁ := le_max_left ‖x.fst‖ ‖x.snd‖
      have h₂ := le_max_right ‖x.fst‖ ‖x.snd‖
      calc
        _ ≤ max ‖x.fst‖ ‖x.snd‖ * ‖(1 : B.carrier)‖ +
            max ‖x.fst‖ ‖x.snd‖ * ‖(1 : B.carrier)‖ * ‖z‖ := by gcongr
        _ = _ := by ring

private theorem no_countable_coproduct (K : Type u) [NormedField K] [CompleteSpace K]
    [IsUltrametricDist K] : ¬ HasCoproduct (fun _ : ℕ => dualAlg K K) := by
  intro h
  let A := fun _ : ℕ => dualAlg K K
  let x (n : ℕ) : (∐ A).carrier := (Sigma.ι A n).val (DualNumber.eps : DualNumber K)
  obtain ⟨B, hB⟩ := exists_unbounded_alg K
  let D := dualAlg K B.carrier
  have large (t : ℝ) : ∃ z : D.carrier, z * z = 0 ∧ t < ‖z‖ := by
    obtain ⟨b, hb⟩ := hB t
    refine ⟨TrivSqZeroExt.inr b, TrivSqZeroExt.inr_mul_inr _ _ _, ?_⟩
    exact hb.trans_le (le_max_right _ _)
  choose z hz hzlarge using fun n : ℕ => large (n * ‖x n‖)
  choose f hf using fun n : ℕ => realize_nilpotent D (z n) (hz n)
  let g : ∐ A ⟶ D := Sigma.desc (f := A) f
  obtain ⟨C, _, hC⟩ := g.property
  obtain ⟨n, hn⟩ := exists_nat_gt C
  have hfac : g.val (x n) = z n := by
    exact (congrArg (fun m : A n ⟶ D => m.val (DualNumber.eps : DualNumber K)) (Sigma.ι_desc (f := A) f n)).trans (hf n)
  have hb := hC (x n)
  rw [hfac] at hb
  exact (hzlarge n).not_ge (hb.trans (mul_le_mul_of_nonneg_right hn.le (norm_nonneg _)))

end
end BanachColimitProof

theorem OMA.solution : type_of% @OMA.S_mo_482456.main := by
  intro K _ _ _ h
  exact BanachColimitProof.no_countable_coproduct K inferInstance
