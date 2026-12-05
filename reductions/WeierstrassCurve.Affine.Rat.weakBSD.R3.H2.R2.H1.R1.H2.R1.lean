import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R2_H1_R1

/-!
Separate the upper rank bound of the Heegner Euler-system argument from the
nonvanishing of the Heegner class in the negative eigenspace modulo torsion.
Multiplying by the order of the trace gives a genuinely anti-invariant
point. Over a rank-one abelian group the quotient by any such infinite
cyclic subgroup is torsion; no finite-generation premise is needed here.
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R2_H1_R1_H2_R1

open NumberField IsDedekindDomain WeierstrassCurve

/-- Heegner Euler-system upper bound over an imaginary quadratic field. -/
def H1 : Prop := ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic]
    (K : Type) [Field K] [NumberField K] [Algebra ℚ K] [DecidableEq K],
    Module.finrank ℚ K = 2 → ¬ IsTotallyReal K →
    (∀ p : HeightOneSpectrum (𝓞 ℚ),
      ¬ ((E.baseChange (p.adicCompletion ℚ)).minimal (p.adicCompletionIntegers ℚ)).HasGoodReduction
        (p.adicCompletionIntegers ℚ) →
      ∃ I J : Ideal (𝓞 K), I.IsPrime ∧ J.IsPrime ∧ I ≠ J ∧
        I * J = Ideal.map (algebraMap (𝓞 ℚ) (𝓞 K)) p.asIdeal) →
    ∀ U : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation (E.baseChange K) U →
      meromorphicOrderAt U 1 = 1 → Module.rank ℤ (E.baseChange K).Point ≤ 1

/-- The Gross–Zagier nonvanishing and conjugation statements, before killing
any torsion error in the negative eigenspace relation. -/
def H2 : Prop := ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic]
    (K : Type) [Field K] [NumberField K] [Algebra ℚ K] [DecidableEq K],
    Module.finrank ℚ K = 2 → ¬ IsTotallyReal K →
    (∀ p : HeightOneSpectrum (𝓞 ℚ),
      ¬ ((E.baseChange (p.adicCompletion ℚ)).minimal (p.adicCompletionIntegers ℚ)).HasGoodReduction
        (p.adicCompletionIntegers ℚ) →
      ∃ I J : Ideal (𝓞 K), I.IsPrime ∧ J.IsPrime ∧ I ≠ J ∧
        I * J = Ideal.map (algebraMap (𝓞 ℚ) (𝓞 K)) p.asIdeal) →
    ∀ L U : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation E L → meromorphicOrderAt L 1 = 0 →
      HasseWeil.HasMeromorphicContinuation (E.baseChange K) U → meromorphicOrderAt U 1 = 1 →
    ∃ (c : K ≃ₐ[ℚ] K) (P : (E.baseChange K).Point),
      ¬ IsOfFinAddOrder P ∧ IsOfFinAddOrder (Affine.Point.map (W' := E) c.toAlgHom P + P)

lemma zsmul_ne_zero_of_infinite {A : Type*} [AddCommGroup A] {Q : A}
    (hQ : ¬ IsOfFinAddOrder Q) {z : ℤ} (hz : z ≠ 0) : z • Q ≠ 0 := by
  intro h
  apply hQ
  refine isOfFinAddOrder_iff_nsmul_eq_zero.mpr
    ⟨z.natAbs, Int.natAbs_pos.mpr hz, ?_⟩
  rw [← natCast_zsmul]
  rcases Int.natAbs_eq z with e | e
  · rw [← e, h]
  · have hh : (z.natAbs : ℤ) = -z := by omega
    rw [hh, neg_smul, h, neg_zero]

lemma quotient_torsion_of_rank_le_one {A : Type} [AddCommGroup A]
    (hA : Module.rank ℤ A ≤ 1) (Q T : A) (hQ : ¬ IsOfFinAddOrder Q) :
    ∃ (m : ℕ), 0 < m ∧ ∃ k : ℤ, m • T = k • Q := by
  let S : Submodule ℤ A := Submodule.span ℤ {Q}
  let f : ℤ →ₗ[ℤ] S := (LinearMap.toSpanSingleton ℤ A Q).codRestrict S (fun a ↦
    Submodule.mem_span_singleton.mpr ⟨a, rfl⟩)
  have hf : Function.Injective f := by
    apply (injective_iff_map_eq_zero f).mpr
    intro a ha
    by_contra he
    exact zsmul_ne_zero_of_infinite hQ he (congrArg Subtype.val ha)
  have hS : 1 ≤ Module.rank ℤ S := by
    simpa using LinearMap.rank_le_of_injective f hf
  have hs : Module.rank ℤ (A ⧸ S) + 1 ≤ 1 := by
    calc Module.rank ℤ (A ⧸ S) + 1
      _ ≤ Module.rank ℤ (A ⧸ S) + Module.rank ℤ S := add_le_add_right hS _
      _ = Module.rank ℤ A := S.rank_quotient_add_rank
      _ ≤ 1 := hA
  have hz : Module.rank ℤ (A ⧸ S) = 0 := by
    by_contra hn
    have hh := add_le_add_left (Cardinal.one_le_iff_ne_zero.mpr hn) (1 : Cardinal)
    exact (by norm_num : ¬ ((1:Cardinal) + 1 ≤ 1)) (hh.trans hs)
  obtain ⟨a, hane, ha⟩ := rank_eq_zero_iff.mp hz (S.mkQ T)
  have hmem : a • T ∈ S := by
    apply (Submodule.Quotient.mk_eq_zero S).mp
    exact (map_smul S.mkQ a T).trans ha
  obtain ⟨k,hk⟩ := Submodule.mem_span_singleton.mp hmem
  refine ⟨a.natAbs, Int.natAbs_pos.mpr hane, ?_⟩
  rw [← natCast_zsmul]
  rcases Int.natAbs_eq a with he | he
  · exact ⟨k, by rw [← he, hk]⟩
  · have hh : (a.natAbs : ℤ) = -a := by omega
    exact ⟨-k, by rw [hh, neg_smul, neg_smul, hk]⟩

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R2_H1_R1.H2 := by
  intro h1 h2 E hE K _ _ _ _ hdeg hreal hsplit L U hL hz hU ho
  have hr := h1 E K hdeg hreal hsplit U hU ho
  obtain ⟨c,P,hP,ht⟩ := h2 E K hdeg hreal hsplit L U hL hz hU ho
  obtain ⟨m, hm, hmul⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp ht
  let Q := m • P
  have hQ : ¬ IsOfFinAddOrder Q := by
    intro h
    obtain ⟨n,hn,hzero⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp h
    exact hP (isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨n*m,mul_pos hn hm,by rwa [mul_smul]⟩)
  refine ⟨c,Q,?_,hQ,fun T ↦ quotient_torsion_of_rank_le_one hr Q T hQ⟩
  apply eq_neg_of_add_eq_zero_left
  dsimp only [Q]
  rwa [map_nsmul, ← smul_add]

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R2_H1_R1_H2_R1
