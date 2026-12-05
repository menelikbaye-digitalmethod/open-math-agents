import OMAStatements.S_mo_408195
import Mathlib.Algebra.Field.ULift
import Mathlib.Analysis.Complex.Cardinality
import Mathlib.Analysis.Complex.IsIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.RingTheory.Algebraic.Cardinality
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Instances.Complex
import Mathlib.SetTheory.Cardinal.Ordinal

open Set Cardinal TopologicalSpace Topology

namespace MO408195

-- The minimum-modulus argument uses only the elementary polynomial and power APIs.
open Polynomial in
private theorem complex_polynomial_has_root {p : ℂ[X]} (hp : 0 < p.degree) :
    ∃ z, p.IsRoot z := by
  obtain ⟨z₀, hmin⟩ := p.exists_forall_norm_le
  by_cases hz₀ : p.eval z₀ = 0
  · exact ⟨z₀, hz₀⟩
  let a := p.eval z₀
  let P := p.comp (X + C z₀)
  let q := P - C a
  have hq : q ≠ 0 := by
    intro h
    have hP : P = C a := sub_eq_zero.mp h
    have hdeg : 0 < P.natDegree := by
      show 0 < (p.comp (X + C z₀)).natDegree
      rwa [natDegree_comp, natDegree_X_add_C, mul_one, natDegree_pos_iff_degree_pos]
    simp [hP] at hdeg
  let k := q.natTrailingDegree
  have hk : k ≠ 0 := natTrailingDegree_ne_zero.mpr ⟨hq, by
    rw [coeff_zero_eq_eval_zero]
    simp [q, P, a, eval_comp]⟩
  obtain ⟨r, hr⟩ : X ^ k ∣ q :=
    X_pow_dvd_iff.mpr fun j hj => coeff_eq_zero_of_lt_natTrailingDegree hj
  have hr₀ : r.eval 0 ≠ 0 := by
    rw [← coeff_zero_eq_eval_zero]
    have hc : q.coeff k ≠ 0 := coeff_natTrailingDegree_ne_zero.mpr hq
    simpa [hr, coeff_X_pow_mul'] using hc
  let u := (-a / r.eval 0) ^ ((k : ℂ)⁻¹)
  have hu : u ^ k = -a / r.eval 0 := Complex.cpow_nat_inv_pow _ hk
  let A : ℝ → ℂ := fun t => u ^ k * r.eval (u * (t : ℂ)) / a
  have hA₀ : A 0 = -1 := by
    change u ^ k * r.eval (u * ((0 : ℝ) : ℂ)) / a = -1
    rw [Complex.ofReal_zero, mul_zero, hu]
    field_simp [hr₀, hz₀, a]
  have hcont : Continuous A := by
    have hrcont : Continuous (fun z => r.eval z) := r.continuous
    fun_prop
  obtain ⟨δ, hδ, hb⟩ :=
    Metric.continuousAt_iff.mp (hcont.continuousAt (x := 0)) (1/2) (by norm_num)
  obtain ⟨t, ht₀, ht⟩ := exists_between (lt_min zero_lt_one hδ)
  have ht₁ : t < 1 := ht.trans_le (min_le_left _ _)
  have htδ : dist t 0 < δ := by
    simpa [Real.dist_eq, abs_of_pos ht₀] using ht.trans_le (min_le_right _ _)
  have hAt : ‖A t + 1‖ < 1/2 := by
    simpa [dist_eq_norm, hA₀] using hb htδ
  have hpow₀ : 0 < t ^ k := pow_pos ht₀ _
  have hpow₁ : t ^ k < 1 := pow_lt_one₀ ht₀.le ht₁ hk
  have hsmall : ‖(1 : ℂ) + ((t ^ k : ℝ) : ℂ) * A t‖ < 1 := by
    have heq : (1 : ℂ) + ((t ^ k : ℝ) : ℂ) * A t =
        ((1 - t ^ k : ℝ) : ℂ) + ((t ^ k : ℝ) : ℂ) * (A t + 1) := by
      push_cast
      ring
    rw [heq]
    calc
      _ ≤ ‖((1 - t ^ k : ℝ) : ℂ)‖ + ‖((t ^ k : ℝ) : ℂ) * (A t + 1)‖ :=
        norm_add_le _ _
      _ = 1 - t ^ k + t ^ k * ‖A t + 1‖ := by
        rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg (sub_nonneg.mpr hpow₁.le), abs_of_pos hpow₀]
      _ < 1 := by nlinarith [mul_pos hpow₀ (sub_pos.mpr hAt)]
  have ha : a ≠ 0 := hz₀
  have hpval : p.eval (u * (t : ℂ) + z₀) = a * (1 + ((t ^ k : ℝ) : ℂ) * A t) := by
    have h := congrArg (fun f : ℂ[X] => f.eval (u * (t : ℂ))) hr
    simp only [q, P, eval_sub, eval_comp, eval_add, eval_X, eval_C, eval_mul, eval_pow, mul_pow] at h
    rw [sub_eq_iff_eq_add.mp h]
    simp only [A, Complex.ofReal_pow]
    field_simp
    ring
  exfalso
  apply (not_lt_of_ge (hmin (u * (t : ℂ) + z₀)))
  rw [hpval, norm_mul]
  simpa only [mul_one] using mul_lt_mul_of_pos_left hsmall (norm_pos_iff.mpr ha)

open Polynomial in
private theorem complex_alg_closed : IsAlgClosed ℂ :=
  IsAlgClosed.of_exists_root _ fun _ _ hp =>
    complex_polynomial_has_root (degree_pos_of_irreducible hp)

private theorem realOpen_has_point_outside {U s : Set ℝ} (ho : IsOpen U)
    (hn : U.Nonempty) (hs : #s < 𝔠) : ∃ x ∈ U, x ∉ s := by
  obtain ⟨x, hx⟩ := hn
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.mp ho x hx
  have hlt : x - ε < x + ε := by linarith
  have hsub : Ioo (x - ε) (x + ε) ⊆ U := by
    intro y hy
    apply hb
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hnot : ¬ Ioo (x - ε) (x + ε) ⊆ s := fun h =>
    (not_le_of_gt hs) ((mk_Ioo_real hlt).symm.le.trans (mk_le_mk_of_subset h))
  obtain ⟨y, hy, hys⟩ := Set.not_subset.mp hnot
  exact ⟨y, hsub hy, hys⟩

private theorem continuous_horizontal (b : ℝ) : Continuous (fun a : ℝ => (⟨a, b⟩ : ℂ)) := by
  simp only [Complex.mk_eq_add_mul_I]
  fun_prop

private theorem continuous_vertical (a : ℝ) : Continuous (fun b : ℝ => (⟨a, b⟩ : ℂ)) := by
  simp only [Complex.mk_eq_add_mul_I]
  fun_prop

-- A set of cardinality below the continuum leaves a vertical and horizontal line
-- joining points of any prescribed two nonempty open sets.
private theorem separator_card {U V : Set ℂ} (hU : IsOpen U) (hV : IsOpen V)
    (hUn : U.Nonempty) (hVn : V.Nonempty) (hUV : Disjoint U V) :
    𝔠 ≤ #((U ∪ V)ᶜ : Set ℂ) := by
  let s := (U ∪ V)ᶜ
  by_contra! hs
  change #s < 𝔠 at hs
  obtain ⟨x, hx⟩ := hUn
  obtain ⟨y, hy⟩ := hVn
  obtain ⟨a, ha, has⟩ := realOpen_has_point_outside
    (hU.preimage (continuous_horizontal x.im)) ⟨x.re, by simpa using hx⟩
    ((mk_image_le (f := Complex.re) (s := s)).trans_lt hs)
  obtain ⟨b, hb, hbs⟩ := realOpen_has_point_outside
    (hV.preimage (continuous_vertical y.re)) ⟨y.im, by simpa using hy⟩
    ((mk_image_le (f := Complex.im) (s := s)).trans_lt hs)
  let L := range (fun t : ℝ => (⟨a, t⟩ : ℂ))
  let M := range (fun t : ℝ => (⟨t, b⟩ : ℂ))
  have hL : L ⊆ U ∪ V := by
    rintro _ ⟨t, rfl⟩
    exact not_not.mp (fun h => has ⟨⟨a, t⟩, h, rfl⟩)
  have hM : M ⊆ U ∪ V := by
    rintro _ ⟨t, rfl⟩
    exact not_not.mp (fun h => hbs ⟨⟨t, b⟩, h, rfl⟩)
  have hconn : IsPreconnected (L ∪ M) :=
    IsPreconnected.union (⟨a, b⟩ : ℂ) ⟨b, rfl⟩ ⟨a, rfl⟩
      (isPreconnected_range (continuous_vertical a))
      (isPreconnected_range (continuous_horizontal b))
  rcases isPreconnected_iff_subset_of_disjoint.mp hconn U V hU hV (union_subset hL hM)
      (by rw [Set.disjoint_iff_inter_eq_empty.mp hUV, inter_empty]) with h | h
  · exact Set.disjoint_left.mp hUV (h (Or.inr ⟨y.re, rfl⟩)) hb
  · exact Set.disjoint_left.mp hUV ha (h (Or.inl ⟨x.im, rfl⟩))

private def LargeClosed :=
  {D : Set ℂ // IsClosed D ∧ 𝔠 ≤ #D}

private theorem largeClosed_card : #LargeClosed ≤ 𝔠 := by
  let B := countableBasis ℂ
  let encode : LargeClosed → Set B := fun D => {b | (b : Set ℂ) ⊆ D.1ᶜ}
  have hencode (D : LargeClosed) :
      ⋃₀ (Subtype.val '' encode D) = D.1ᶜ := by
    have hset : Subtype.val '' encode D = {b ∈ B | b ⊆ D.1ᶜ} := by
      apply Set.ext
      intro b
      constructor
      · rintro ⟨⟨_, hb⟩, hc, rfl⟩
        exact ⟨hb, hc⟩
      · rintro ⟨hb, hc⟩
        exact ⟨⟨b, hb⟩, hc, rfl⟩
    rw [hset]
    exact ((isBasis_countableBasis ℂ).open_eq_sUnion' D.2.1.isOpen_compl).symm
  have hinj : Function.Injective encode := by
    intro D E h
    apply Subtype.ext
    apply compl_injective
    rw [← hencode D, ← hencode E, h]
  refine (mk_le_of_injective hinj).trans ?_
  rw [mk_set, ← two_power_aleph0]
  exact power_le_power_left two_ne_zero (le_aleph0_iff_set_countable.mpr (countable_countableBasis ℂ))

private theorem adjoin_closure_small {s : Set ℂ} (hs : #s < 𝔠) :
    #(algebraicClosure (IntermediateField.adjoin ℚ s) ℂ) < 𝔠 := by
  have hQ : #ℚ ≤ ℵ₀ := mk_le_aleph0
  have hgen : #(IntermediateField.adjoin ℚ s) < 𝔠 :=
    (IntermediateField.cardinalMk_adjoin_le ℚ s).trans_lt
      (max_lt (max_lt (hQ.trans_lt aleph0_lt_continuum) hs) aleph0_lt_continuum)
  exact (Algebra.IsAlgebraic.cardinalMk_le_max (IntermediateField.adjoin ℚ s)
    (algebraicClosure (IntermediateField.adjoin ℚ s) ℂ)).trans_lt
      (max_lt hgen aleph0_lt_continuum)

private theorem choose_transcendental (s D : Set ℂ) (hs : #s < 𝔠) (hD : 𝔠 ≤ #D) :
    ∃ z ∈ D, Transcendental (IntermediateField.adjoin ℚ s) z := by
  let F := IntermediateField.adjoin ℚ s
  have hsub : ¬ D ⊆ (algebraicClosure F ℂ : Set ℂ) := fun h =>
    (not_le_of_gt (adjoin_closure_small hs)) (hD.trans (mk_le_mk_of_subset h))
  obtain ⟨z, hz, hz'⟩ := Set.not_subset.mp hsub
  exact ⟨z, hz, fun h => hz' (mem_algebraicClosure_iff.mpr h)⟩

private theorem independent_of_prefix {ι : Type*} [LinearOrder ι] {f : ι → ℂ}
    (hf : ∀ i, Transcendental (IntermediateField.adjoin ℚ (f '' Iio i)) (f i)) :
    AlgebraicIndependent ℚ f := by
  classical
  apply algebraicIndependent_of_finite_type
  intro t ht
  rw [← ht.coe_toFinset]
  change AlgebraicIndepOn ℚ f (↑ht.toFinset : Set ι)
  induction ht.toFinset using Finset.induction_on_max with
  | empty =>
    rw [Finset.coe_empty]
    exact algebraicIndependent_empty_type_iff.mpr (algebraMap ℚ ℂ).injective
  | insert i s hlt ih =>
    rw [Finset.coe_insert]
    apply ih.insert
    have hsub : f '' (↑s : Set ι) ⊆ f '' Iio i := image_mono (fun j hj => hlt j (by simpa using hj))
    have h := IntermediateField.transcendental_adjoin_iff.mp (hf i)
    exact h.of_tower_top_of_subalgebra_le (Algebra.adjoin_mono hsub)

private theorem exists_generators :
    ∃ s : Set ℂ, (∃ t : ℂ, Transcendental (IntermediateField.adjoin ℚ s) t) ∧
      ∀ D : LargeClosed, (s ∩ D.1).Nonempty := by
  classical
  -- The initial ordinal of the continuum has smaller proper initial segments.
  let J := (𝔠 : Cardinal).ord.ToType
  have hJ : #J = 𝔠 := mk_ord_toType _
  have hsmall (i : J) : #(Iio i) < 𝔠 := by
    simpa [J] using (mk_Iio_lt i (by simp [J]))
  obtain ⟨e⟩ := (Cardinal.le_def LargeClosed J).mp (largeClosed_card.trans hJ.symm.le)
  have : Nonempty LargeClosed :=
    ⟨⟨Set.univ, isClosed_univ, mk_univ_complex.symm.le⟩⟩
  let D : J → LargeClosed := Function.invFun e
  have hD : ∀ A : LargeClosed, D (e A) = A := Function.leftInverse_invFun e.injective
  -- Reserve t, and choose each new generator transcendental over t and its predecessors.
  obtain ⟨t, _, ht⟩ := choose_transcendental ∅ (Set.univ : Set ℂ)
    (by simp [continuum_pos]) mk_univ_complex.symm.le
  let pick (i : J) (g : ∀ j : J, j < i → ℂ) :
      ∃ z ∈ (D i).1,
        Transcendental (IntermediateField.adjoin ℚ (insert t (range fun j : Iio i => g j j.2))) z :=
    choose_transcendental _ _
      (mk_insert_le.trans_lt (add_one_lt_of_lt aleph0_le_continuum
        (mk_range_le.trans_lt (hsmall i)))) (D i).2.2
  let f : J → ℂ := wellFounded_lt.fix (fun i g => Classical.choose (pick i g))
  have hf (i : J) : f i ∈ (D i).1 ∧
      Transcendental (IntermediateField.adjoin ℚ (insert t (range fun j : Iio i => f j))) (f i) := by
    have heq : f i = Classical.choose (pick i (fun j _ => f j)) :=
      WellFounded.fix_eq _ _ _
    rw [heq]
    exact Classical.choose_spec (pick i (fun j _ => f j))
  let x : WithBot J → ℂ := fun i => WithBot.recBotCoe t f i
  have hbot : x ⊥ = t := rfl
  have hcoe (i : J) : x (i : WithBot J) = f i := rfl
  have hind : AlgebraicIndependent ℚ x := by
    apply independent_of_prefix
    intro i
    induction i using WithBot.recBotCoe with
    | bot =>
      rw [isMin_bot.Iio_eq, Set.image_empty, hbot]
      exact ht
    | coe i =>
      rw [hcoe, IntermediateField.transcendental_adjoin_iff]
      apply (IntermediateField.transcendental_adjoin_iff.mp (hf i).2).of_tower_top_of_subalgebra_le
      apply Algebra.adjoin_mono
      rintro _ ⟨j, hj, rfl⟩
      induction j using WithBot.recBotCoe with
      | bot => simp [hbot]
      | coe j =>
        exact Or.inr ⟨⟨j, WithBot.coe_lt_coe.mp hj⟩, (hcoe j).symm⟩
  refine ⟨range f, ⟨t, ?_⟩, fun A => ?_⟩
  · have hnone : (⊥ : WithBot J) ∉ range ((↑) : J → WithBot J) := by simp
    have hRange : x '' range ((↑) : J → WithBot J) = range f :=
      (Set.range_comp x _).symm.trans (congrArg Set.range (funext hcoe))
    have h := hind.transcendental_adjoin hnone
    rw [hRange, hbot] at h
    exact IntermediateField.transcendental_adjoin_iff.mpr h
  · refine ⟨f (e A), mem_range_self _, ?_⟩
    simpa only [hD A] using (hf (e A)).1

private theorem isConnected_of_hits {s : Set ℂ} (hd : Dense s)
    (hits : ∀ D : LargeClosed, (s ∩ D.1).Nonempty) : IsConnected s := by
  refine ⟨hd.nonempty, isPreconnected_iff_subset_of_disjoint.mpr ?_⟩
  intro U V hU hV hcov hdj
  have hUV : Disjoint U V := by
    rw [Set.disjoint_iff_inter_eq_empty, ← Set.not_nonempty_iff_eq_empty]
    intro h
    obtain ⟨z, hz, hzs⟩ := (dense_iff_inter_open.mp hd) (U ∩ V) (hU.inter hV) h
    have : z ∈ s ∩ (U ∩ V) := ⟨hzs, hz⟩
    simp [hdj] at this
  by_contra! h
  have hUn : U.Nonempty := by
    obtain ⟨z, hzs, hzV⟩ := Set.not_subset.mp h.2
    exact ⟨z, (hcov hzs).resolve_right hzV⟩
  have hVn : V.Nonempty := by
    obtain ⟨z, hzs, hzU⟩ := Set.not_subset.mp h.1
    exact ⟨z, (hcov hzs).resolve_left hzU⟩
  let D : LargeClosed := ⟨(U ∪ V)ᶜ, (hU.union hV).isClosed_compl, separator_card hU hV hUn hVn hUV⟩
  obtain ⟨z, hzs, hzD⟩ := hits D
  exact hzD (hcov hzs)

private theorem dense_of_I (K : Subfield ℂ) (hI : Complex.I ∈ K) : Dense (K : Set ℂ) := by
  let : IsTopologicalDivisionRing ℂ := IsTopologicalDivisionRing.mk
  rcases Complex.subfield_eq_of_closed (Subfield.isClosed_topologicalClosure K) with h | h
  · have hmem := K.le_topologicalClosure hI
    rw [h] at hmem
    obtain ⟨r, hr⟩ := hmem
    have hi := congrArg Complex.im hr
    simp at hi
  · rw [dense_iff_closure_eq]
    change (K.topologicalClosure : Set ℂ) = Set.univ
    simp [h]

private theorem exists_counterexample :
    ∃ K : Subfield ℂ, IsAlgClosed K ∧ IsConnected (K : Set ℂ) ∧ ∃ t : ℂ, t ∉ K := by
  obtain ⟨s, ⟨t, ht⟩, hits⟩ := exists_generators
  let F := IntermediateField.adjoin ℚ s
  let L := algebraicClosure F ℂ
  let K := L.toSubfield
  have : IsAlgClosed ℂ := complex_alg_closed
  have hAlg : IsAlgClosed L := IsAlgClosure.isAlgClosed F
  have hI : Complex.I ∈ L := mem_algebraicClosure_iff.mpr
    (Complex.isIntegral_rat_I.isAlgebraic.extendScalars (algebraMap ℚ F).injective)
  have hsub : s ⊆ (K : Set ℂ) := by
    intro z hz
    exact mem_algebraicClosure_iff.mpr
      (isAlgebraic_algebraMap (⟨z, IntermediateField.subset_adjoin ℚ s hz⟩ : F))
  refine ⟨K, hAlg, isConnected_of_hits (dense_of_I K hI) ?_, t, ?_⟩
  · intro D
    obtain ⟨z, hz, hzD⟩ := hits D
    exact ⟨z, hsub hz, hzD⟩
  · exact fun h => ht (mem_algebraicClosure_iff.mp h)

end MO408195

universe u

private theorem refutation :
    ¬ (∀ (K : Type u) [Field K] [TopologicalSpace K] [IsTopologicalRing K]
      [ContinuousInv₀ K] [ConnectedSpace K] [T2Space K] [IsAlgClosed K],
      ∃ e : K ≃+* ℂ, Continuous e ∧ Continuous e.symm) := by
  intro h
  obtain ⟨K, hAlg, hconn, t, ht⟩ := MO408195.exists_counterexample
  let : IsTopologicalRing K := Subring.instIsTopologicalRing K.toSubring
  let : ContinuousInv₀ K := ⟨fun x hx =>
    IsInducing.subtypeVal.continuousAt_iff.mpr
      (continuous_subtype_val.continuousAt.inv₀ (fun hz => hx (Subtype.ext hz)))⟩
  let : ConnectedSpace K := isConnected_iff_connectedSpace.mp hconn
  let e₀ : ULift.{u} K ≃+* K := ULift.ringEquiv
  let h₀ : ULift.{u} K ≃ₜ K := Homeomorph.ulift
  let : ContinuousInv₀ (ULift.{u} K) := ⟨fun x hx =>
    h₀.isInducing.continuousAt_iff.mpr
      (h₀.continuous.continuousAt.inv₀ (fun hz => hx (e₀.injective hz)))⟩
  let : ConnectedSpace (ULift.{u} K) := h₀.connectedSpace_iff.mpr inferInstance
  let : T2Space (ULift.{u} K) := h₀.symm.t2Space
  let : IsAlgClosed (ULift.{u} K) := ⟨fun p => by
    have hm := (IsAlgClosed.splits (p.map e₀.toRingHom)).map e₀.symm.toRingHom
    simpa [Polynomial.map_map] using hm⟩
  obtain ⟨e, _, he⟩ := h (ULift.{u} K)
  let j : ℂ →+* ℂ := K.subtype.comp (e₀.toRingHom.comp e.symm.toRingHom)
  have hj : Continuous j := continuous_subtype_val.comp (h₀.continuous.comp he)
  have hsurj : Function.Surjective j := by
    rcases Complex.ringHom_eq_id_or_conj_of_continuous hj with hId | hConj
    · rw [hId]
      exact Function.surjective_id
    · rw [hConj]
      exact Complex.conjAe.surjective
  obtain ⟨z, hz⟩ := hsurj t
  apply ht
  rw [← hz]
  exact (e₀ (e.symm z)).property

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_408195.main) := refutation
