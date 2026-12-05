import OMAStatements.S_mo_393323
import Mathlib

open OMA.S_mo_393323

theorem mo393323_fin {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {ι : Type*} (b : Module.Basis ι ℝ X) :
    {i : ι | Continuous (b.coord i)}.Finite := by
  classical
  by_contra hinf
  obtain ⟨e, he⟩ : ∃ e : ℕ → ι, Function.Injective e ∧ ∀ n, Continuous (b.coord (e n)) := by
    let f := (Set.Infinite.natEmbedding _ hinf)
    exact ⟨fun n => (f n : ι), fun a c h => f.injective (Subtype.ext h), fun n => (f n).2⟩
  obtain ⟨hinj, hcont⟩ := he
  let C : ℕ → X →L[ℝ] ℝ := fun n => ⟨b.coord (e n), hcont n⟩
  let t : ℕ → ℝ := fun n => (1 / 2 : ℝ) ^ n / (‖b (e n)‖ + 1)
  have ht : ∀ n, 0 < t n := fun n => by positivity
  have hsum : Summable (fun n => t n • b (e n)) := by
    refine Summable.of_norm_bounded (summable_geometric_two) (fun n => ?_)
    rw [norm_smul, Real.norm_of_nonneg (ht n).le]
    have h1 : ‖b (e n)‖ ≤ ‖b (e n)‖ + 1 := by linarith
    have h2 : 0 < ‖b (e n)‖ + 1 := by positivity
    calc t n * ‖b (e n)‖ = (1 / 2 : ℝ) ^ n * (‖b (e n)‖ / (‖b (e n)‖ + 1)) := by
          simp only [t]; ring
      _ ≤ (1 / 2 : ℝ) ^ n * 1 := by
          gcongr; rw [div_le_one h2]; exact h1
      _ = (1 / 2 : ℝ) ^ n := mul_one _
  set x := ∑' n, t n • b (e n)
  have hcoord : ∀ m, b.repr x (e m) = t m := by
    intro m
    have := (C m).map_tsum hsum
    have hC : ∀ n, C m (t n • b (e n)) = if n = m then t m else 0 := by
      intro n
      show b.coord (e m) (t n • b (e n)) = _
      rw [map_smul, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply,
        smul_eq_mul]
      by_cases h : n = m
      · subst h; simp
      · rw [if_neg (fun h' => h (hinj h')), if_neg h, mul_zero]
    simp only [hC] at this
    rw [tsum_ite_eq] at this
    exact this
  have hsupp : ∀ m, e m ∈ (b.repr x).support := by
    intro m
    rw [Finsupp.mem_support_iff, hcoord]
    exact (ht m).ne'
  exact Set.infinite_of_injective_forall_mem hinj hsupp (b.repr x).support.finite_toSet

theorem OMA.solution : type_of% @OMA.S_mo_393323.main := by
  intro X _ _ _ hX
  classical
  let b0 := Module.Basis.ofVectorSpace ℝ X
  let ι := Module.Basis.ofVectorSpaceIndex ℝ X
  have hιinf : Infinite ι := by
    by_contra h
    rw [not_infinite_iff_finite] at h
    exact hX (Module.Finite.of_basis b0)
  set S := {i : ι | Continuous (b0.coord i)} with hSdef
  have hSfin : S.Finite := mo393323_fin b0
  have hScinf : Sᶜ.Infinite := hSfin.infinite_compl
  -- an injection from S into its complement
  obtain ⟨v, hvinj, hvS⟩ : ∃ v : S → ι, Function.Injective v ∧ ∀ j, v j ∉ S := by
    have : Finite S := hSfin.to_subtype
    have : Infinite (Sᶜ : Set ι) := hScinf.to_subtype
    obtain ⟨n, ⟨eqv⟩⟩ := Finite.exists_equiv_fin S
    let N := Infinite.natEmbedding (Sᶜ : Set ι)
    refine ⟨fun j => (N (eqv j : ℕ) : ι), fun a c h => ?_, fun j => (N _).2⟩
    have h1 := N.injective (Subtype.ext h)
    exact eqv.injective (Fin.ext h1)
  have hSf : Finite S := hSfin.to_subtype
  have : Fintype S := Fintype.ofFinite S
  have hvb : ∀ (j k : S), b0.coord (v j) (b0 (k : ι)) = 0 := by
    intro j k
    rw [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply, if_neg]
    intro h; exact hvS j (h ▸ k.2)
  let P : X →ₗ[ℝ] X := ∑ j : S, (b0.coord (v j)).smulRight (b0 (j : ι))
  have hP : ∀ j : S, b0.coord (v j) ∘ₗ P = 0 := by
    intro j
    ext x
    simp only [P, LinearMap.comp_apply, LinearMap.sum_apply,
      LinearMap.smulRight_apply, map_sum, map_smul, hvb, smul_zero, Finset.sum_const_zero,
      LinearMap.zero_apply]
  have hPe : ∀ y, P y = ∑ j : S, b0.coord (v j) y • b0 (j : ι) := by
    intro y; simp only [P, LinearMap.sum_apply, LinearMap.smulRight_apply]
  have hPP : P ∘ₗ P = 0 := by
    ext x
    rw [LinearMap.comp_apply, LinearMap.zero_apply, hPe (P x)]
    refine Finset.sum_eq_zero (fun j _ => ?_)
    have := congrArg (fun f => f x) (hP j)
    simp only [LinearMap.comp_apply, LinearMap.zero_apply] at this
    rw [this, zero_smul]
  let E : X ≃ₗ[ℝ] X := LinearEquiv.ofLinearMap (LinearMap.id + P) (LinearMap.id - P)
    (by rw [LinearMap.add_comp, LinearMap.id_comp, LinearMap.comp_sub, LinearMap.comp_id, hPP]
        abel)
    (by rw [LinearMap.sub_comp, LinearMap.id_comp, LinearMap.comp_add, LinearMap.comp_id, hPP]
        abel)
  let b1 := b0.map E
  refine ⟨Set.range b1, b1.reindexRange, fun i => b1.reindexRange_apply i, ?_⟩
  rintro ⟨y, k, rfl⟩
  have hfun : ∀ x, b1.reindexRange.coord ⟨b1 k, Set.mem_range_self k⟩ x =
      b0.coord k x - (if hk : k ∈ S then b0.coord (v ⟨k, hk⟩) x else 0) := by
    intro x
    rw [Module.Basis.coord_apply, Module.Basis.reindexRange_repr, Module.Basis.map_repr,
      LinearEquiv.trans_apply]
    have hE : E.symm x = x - P x := rfl
    rw [hE, map_sub, Finsupp.sub_apply, hPe]
    congr 1
    simp only [map_sum,
      map_smul, Module.Basis.repr_self, Finsupp.coe_finsetSum, Finset.sum_apply,
      Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
    by_cases hk : k ∈ S
    · rw [dif_pos hk]
      rw [Finset.sum_eq_single ⟨k, hk⟩]
      · rw [if_pos rfl]
      · intro j _ hj
        rw [if_neg]
        intro h; exact hj (Subtype.ext h)
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [dif_neg hk]
      refine Finset.sum_eq_zero (fun j _ => ?_)
      rw [if_neg]
      intro h; exact hk (h ▸ j.2)
  intro hc
  have hc' : Continuous (fun x => b0.coord k x - (if hk : k ∈ S then b0.coord (v ⟨k, hk⟩) x else 0)) := by
    have : (fun x => b1.reindexRange.coord ⟨b1 k, Set.mem_range_self k⟩ x) =
        (fun x => b0.coord k x - (if hk : k ∈ S then b0.coord (v ⟨k, hk⟩) x else 0)) :=
      funext hfun
    rw [← this]; exact hc
  by_cases hk : k ∈ S
  · simp only [dif_pos hk] at hc'
    apply hvS ⟨k, hk⟩
    have h2 : Continuous (fun x => b0.coord k x) := hk
    show Continuous (fun x => b0.coord (v ⟨k, hk⟩) x)
    have := h2.sub hc'
    convert this using 1
    funext x
    simp
  · simp only [hk, dite_false, sub_zero] at hc'
    exact hk hc'
