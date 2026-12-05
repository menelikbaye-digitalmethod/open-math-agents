import OMAStatements.S_mo_393752

open OMA.S_mo_393752 Filter Set
open scoped Topology

namespace OMA.Mo393752

theorem noBP (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [Nontrivial E] : ∃ s : Set E, ¬ BaireMeasurableSet s := by
  classical
  obtain ⟨v,hv⟩ := exists_ne (0:E)
  let F : ℚ →+ E := {
    toFun := fun q => (q:ℝ) • v
    map_zero' := by simp
    map_add' := fun q r => by simp [add_smul] }
  have hf : Function.Injective F := by
    intro a b he
    change (a:ℝ) • v = (b:ℝ) • v at he
    have hz : ((a:ℝ)-b) • v = 0 := by rw [sub_smul, he, sub_self]
    exact_mod_cast sub_eq_zero.mp ((smul_eq_zero.mp hz).resolve_right hv)
  let K := F.range
  let π := QuotientAddGroup.mk' K
  let s := {x : E | x = (π x).out}
  refine ⟨s, ?_⟩
  intro hs
  obtain ⟨U,ho,hU⟩ := hs.residualEq_isOpen
  have same (x : E) (q : ℚ) : π (x+F q) = π x := by
    rw [map_add, show π (F q) = 0 from (QuotientAddGroup.eq_zero_iff _).2 ⟨q,rfl⟩, add_zero]
  have residual_all (q : ℚ) : ∀ᵇ x : E, x+F q ∈ s ↔ x+F q ∈ U :=
    (tendsto_residual_of_isOpenMap (continuous_id.add continuous_const) (isOpenMap_add_right (F q)))
      (eventuallyEq_set.mp hU)
  obtain ⟨x,hx⟩ := (dense_of_mem_residual (eventually_countable_forall.mpr residual_all)).nonempty
  have out_eq : π (π x).out = π x := Quotient.out_eq' _
  have memK : (π x).out - x ∈ K := by
    apply (QuotientAddGroup.eq_zero_iff _).mp
    change π ((π x).out-x) = 0
    rw [map_sub, out_eq, sub_self]
  obtain ⟨q,hq⟩ := memK
  have hq' : x + F q = (π x).out := by rw [hq]; abel
  have eq : (fun r : ℚ => x + F r) ⁻¹' U = {q} := by
    ext r
    change (x+F r ∈ U) ↔ r=q
    rw [← hx]
    change (x+F r = (π (x+F r)).out) ↔ _
    rw [same, ← hq', add_right_inj, hf.eq_iff]
  have cont : Continuous (fun r : ℚ => x+F r) := by change Continuous (fun r : ℚ => x+(r:ℝ) • v); fun_prop
  exact not_isOpen_singleton q (eq ▸ ho.preimage cont)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem perturb (hH : ¬FiniteDimensional ℂ H) (a : H →L[ℂ] H) (I : Finset H) (n : ℕ) :
    ∃ b : H →L[ℂ] H, (∀ v ∈ I, b v = a v) ∧ (n:ℝ) < ‖b‖ := by
  classical
  let K := Submodule.span ℂ (I : Set H)
  haveI : FiniteDimensional ℂ K := FiniteDimensional.span_of_finite ℂ I.finite_toSet
  let p := ContinuousLinearMap.id ℂ H - K.starProjection
  have hp : p ≠ 0 := by
    intro h
    apply hH
    apply FiniteDimensional.of_surjective K.subtype
    intro x
    have eq := DFunLike.congr_fun h x
    change x - K.starProjection x = 0 at eq
    exact ⟨⟨x, (Submodule.starProjection_eq_self_iff.mp (sub_eq_zero.mp eq).symm)⟩, rfl⟩
  let t := ((n:ℝ) + ‖a‖ + 1) / ‖p‖
  have ht : 0 ≤ t := by dsimp [t]; positivity
  refine ⟨a + t • p, ?_, ?_⟩
  · intro v hv
    have hm : v ∈ K := Submodule.subset_span hv
    simp [p, Submodule.starProjection_eq_self_iff.mpr hm]
  · have hbound := norm_sub_le (a+t • p) a
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht] at hbound
    have he : t * ‖p‖ = n + ‖a‖ + 1 := div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hp)
    linarith

theorem strongBP (hH : ¬FiniteDimensional ℂ H) (s : Set (H →L[ℂ] H)) :
    @BaireMeasurableSet _ (strong H) s := by
  classical
  let Op := H →L[ℂ] H
  let large (n : ℕ) := {a : Op | (n:ℝ) < ‖a‖}
  have hlarge (n : ℕ) : large n = ⋃ v : H, {a : Op | (n:ℝ)*‖v‖ < ‖a v‖} := by
    ext a
    simp only [large, mem_iUnion, mem_setOf_eq]
    constructor
    · intro h
      by_contra! he
      exact (not_le.mpr h) (a.opNorm_le_bound (by positivity) he)
    · rintro ⟨v,hv⟩
      by_contra! he
      exact (not_le.mpr hv) ((a.le_opNorm _).trans (mul_le_mul_of_nonneg_right he (norm_nonneg _)))
  letI : TopologicalSpace Op := strong H
  have hstd (n : ℕ) : large n ∈ residual Op := by
    apply residual_of_dense_open
    · rw [hlarge]
      apply isOpen_iUnion
      intro v
      exact (isOpen_lt continuous_const (continuous_apply v).norm).preimage
        (continuous_induced_dom : Continuous (fun a : Op => fun v : H => a v))
    · apply dense_iff_inter_open.mpr
      intro U hU hne
      obtain ⟨a,ha⟩ := hne
      obtain ⟨V,hV,rfl⟩ := isOpen_induced_iff.mp hU
      obtain ⟨I,u,hu,hsub⟩ := isOpen_pi_iff.mp hV _ ha
      obtain ⟨b,hb,hbn⟩ := perturb hH a I n
      exact ⟨b, hsub (fun v hv => by change b v ∈ u v; rw [hb v hv]; exact (hu v hv).2), hbn⟩
  apply BaireMeasurableSet.of_mem_residual
  have he : ∀ᵇ a : Op, ∀ n : ℕ, a ∈ large n := eventually_countable_forall.mpr hstd
  filter_upwards [he] with a ha
  obtain ⟨n,hn⟩ := exists_nat_gt ‖a‖
  exact (not_lt_of_ge hn.le (ha n)).elim

end OMA.Mo393752

theorem OMA.solution : type_of% @OMA.S_mo_393752.main := by
  intro H _ _ _ _ hH he
  haveI : Nontrivial H := not_subsingleton_iff_nontrivial.mp (fun hs => hH inferInstance)
  obtain ⟨s,hs⟩ := OMA.Mo393752.noBP (H →L[ℂ] H)
  have hm : s ∈ {t | @BaireMeasurableSet (H →L[ℂ] H) (strong H) t} := OMA.Mo393752.strongBP hH s
  rw [he] at hm
  exact hs hm
