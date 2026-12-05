import OMAStatements.S_mo_149732

namespace OMA_Martingale149732

open Filter MeasureTheory Topology
open scoped ENNReal

private abbrev Ω := Bool × Bool

local instance : MeasurableSpace Ω := ⊤
local instance : MeasurableSingletonClass Ω := ⟨fun _ => by trivial⟩

private noncomputable def μ : Measure Ω := (1 / 4 : ℝ≥0∞) • Measure.count

private instance : IsProbabilityMeasure μ where
  measure_univ := by
    norm_num [μ, Measure.count_univ, ENat.card_eq_coe_fintype_card, Fintype.card_prod]
    exact ENNReal.inv_mul_cancel (by norm_num) (by simp)

private def proj (b : Bool) (x : Ω) : Bool := if b then x.2 else x.1

private abbrev parts (b : Bool) : MeasurableSpace Ω := MeasurableSpace.comap (proj b) ⊤

private def X (x : Ω) : ℝ := if x.1 = x.2 then 1 else -1

private lemma X_meas : Measurable X := fun _ _ => by trivial

private lemma X_lp : MemLp X 2 μ := by
  apply memLp_of_bounded (a := -1) (b := 1) _ X_meas.aestronglyMeasurable
  exact Filter.Eventually.of_forall fun x => by
    unfold X
    split <;> norm_num

private lemma X_integrable : Integrable X μ :=
  X_lp.integrable (by norm_num)

private lemma X_abs (x : Ω) : |X x| = 1 := by
  unfold X
  split <;> norm_num

private lemma parts_sup : parts false ⊔ parts true = (⊤ : MeasurableSpace Ω) := by
  apply top_unique
  intro s _
  suffices h : ∀ x : Ω, MeasurableSet[parts false ⊔ parts true] ({x} : Set Ω) by
    have hs : s = ⋃ x : s, ({(x : Ω)} : Set Ω) := by ext x; simp
    rw [hs]
    exact MeasurableSet.iUnion (fun x => h x)
  intro x
  have h₁ : MeasurableSet[parts false] ((proj false) ⁻¹' {x.1}) :=
    ⟨{x.1}, trivial, rfl⟩
  have h₂ : MeasurableSet[parts true] ((proj true) ⁻¹' {x.2}) :=
    ⟨{x.2}, trivial, rfl⟩
  have h : (proj false ⁻¹' {x.1}) ∩ (proj true ⁻¹' {x.2}) = ({x} : Set Ω) := by
    ext y
    simp [proj, Prod.ext_iff]
  rw [← h]
  exact ((le_sup_left : parts false ≤ parts false ⊔ parts true) _ h₁).inter
    ((le_sup_right : parts true ≤ parts false ⊔ parts true) _ h₂)

private lemma mass_singleton (x : Ω) : μ {x} = 1/4 := by
  simp [μ]

private lemma integral_fiber_zero (b : Bool) (t : Set Bool) :
    ∫ x in proj b ⁻¹' t, X x ∂μ = 0 := by
  classical
  let s : Set Ω := proj b ⁻¹' t
  change ∫ x, X x ∂(μ.restrict s) = 0
  rw [integral_fintype X_integrable.integrableOn]
  have h (x : Ω) : (μ.restrict s).real {x} = if x ∈ s then 1/4 else 0 := by
    by_cases hx : x ∈ s
    · rw [Measure.real, Measure.restrict_apply (measurableSet_singleton x),
        Set.singleton_inter_of_mem hx, mass_singleton, if_pos hx]
      norm_num
    · rw [Measure.real, Measure.restrict_apply (measurableSet_singleton x),
        Set.singleton_inter_of_notMem hx]
      simp [hx]
  simp only [h, smul_eq_mul, s, Set.mem_preimage, Fintype.sum_prod_type]
  cases b <;> by_cases h0 : false ∈ t <;> by_cases h1 : true ∈ t <;>
    norm_num [proj, X, Fintype.sum_bool, h0, h1]

private lemma cond_parts_zero (b : Bool) : (μ[X | parts b]) =ᵐ[μ] (fun _ => 0) := by
  symm
  apply ae_eq_condExp_of_forall_setIntegral_eq le_top X_integrable
  · intro s _ _
    simp
  · intro s hs _
    obtain ⟨t, -, rfl⟩ := hs
    simp [integral_fiber_zero b t]
  · exact stronglyMeasurable_const.aestronglyMeasurable

private lemma mean_zero : (∫ x, X x ∂μ) = 0 := by
  have h := integral_fiber_zero false Set.univ
  rw [Set.preimage_univ, Measure.restrict_univ] at h
  exact h


open OMA.S_mo_149732

private noncomputable abbrev algebras (n : ℕ) : MeasurableSpace Ω :=
  if Even n then parts false else parts true

private lemma adjacent_parts (n : ℕ) : algebras n ⊔ algebras (n+1) = ⊤ := by
  by_cases h : Even n
  · have h' : ¬ Even (n+1) := by simp [Nat.even_add_one, h]
    simp [algebras, h, h', parts_sup]
  · have h' : Even (n+1) := by simp [Nat.even_add_one, h]
    simp [algebras, h, h', sup_comm (parts true), parts_sup]

private lemma all_tail (p : ℕ) : Binf algebras p = ⊤ := by
  apply top_unique
  rw [← adjacent_parts p]
  exact sup_le (le_iSup_of_le p (le_iSup_of_le le_rfl le_rfl))
    (le_iSup_of_le (p+1) (le_iSup_of_le (by omega) le_rfl))

private lemma all_interval (q p : ℕ) (h : p < q) : B algebras q p = ⊤ := by
  apply top_unique
  rw [← adjacent_parts p]
  exact sup_le (le_iSup_of_le p (le_iSup_of_le ⟨le_rfl, h.le⟩ le_rfl))
    (le_iSup_of_le (p+1) (le_iSup_of_le ⟨by omega, by omega⟩ le_rfl))

private lemma diag_interval (q : ℕ) : B algebras q q = algebras q := by
  apply le_antisymm
  · exact iSup_le fun n => iSup_le fun h => by
      rw [le_antisymm h.2 h.1]
  · exact le_iSup_of_le q (le_iSup_of_le ⟨le_rfl, le_rfl⟩ le_rfl)

private lemma empty_interval (q p : ℕ) (h : q < p) : B algebras q p = ⊥ := by
  apply bot_unique
  exact iSup_le fun n => iSup_le fun hn => False.elim (not_le_of_gt h (hn.1.trans hn.2))

private lemma cond_algebra_zero (n : ℕ) : (μ[X | algebras n]) =ᵐ[μ] (fun _ => 0) := by
  by_cases h : Even n
  · simpa [algebras, h] using cond_parts_zero false
  · simpa [algebras, h] using cond_parts_zero true

private lemma cond_full : (μ[X | (⊤ : MeasurableSpace Ω)]) = X :=
  condExp_of_stronglyMeasurable le_rfl X_meas.stronglyMeasurable X_integrable

private lemma variance (q p : ℕ) : u μ algebras X q p = if p < q then 1 else 0 := by
  by_cases h : p < q
  · rw [if_pos h, u, all_interval q p h, cond_full]
    calc
      _ = ∫ _x, (1 : ℝ) ∂μ := by
        apply integral_congr_ae
        filter_upwards [cond_algebra_zero q] with x hx
        simp [hx, X_abs x]
      _ = 1 := by simp
  · rw [if_neg h, u]
    by_cases h' : p = q
    · subst p
      simp [diag_interval]
    · have hqp : q < p := by omega
      rw [empty_interval q p hqp, condExp_bot, mean_zero]
      calc
        _ = ∫ _x, (0 : ℝ) ∂μ := by
          apply integral_congr_ae
          filter_upwards [cond_algebra_zero q] with x hx
          simp [hx]
        _ = 0 := by simp

private lemma counterexample : ¬ Claim := by
  intro claim
  have h := claim Ω μ algebras X (fun _ => le_top)
    (fun _ => Set.toFinite _) (fun _ p _ => (all_tail p).symm ▸ le_top)
    (fun p => (all_tail p).symm ▸ X_meas) X_lp
    (by
      intro q p hp
      rw [variance, variance]
      congr 1
      apply propext
      omega)
    (by
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
      simp [variance, show 0 < n by omega])
  have hall : ∀ᵐ x ∂μ, ∀ n, (μ[X | algebras n]) x = 0 :=
    ae_all_iff.mpr cond_algebra_zero
  have hf : ∀ᵐ _x ∂μ, False := by
    filter_upwards [h, hall] with x hx hz
    have hzero : Tendsto (fun n => (μ[X | algebras n]) x) atTop (𝓝 0) :=
      tendsto_const_nhds.congr (fun n => (hz n).symm)
    have heq : X x = 0 := tendsto_nhds_unique hx hzero
    simpa [heq] using X_abs x
  have hμ : μ = 0 := by simpa using hf
  have hc := congrArg (fun m : Measure Ω => m Set.univ) hμ
  simp at hc

end OMA_Martingale149732

theorem OMA.solution : type_of% @OMA.S_mo_149732.main :=
  OMA_Martingale149732.counterexample
