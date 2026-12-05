import OMAStatements.S_mo_144892
import Mathlib

namespace OMA_mo_144892

open MeasureTheory OMA.S_mo_144892

private def x0 : ℝ → Bool := fun _ => true

private lemma exists_countable_support_of_isGδ {K : Set (ℝ → Bool)}
    (hK : IsGδ K) (hx0 : x0 ∈ K) :
    ∃ C : Set ℝ, C.Countable ∧ ∀ y : ℝ → Bool, (∀ a ∈ C, y a = true) → y ∈ K := by
  rw [isGδ_iff_eq_iInter_nat] at hK
  obtain ⟨U, hU_open, rfl⟩ := hK
  have hfin : ∀ n : ℕ, ∃ F : Finset ℝ, ∀ y : ℝ → Bool, (∀ a ∈ F, y a = true) → y ∈ U n := by
    intro n
    have hx_mem : x0 ∈ U n := Set.mem_iInter.mp hx0 n
    have hopen := (isOpen_pi_iff).mp (hU_open n) x0 hx_mem
    obtain ⟨I, V, hV, hsub⟩ := hopen
    refine ⟨I, fun y hy => hsub fun a ha => ?_⟩
    have hy' : y a = x0 a := by rw [hy a ha]; rfl
    rw [hy']
    exact (hV a ha).2
  choose F hF using hfin
  refine ⟨⋃ n : ℕ, (F n : Set ℝ), Set.countable_iUnion fun n => (F n).countable_toSet, ?_⟩
  intro y hy
  rw [Set.mem_iInter]
  intro n
  exact hF n y fun a ha => hy a (Set.mem_iUnion.mpr ⟨n, ha⟩)

private lemma dirac_apply_of_notMem {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    [MeasurableSpace Y] [BorelSpace Y] (y₀ : Y) {s : Set Y} (hy : y₀ ∉ s) :
    Measure.dirac y₀ s = 0 := by
  have hsub : s ⊆ {y₀}ᶜ := Set.subset_compl_singleton_iff.mpr hy
  have h0 : Measure.dirac y₀ ({y₀}ᶜ) = 0 := by
    rw [Measure.dirac_apply' y₀ isClosed_singleton.isOpen_compl.measurableSet]
    simp
  exact le_antisymm ((measure_mono hsub).trans h0.le) bot_le

private lemma dirac_regular_of_t2 {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    [MeasurableSpace Y] [BorelSpace Y] (y₀ : Y) :
    (Measure.dirac y₀).Regular := by
  refine
    { outerRegular := fun A _ r hr => ?_
      innerRegular := fun U _ r hr => ?_
      lt_top_of_isCompact := fun K _ => measure_lt_top (Measure.dirac y₀) K }
  · by_cases hy : y₀ ∈ A
    · refine ⟨Set.univ, Set.subset_univ A, isOpen_univ, ?_⟩
      have hA : Measure.dirac y₀ A = 1 := Measure.dirac_apply_of_mem hy
      rw [hA] at hr
      simpa using hr
    · refine ⟨{y₀}ᶜ, Set.subset_compl_singleton_iff.mpr hy, isClosed_singleton.isOpen_compl, ?_⟩
      have h0 : Measure.dirac y₀ ({y₀}ᶜ) = 0 :=
        dirac_apply_of_notMem y₀ (by simp)
      have hA : Measure.dirac y₀ A = 0 := dirac_apply_of_notMem y₀ hy
      rw [hA] at hr
      rw [h0]; exact hr
  · by_cases hy : y₀ ∈ U
    · refine ⟨{y₀}, Set.singleton_subset_iff.mpr hy, isCompact_singleton, ?_⟩
      have hU1 : Measure.dirac y₀ U = 1 := Measure.dirac_apply_of_mem hy
      have hK1 : Measure.dirac y₀ {y₀} = 1 := Measure.dirac_apply_of_mem rfl
      rw [hU1] at hr
      rw [hK1]; exact hr
    · have hU0 : Measure.dirac y₀ U = 0 := dirac_apply_of_notMem y₀ hy
      rw [hU0] at hr
      exact absurd hr (not_lt_of_ge bot_le)

private lemma dirac_bool_unifRegular : UnifRegular (Measure.dirac true : Measure Bool) := by
  refine ⟨Set.univ, Set.to_countable _, fun K _ => ⟨Set.toFinite K |>.isCompact, (isOpen_discrete K).isGδ⟩, ?_⟩
  intro U _
  apply le_antisymm
  · exact le_iSup₂_of_le U (Set.mem_univ U) (le_iSup_of_le Set.Subset.rfl le_rfl)
  · refine iSup₂_le fun K _ => iSup_le fun hKU => measure_mono hKU

end OMA_mo_144892

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_144892.main) := by
  intro hmain
  open MeasureTheory OMA.S_mo_144892 OMA_mo_144892 in
  letI mPi : MeasurableSpace (ℝ → Bool) := borel (ℝ → Bool)
  haveI : BorelSpace (ℝ → Bool) := ⟨rfl⟩
  let μ : ℝ → Measure Bool := fun _ => Measure.dirac true
  let ν : Measure (ℝ → Bool) := Measure.dirac x0
  have hμ : ∀ a : ℝ, IsProbabilityMeasure (μ a) ∧ (μ a).Regular ∧ UnifRegular (μ a) := fun _ =>
    ⟨inferInstance, dirac_regular_of_t2 true, dirac_bool_unifRegular⟩
  have hν_prob : IsProbabilityMeasure ν := inferInstance
  have hν_reg : ν.Regular := dirac_regular_of_t2 x0
  have hν_prod : IsProductMeasure μ ν := by
    intro F B _
    by_cases hall : ∀ a ∈ F, true ∈ B a
    · have hx : x0 ∈ (F : Set ℝ).pi B := fun a ha => hall a ha
      have hlhs : ν ((F : Set ℝ).pi B) = 1 := Measure.dirac_apply_of_mem hx
      have hrhs : ∏ a ∈ F, μ a (B a) = 1 :=
        Finset.prod_eq_one fun a ha => Measure.dirac_apply_of_mem (hall a ha)
      rw [hlhs, hrhs]
    · push_neg at hall
      obtain ⟨a₀, ha₀, hna₀⟩ := hall
      have hnx : x0 ∉ (F : Set ℝ).pi B := fun hx => hna₀ (hx a₀ ha₀)
      have hlhs : ν ((F : Set ℝ).pi B) = 0 := dirac_apply_of_notMem x0 hnx
      have hzero : μ a₀ (B a₀) = 0 := dirac_apply_of_notMem true hna₀
      have hrhs : ∏ a ∈ F, μ a (B a) = 0 := Finset.prod_eq_zero ha₀ hzero
      rw [hlhs, hrhs]
  have hunif : UnifRegular ν := hmain ℝ (fun _ => Bool) μ hμ ν hν_prob hν_reg hν_prod
  obtain ⟨𝒜, h𝒜_count, h𝒜_prop, h𝒜_sup⟩ := hunif
  let 𝒜₀ : Set (Set (ℝ → Bool)) := {K ∈ 𝒜 | x0 ∈ K}
  have h𝒜₀_count : 𝒜₀.Countable := h𝒜_count.mono (fun _ h => h.1)
  have hsupp : ∀ K : 𝒜₀, ∃ C : Set ℝ, C.Countable ∧ ∀ y : ℝ → Bool, (∀ a ∈ C, y a = true) → y ∈ K.val :=
    fun K => exists_countable_support_of_isGδ (h𝒜_prop K.val K.2.1).2 K.2.2
  choose C hC_count hC_mem using hsupp
  let Call : Set ℝ := ⋃ K : 𝒜₀, C K
  haveI : Countable 𝒜₀ := h𝒜₀_count.to_subtype
  have hCall_count : Call.Countable := Set.countable_iUnion fun K => hC_count K
  have hex_a0 : ∃ a₀ : ℝ, a₀ ∉ Call := by
    by_contra hall
    push_neg at hall
    have huniv : (Set.univ : Set ℝ) ⊆ Call := fun a _ => hall a
    have hcount_real : (Set.univ : Set ℝ).Countable := hCall_count.mono huniv
    exact Cardinal.not_countable_real hcount_real
  obtain ⟨a₀, ha₀⟩ := hex_a0
  let U : Set (ℝ → Bool) := {y | y a₀ = true}
  have hU_open : IsOpen U := by
    change IsOpen ((fun y : ℝ → Bool => y a₀) ⁻¹' {true})
    exact (isOpen_discrete _).preimage (continuous_apply a₀)
  have hνU : ν U = 1 := Measure.dirac_apply_of_mem rfl
  have hsup := h𝒜_sup U hU_open
  rw [hνU] at hsup
  -- There must exist K ∈ 𝒜 with K ⊆ U and ν K ≠ 0
  have hexK : ∃ K ∈ 𝒜, K ⊆ U ∧ x0 ∈ K := by
    by_contra hnone
    push_neg at hnone
    have hle : (⨆ K ∈ 𝒜, ⨆ (_ : K ⊆ U), ν K) ≤ 0 := by
      refine iSup₂_le fun K hK => iSup_le fun hKU => ?_
      have hnx : x0 ∉ K := hnone K hK hKU
      rw [dirac_apply_of_notMem x0 hnx]
    rw [← hsup] at hle
    exact absurd hle (by simp)
  obtain ⟨K, hK_mem, hKU, hx0K⟩ := hexK
  let K' : 𝒜₀ := ⟨K, hK_mem, hx0K⟩
  let y₀ : ℝ → Bool := Function.update x0 a₀ false
  have hy₀_K : y₀ ∈ K := by
    refine hC_mem K' y₀ fun a ha => ?_
    have hne : a ≠ a₀ := fun heq => ha₀ (Set.mem_iUnion.mpr ⟨K', heq ▸ ha⟩)
    simp [y₀, Function.update_of_ne hne, x0]
  have hy₀_U : y₀ ∈ U := hKU hy₀_K
  change y₀ a₀ = true at hy₀_U
  simp [y₀] at hy₀_U
