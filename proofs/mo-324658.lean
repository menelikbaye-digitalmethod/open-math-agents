import OMAStatements.S_mo_324658

/-!
# The Eilenberg inequality

The covering argument adapts the repository proof of mse-870912, credited to @Dugongue.
It follows Esmayli and Hajłasz, *The coarea inequality*, arXiv:2006.00419.
The final step converts Mathlib's diameter costs to normalized Hausdorff measures.
-/

open scoped ENNReal NNReal MeasureTheory
open MeasureTheory Metric Set Filter Topology

namespace OMA.Coarea324658

open scoped Classical
open OMA.S_mo_324658

/-! ### Part 1: Basic properties of `upperIntegral`, `hContent`, and `wInt` -/

lemma enn_inv_two_mul_two : (2⁻¹ : ℝ≥0∞) * 2 = 1 :=
  ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

lemma enn_two_mul_inv_two : (2 : ℝ≥0∞) * 2⁻¹ = 1 :=
  ENNReal.mul_inv_cancel (by norm_num) (by norm_num)

lemma enn_one_sub_inv_two : (1 : ℝ≥0∞) - 2⁻¹ = 2⁻¹ := by
  have h1 : (2⁻¹ : ℝ≥0∞) = ((2⁻¹ : ℝ≥0) : ℝ≥0∞) := by
    rw [ENNReal.coe_inv (by norm_num)]; simp
  rw [h1, ← ENNReal.coe_one, ← ENNReal.coe_sub]
  congr 1; ext; push_cast; norm_num

lemma enn_tsum_inv_two_succ : (∑' n : ℕ, (2⁻¹ : ℝ≥0∞) ^ (n + 1)) = 1 := by
  simp_rw [pow_succ']
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric, enn_one_sub_inv_two, inv_inv, enn_inv_two_mul_two]

lemma ediam_closedBall_le {X : Type*} [MetricSpace X] (x : X) {r : ℝ} (_hr : 0 ≤ r) :
    ediam (closedBall x r) ≤ 2 * ENNReal.ofReal r := by
  refine ediam_le fun y hy z hz => ?_
  rw [mem_closedBall, dist_edist] at hy hz
  have hy' : edist y x ≤ ENNReal.ofReal r := by
    rw [← ENNReal.ofReal_toReal (edist_ne_top y x)]
    exact ENNReal.ofReal_le_ofReal hy
  have hz' : edist x z ≤ ENNReal.ofReal r := by
    rw [edist_comm, ← ENNReal.ofReal_toReal (edist_ne_top z x)]
    exact ENNReal.ofReal_le_ofReal hz
  calc edist y z ≤ edist y x + edist x z := edist_triangle y x z
    _ ≤ ENNReal.ofReal r + ENNReal.ofReal r := add_le_add hy' hz'
    _ = 2 * ENNReal.ofReal r := (two_mul _).symm

lemma enn_tsum_split_finset {α : Type*} (S : Finset α) (f : α → ℝ≥0∞) :
    (∑' a, f a) = (∑ a ∈ S, f a) + ∑' a : {x : α // x ∉ S}, f a.1 := by
  have h1 : (∑' a, f a) = (∑' a, if a ∈ S then f a else 0) + (∑' a, if a ∉ S then f a else 0) := by
    rw [← ENNReal.tsum_add]
    exact tsum_congr fun a => by by_cases h : a ∈ S <;> simp [h]
  rw [h1]; congr 1
  · rw [tsum_eq_sum (s := S) (fun a ha => if_neg ha)]
    exact Finset.sum_congr rfl fun a ha => if_pos ha
  · change (∑' a, if a ∉ S then f a else 0) = ∑' a : ↑((S : Set α)ᶜ), f a.1
    rw [tsum_subtype (s := (S : Set α)ᶜ) f]
    exact tsum_congr fun a => by by_cases h : a ∈ S <;> simp [Set.indicator, h]

lemma enn_tsum_sum {α β : Type*} (f : α ⊕ β → ℝ≥0∞) :
    (∑' x : α ⊕ β, f x) = (∑' a : α, f (Sum.inl a)) + (∑' b : β, f (Sum.inr b)) := by
  have h1 : (∑' x : α ⊕ β, f x) =
      (∑' x : α ⊕ β, match x with | Sum.inl a => f (Sum.inl a) | Sum.inr _ => 0) +
      (∑' x : α ⊕ β, match x with | Sum.inl _ => 0 | Sum.inr b => f (Sum.inr b)) := by
    rw [← ENNReal.tsum_add]
    exact tsum_congr fun x => by cases x <;> simp
  rw [h1]; congr 1
  · have hL : (∑' x : α ⊕ β, match x with | Sum.inl a => f (Sum.inl a) | Sum.inr _ => 0) =
        ∑' x : ↑(Set.range Sum.inl), f x.1 := by
      rw [tsum_subtype (s := Set.range Sum.inl) f]
      exact tsum_congr fun x => by cases x <;> simp [Set.indicator]
    rw [hL]
    exact (Equiv.tsum_eq (Equiv.ofInjective Sum.inl Sum.inl_injective) (fun x : Set.range Sum.inl => f x.1)).symm
  · have hR : (∑' x : α ⊕ β, match x with | Sum.inl _ => 0 | Sum.inr b => f (Sum.inr b)) =
        ∑' x : ↑(Set.range Sum.inr), f x.1 := by
      rw [tsum_subtype (s := Set.range Sum.inr) f]
      exact tsum_congr fun x => by cases x <;> simp [Set.indicator]
    rw [hR]
    exact (Equiv.tsum_eq (Equiv.ofInjective Sum.inr Sum.inr_injective) (fun x : Set.range Sum.inr => f x.1)).symm

lemma upperIntegral_le_lintegral {Y : Type*} [MeasurableSpace Y]
    {μ : Measure Y} {g h : Y → ℝ≥0∞} (hm : Measurable h) (hle : g ≤ h) :
    upperIntegral μ g ≤ ∫⁻ y, h y ∂μ :=
  iInf₂_le_of_le h hm (iInf_le _ hle)

lemma upperIntegral_mono {Y : Type*} [MeasurableSpace Y]
    {μ : Measure Y} {g₁ g₂ : Y → ℝ≥0∞} (h : g₁ ≤ g₂) :
    upperIntegral μ g₁ ≤ upperIntegral μ g₂ :=
  le_iInf fun _φ => le_iInf fun hφ => le_iInf fun hle =>
    upperIntegral_le_lintegral hφ (h.trans hle)

lemma upperIntegral_iSup_mono {Y : Type*} [MeasurableSpace Y]
    (μ : Measure Y) (f : ℕ → Y → ℝ≥0∞) (hmono : Monotone f) :
    upperIntegral μ (fun y => ⨆ n, f n y) ≤ ⨆ n, upperIntegral μ (f n) := by
  set M := ⨆ n, upperIntegral μ (f n)
  by_cases hM : M = ⊤
  · rw [hM]; exact le_top
  have hfin : ∀ n, upperIntegral μ (f n) ≠ ⊤ := fun n h =>
    hM (top_unique (h ▸ le_iSup (fun k => upperIntegral μ (f k)) n))
  have hex : ∀ n : ℕ, ∃ φ : Y → ℝ≥0∞, Measurable φ ∧ f n ≤ φ ∧
      ∫⁻ y, φ y ∂μ ≤ upperIntegral μ (f n) + (2⁻¹ : ℝ≥0∞) ^ (n + 1) := by
    intro n
    have hpos : (0 : ℝ≥0∞) < (2⁻¹ : ℝ≥0∞) ^ (n + 1) := ENNReal.pow_pos (by simp) _
    have hlt : upperIntegral μ (f n) < upperIntegral μ (f n) + (2⁻¹ : ℝ≥0∞) ^ (n + 1) :=
      ENNReal.lt_add_right (hfin n) hpos.ne'
    simp only [upperIntegral, iInf_lt_iff] at hlt
    rcases hlt with ⟨φ, hφ, hle, hI⟩
    exact ⟨φ, hφ, hle, hI.le⟩
  choose φ hφm hφle hφI using hex
  let ψ : Y → ℝ≥0∞ := fun y => liminf (fun n => φ n y) atTop
  have hψm : Measurable ψ := Measurable.liminf hφm
  have hleψ : (fun y => ⨆ n, f n y) ≤ ψ := by
    intro y
    refine iSup_le fun k => ?_
    refine le_liminf_of_le (by isBoundedDefault) ?_
    filter_upwards [eventually_ge_atTop k] with n hn
    exact le_trans (hmono hn y) (hφle n y)
  refine (upperIntegral_le_lintegral hψm hleψ).trans ?_
  refine (lintegral_liminf_le hφm).trans ?_
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  have h0 : Tendsto (fun n : ℕ => (2⁻¹ : ℝ≥0∞) ^ (n + 1)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => (2⁻¹ : ℝ≥0∞) ^ n) atTop (𝓝 0) :=
      ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
    exact h1.comp (tendsto_add_atTop_nat 1)
  have hev : ∀ᶠ n in atTop, (2⁻¹ : ℝ≥0∞) ^ (n + 1) ≤ (ε : ℝ≥0∞) :=
    h0.eventually (ge_mem_nhds (by exact_mod_cast hε))
  refine liminf_le_of_le (by isBoundedDefault) fun b hb => ?_
  obtain ⟨n, hn1, hn2⟩ := (hb.and hev).exists
  calc b ≤ ∫⁻ y, φ n y ∂μ := hn1
    _ ≤ upperIntegral μ (f n) + (2⁻¹ : ℝ≥0∞) ^ (n + 1) := hφI n
    _ ≤ M + ε := add_le_add (le_iSup (fun k => upperIntegral μ (f k)) n) hn2

noncomputable def hContent {X : Type*} [MetricSpace X] (δ : ℝ≥0∞) (d : ℝ) (s : Set X) : ℝ≥0∞ :=
  ⨅ (t : ℕ → Set X) (_ : s ⊆ ⋃ n, t n) (_ : ∀ n, ediam (t n) ≤ δ),
    ∑' n, ⨆ _ : (t n).Nonempty, ediam (t n) ^ d

lemma hausdorffMeasure_eq_iSup_hContent {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (d : ℝ) (s : Set X) :
    μH[d] s = ⨆ (r : ℝ≥0∞) (_ : 0 < r), hContent r d s :=
  Measure.hausdorffMeasure_apply d s

lemma hContent_anti {X : Type*} [MetricSpace X] {δ₁ δ₂ : ℝ≥0∞} (h : δ₁ ≤ δ₂) (d : ℝ) (s : Set X) :
    hContent δ₂ d s ≤ hContent δ₁ d s :=
  le_iInf fun t => le_iInf fun hsub => le_iInf fun hdiam =>
    iInf₂_le_of_le t hsub (iInf_le _ (fun n => (hdiam n).trans h))

lemma hContent_mono {X : Type*} [MetricSpace X] (δ : ℝ≥0∞) (d : ℝ) {s₁ s₂ : Set X} (h : s₁ ⊆ s₂) :
    hContent δ d s₁ ≤ hContent δ d s₂ :=
  le_iInf fun t => le_iInf fun hsub => le_iInf fun hdiam =>
    iInf₂_le_of_le t (h.trans hsub) (iInf_le _ hdiam)

lemma hContent_le_hausdorffMeasure {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {δ : ℝ≥0∞} (hδ : 0 < δ) (d : ℝ) (s : Set X) : hContent δ d s ≤ μH[d] s := by
  rw [hausdorffMeasure_eq_iSup_hContent]
  exact le_iSup₂ (f := fun r (_ : 0 < r) => hContent r d s) δ hδ

lemma hausdorffMeasure_eq_iSup_nat {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (d : ℝ) (s : Set X) :
    μH[d] s = ⨆ n : ℕ, hContent ((n + 1 : ℝ≥0∞)⁻¹) d s := by
  apply le_antisymm
  · rw [hausdorffMeasure_eq_iSup_hContent]
    refine iSup₂_le fun r hr => ?_
    obtain ⟨n, hn⟩ := ENNReal.exists_inv_nat_lt hr.ne'
    have hle : ((n + 1 : ℝ≥0∞)⁻¹) ≤ r := by
      refine le_trans ?_ hn.le
      gcongr
      norm_cast
      omega
    exact (hContent_anti hle d s).trans (le_iSup (fun k : ℕ => hContent ((k + 1 : ℝ≥0∞)⁻¹) d s) n)
  · refine iSup_le fun n => hContent_le_hausdorffMeasure ?_ d s
    exact ENNReal.inv_pos.mpr (by exact_mod_cast ENNReal.natCast_ne_top (n + 1))

lemma hContent_le_tsum_countable {X : Type*} [MetricSpace X] {ι : Type*} [Countable ι]
    (δ : ℝ≥0∞) (d : ℝ) {s : Set X} (t : ι → Set X) (hsub : s ⊆ ⋃ i, t i)
    (hdiam : ∀ i, ediam (t i) ≤ δ) :
    hContent δ d s ≤ ∑' i, ⨆ _ : (t i).Nonempty, ediam (t i) ^ d := by
  let _ : Encodable ι := Encodable.ofCountable ι
  let u : ℕ → Set X := fun n => ⋃ i ∈ Encodable.decode₂ ι n, t i
  have hu_sub : s ⊆ ⋃ n, u n := by
    refine hsub.trans ?_
    intro x hx
    rcases mem_iUnion.mp hx with ⟨i, hi⟩
    refine mem_iUnion.mpr ⟨Encodable.encode i, ?_⟩
    exact mem_iUnion₂.mpr ⟨i, Encodable.decode₂_encode i, hi⟩
  have hu_diam : ∀ n, ediam (u n) ≤ δ := by
    intro n
    cases h : Encodable.decode₂ ι n with
    | none => simp [u, h]
    | some i => simp [u, h, hdiam i]
  refine (iInf₂_le_of_le u hu_sub (iInf_le _ hu_diam)).trans ?_
  have hsum : (∑' n : ℕ, ⨆ _ : (u n).Nonempty, ediam (u n) ^ d) =
      ∑' i : ι, ⨆ _ : (t i).Nonempty, ediam (t i) ^ d :=
    tsum_iUnion_decode₂ (fun A : Set X => ⨆ _ : A.Nonempty, ediam A ^ d) (by simp) t
  exact hsum.le

noncomputable def wIntδ {Y : Type*} [MetricSpace Y] (δ : ℝ≥0∞) (d : ℝ) (g : Y → ℝ≥0∞) : ℝ≥0∞ :=
  ⨅ (a : ℕ → ℝ≥0∞) (A : ℕ → Set Y)
    (_ : ∀ y, g y ≤ ∑' i, (A i).indicator (fun _ => a i) y)
    (_ : ∀ i, ediam (A i) ≤ δ),
    ∑' i, a i * (⨆ _ : (A i).Nonempty, ediam (A i) ^ d)

noncomputable def wInt {Y : Type*} [MetricSpace Y] (d : ℝ) (g : Y → ℝ≥0∞) : ℝ≥0∞ :=
  ⨆ (δ : ℝ≥0∞) (_ : 0 < δ), wIntδ δ d g

lemma wIntδ_anti {Y : Type*} [MetricSpace Y] {δ₁ δ₂ : ℝ≥0∞} (h : δ₁ ≤ δ₂) (d : ℝ)
    (g : Y → ℝ≥0∞) : wIntδ δ₂ d g ≤ wIntδ δ₁ d g :=
  le_iInf fun a => le_iInf fun A => le_iInf fun hcov => le_iInf fun hdiam =>
    iInf₂_le_of_le a A (iInf₂_le_of_le hcov (fun i => (hdiam i).trans h) le_rfl)

lemma wIntδ_mono_fun {Y : Type*} [MetricSpace Y] (δ : ℝ≥0∞) (d : ℝ) {g₁ g₂ : Y → ℝ≥0∞}
    (h : g₁ ≤ g₂) : wIntδ δ d g₁ ≤ wIntδ δ d g₂ :=
  le_iInf fun a => le_iInf fun A => le_iInf fun hcov => le_iInf fun hdiam =>
    iInf₂_le_of_le a A (iInf₂_le_of_le (fun y => (h y).trans (hcov y)) hdiam le_rfl)

lemma wInt_mono_fun {Y : Type*} [MetricSpace Y] (d : ℝ) {g₁ g₂ : Y → ℝ≥0∞}
    (h : g₁ ≤ g₂) : wInt d g₁ ≤ wInt d g₂ :=
  iSup₂_mono fun δ _ => wIntδ_mono_fun δ d h

lemma wIntδ_le_wInt {Y : Type*} [MetricSpace Y] {δ : ℝ≥0∞} (hδ : 0 < δ) (d : ℝ) (g : Y → ℝ≥0∞) :
    wIntδ δ d g ≤ wInt d g :=
  le_iSup₂ (f := fun r (_ : 0 < r) => wIntδ r d g) δ hδ

lemma wIntδ_const_mul {Y : Type*} [MetricSpace Y] (δ : ℝ≥0∞) (d : ℝ) (t : ℝ≥0∞)
    (ht0 : t ≠ 0) (htT : t ≠ ⊤) (g : Y → ℝ≥0∞) :
    t * wIntδ δ d g ≤ wIntδ δ d (fun y => t * g y) := by
  refine le_iInf fun a => le_iInf fun A => le_iInf fun hcov => le_iInf fun hdiam => ?_
  have hcov' : ∀ y, g y ≤ ∑' i, (A i).indicator (fun _ => a i / t) y := by
    intro y
    rw [← ENNReal.mul_le_mul_iff_right ht0 htT]
    refine (hcov y).trans ?_
    rw [← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun i => ?_
    by_cases hy : y ∈ A i
    · simp only [Set.indicator_of_mem hy]
      rw [ENNReal.mul_div_cancel ht0 htT]
    · simp [hy]
  calc t * wIntδ δ d g
      ≤ t * ∑' i, (a i / t) * (⨆ _ : (A i).Nonempty, ediam (A i) ^ d) := by
        gcongr
        exact iInf₂_le_of_le (fun i => a i / t) A (iInf₂_le_of_le hcov' hdiam le_rfl)
    _ = ∑' i, t * ((a i / t) * (⨆ _ : (A i).Nonempty, ediam (A i) ^ d)) := by
        rw [ENNReal.tsum_mul_left]
    _ = ∑' i, a i * (⨆ _ : (A i).Nonempty, ediam (A i) ^ d) := by
        congr 1; ext i; rw [← mul_assoc, ENNReal.mul_div_cancel ht0 htT]

/-! ### Part 2: General 5r Vitali Covering Lemma -/

def fiveFold {X : Type*} [MetricSpace X] (ℱ : Set (Set X)) (F' : Set X) : Set X :=
  ⋃ F ∈ {F ∈ ℱ | (F ∩ F').Nonempty ∧ ediam F ≤ 2 * ediam F'}, F

lemma ediam_fiveFold_le {X : Type*} [MetricSpace X] (ℱ : Set (Set X)) (F' : Set X) :
    ediam (fiveFold ℱ F') ≤ 5 * ediam F' := by
  refine ediam_le fun x hx y hy => ?_
  rcases mem_iUnion₂.mp hx with ⟨F₁, ⟨_, ⟨z₁, hz₁F₁, hz₁F'⟩, hd₁⟩, hxF₁⟩
  rcases mem_iUnion₂.mp hy with ⟨F₂, ⟨_, ⟨z₂, hz₂F₂, hz₂F'⟩, hd₂⟩, hyF₂⟩
  calc edist x y
      ≤ edist x z₁ + edist z₁ y := edist_triangle x z₁ y
    _ ≤ edist x z₁ + (edist z₁ z₂ + edist z₂ y) := by gcongr; exact edist_triangle z₁ z₂ y
    _ ≤ ediam F₁ + (ediam F' + ediam F₂) :=
        add_le_add (edist_le_ediam_of_mem hxF₁ hz₁F₁)
          (add_le_add (edist_le_ediam_of_mem hz₁F' hz₂F') (edist_le_ediam_of_mem hz₂F₂ hyF₂))
    _ ≤ 2 * ediam F' + (ediam F' + 2 * ediam F') := by gcongr
    _ = 5 * ediam F' := by ring

lemma exists_maximal_pairwiseDisjoint {X : Type*} (𝒜 : Set (Set X)) :
    ∃ 𝒢 ⊆ 𝒜, 𝒢.PairwiseDisjoint id ∧
      ∀ F ∈ 𝒜, ∃ F' ∈ 𝒢, ¬ Disjoint F F' ∨ F = F' := by
  let S : Set (Set (Set X)) := {𝒢 | 𝒢 ⊆ 𝒜 ∧ 𝒢.PairwiseDisjoint id}
  have hchain : ∀ c ⊆ S, IsChain (· ⊆ ·) c → ∃ ub ∈ S, ∀ s ∈ c, s ⊆ ub := by
    intro c hc hch
    refine ⟨⋃₀ c, ⟨?_, ?_⟩, fun s hs => subset_sUnion_of_mem hs⟩
    · exact sUnion_subset fun s hs => (hc hs).1
    · intro A hA B hB hne
      rcases mem_sUnion.mp hA with ⟨s₁, hs₁, hAs₁⟩
      rcases mem_sUnion.mp hB with ⟨s₂, hs₂, hBs₂⟩
      rcases hch.total hs₁ hs₂ with h12 | h21
      · exact (hc hs₂).2 (h12 hAs₁) hBs₂ hne
      · exact (hc hs₁).2 hAs₁ (h21 hBs₂) hne
  obtain ⟨𝒢, h𝒢S, hmax⟩ := zorn_subset S hchain
  refine ⟨𝒢, h𝒢S.1, h𝒢S.2, fun F hF => ?_⟩
  by_contra hnone
  push Not at hnone
  have hins : insert F 𝒢 ∈ S := by
    refine ⟨insert_subset hF h𝒢S.1, ?_⟩
    intro A hA B hB hne
    rcases mem_insert_iff.mp hA with rfl | hA' <;> rcases mem_insert_iff.mp hB with rfl | hB'
    · exact absurd rfl hne
    · exact (hnone B hB').1
    · exact (hnone A hA').1.symm
    · exact h𝒢S.2 hA' hB' hne
  have hF𝒢 : F ∈ 𝒢 := hmax hins (subset_insert F 𝒢) (mem_insert F 𝒢)
  exact (hnone F hF𝒢).2 rfl

lemma vitali_5r {X : Type*} [MetricSpace X] (ℱ : Set (Set X)) (R : ℝ≥0)
    (hR : ∀ F ∈ ℱ, ediam F ≤ (R : ℝ≥0∞)) :
    ∃ ℱ' ⊆ ℱ, ℱ'.PairwiseDisjoint id ∧
      ∀ F ∈ ℱ, F.Nonempty → ∃ F' ∈ ℱ', (F ∩ F').Nonempty ∧ ediam F ≤ 2 * ediam F' := by
  by_cases hR0 : R = 0
  · refine ⟨{F ∈ ℱ | F.Nonempty}, fun F hF => hF.1, ?_, fun F hF hne =>
      ⟨F, ⟨hF, hne⟩, by simp [hne], le_mul_of_one_le_left zero_le (by norm_num)⟩⟩
    intro A hA B hB hne
    change Disjoint A B
    rw [Set.disjoint_left]
    intro x hxA hxB
    have hdA : ediam A = 0 := nonpos_iff_eq_zero.mp (by simpa [hR0] using hR A hA.1)
    have hdB : ediam B = 0 := nonpos_iff_eq_zero.mp (by simpa [hR0] using hR B hB.1)
    have hAs : A = {x} := (ediam_eq_zero_iff.mp hdA).eq_singleton_of_mem hxA
    have hBs : B = {x} := (ediam_eq_zero_iff.mp hdB).eq_singleton_of_mem hxB
    exact hne (hAs.trans hBs.symm)
  have hRpos : (0 : ℝ≥0∞) < (R : ℝ≥0∞) := by exact_mod_cast pos_iff_ne_zero.mpr hR0
  let L : ℕ → Set (Set X) := fun j =>
    {F ∈ ℱ | (R : ℝ≥0∞) / 2 ^ (j + 1) < ediam F ∧ ediam F ≤ (R : ℝ≥0∞) / 2 ^ j}
  -- Strong recursion to build G j ⊆ L j
  let step : ∀ j : ℕ, (∀ k < j, Set (Set X)) → Set (Set X) := fun j prev =>
    (exists_maximal_pairwiseDisjoint
      {F ∈ L j | ∀ k (hk : k < j), ∀ F' ∈ prev k hk, Disjoint F F'}).choose
  let G : ℕ → Set (Set X) := Nat.strongRec step
  have hG_def : ∀ j, G j = step j (fun k _ => G k) := fun j => Nat.strongRec_eq step j
  have hG_spec : ∀ j, G j ⊆ {F ∈ L j | ∀ k < j, ∀ F' ∈ G k, Disjoint F F'} ∧
      (G j).PairwiseDisjoint id ∧
      ∀ F ∈ {F ∈ L j | ∀ k < j, ∀ F' ∈ G k, Disjoint F F'},
        ∃ F' ∈ G j, ¬ Disjoint F F' ∨ F = F' := by
    intro j
    rw [hG_def j]
    exact (exists_maximal_pairwiseDisjoint
      {F ∈ L j | ∀ k (_ : k < j), ∀ F' ∈ G k, Disjoint F F'}).choose_spec
  let G₀ : Set (Set X) := {F ∈ ℱ | F.Nonempty ∧ ediam F = 0 ∧ ∀ j, ∀ F' ∈ G j, Disjoint F F'}
  let ℱ' : Set (Set X) := G₀ ∪ ⋃ j, G j
  refine ⟨ℱ', ?_, ?_, ?_⟩
  · refine union_subset (fun F hF => hF.1) (iUnion_subset fun j F hF => ((hG_spec j).1 hF).1.1)
  · intro A hA B hB hne
    rcases hA with hA0 | hAU <;> rcases hB with hB0 | hBU
    · change Disjoint A B
      rw [Set.disjoint_left]
      intro x hxA hxB
      exact hne (((ediam_eq_zero_iff.mp hA0.2.2.1).eq_singleton_of_mem hxA).trans
        ((ediam_eq_zero_iff.mp hB0.2.2.1).eq_singleton_of_mem hxB).symm)
    · rcases mem_iUnion.mp hBU with ⟨j, hj⟩
      exact hA0.2.2.2 j B hj
    · rcases mem_iUnion.mp hAU with ⟨j, hj⟩
      exact (hB0.2.2.2 j A hj).symm
    · rcases mem_iUnion.mp hAU with ⟨i, hi⟩
      rcases mem_iUnion.mp hBU with ⟨j, hj⟩
      rcases lt_trichotomy i j with hij | rfl | hji
      · exact (((hG_spec j).1 hj).2 i hij A hi).symm
      · exact (hG_spec i).2.1 hi hj hne
      · exact ((hG_spec i).1 hi).2 j hji B hj
  · intro F hF hne
    by_cases hd0 : ediam F = 0
    · by_cases hall : ∀ j, ∀ F' ∈ G j, Disjoint F F'
      · exact ⟨F, Or.inl ⟨hF, hne, hd0, hall⟩, by simp [hne], by simp [hd0]⟩
      · push Not at hall
        rcases hall with ⟨j, F', hF', hnd⟩
        exact ⟨F', Or.inr (mem_iUnion.mpr ⟨j, hF'⟩), not_disjoint_iff_nonempty_inter.mp hnd, by simp [hd0]⟩
    · have hdpos : 0 < ediam F := pos_iff_ne_zero.mpr hd0
      have hdR : ediam F ≤ (R : ℝ≥0∞) := hR F hF
      have hexj : ∃ j : ℕ, (R : ℝ≥0∞) / 2 ^ (j + 1) < ediam F := by
        have ht : Tendsto (fun j : ℕ => (R : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ (j + 1)) atTop (𝓝 ((R : ℝ≥0∞) * 0)) := by
          refine ENNReal.Tendsto.const_mul ?_ (Or.inr ENNReal.coe_ne_top)
          exact (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)).comp (tendsto_add_atTop_nat 1)
        rw [mul_zero] at ht
        obtain ⟨j, hj⟩ := (ht.eventually (gt_mem_nhds hdpos)).exists
        refine ⟨j, ?_⟩
        convert hj using 1
        rw [div_eq_mul_inv, ENNReal.inv_pow]
      let j := Nat.find hexj
      have hj_gt : (R : ℝ≥0∞) / 2 ^ (j + 1) < ediam F := Nat.find_spec hexj
      have hj_le : ediam F ≤ (R : ℝ≥0∞) / 2 ^ j := by
        cases hj0 : j with
        | zero => simpa using hdR
        | succ k =>
          have := Nat.find_min hexj (show k < j by omega)
          push Not at this
          exact this
      have hFL : F ∈ L j := ⟨hF, hj_gt, hj_le⟩
      by_cases hprev : ∀ k < j, ∀ F' ∈ G k, Disjoint F F'
      · obtain ⟨F', hF', hnd⟩ := (hG_spec j).2.2 F ⟨hFL, hprev⟩
        have hF'L : F' ∈ L j := ((hG_spec j).1 hF').1
        have hinter : (F ∩ F').Nonempty := by
          rcases hnd with h1 | rfl
          · exact not_disjoint_iff_nonempty_inter.mp h1
          · simpa using hne
        refine ⟨F', Or.inr (mem_iUnion.mpr ⟨j, hF'⟩), hinter, ?_⟩
        have h2eq : (R : ℝ≥0∞) / 2 ^ j = 2 * ((R : ℝ≥0∞) / 2 ^ (j + 1)) := by
          rw [pow_succ, div_eq_mul_inv, div_eq_mul_inv,
            ENNReal.mul_inv (Or.inl (by positivity)) (Or.inl (by norm_num))]
          calc (R : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ j)⁻¹
              = (2 * 2⁻¹) * ((R : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ j)⁻¹) := by rw [enn_two_mul_inv_two, one_mul]
            _ = 2 * ((R : ℝ≥0∞) * (((2 : ℝ≥0∞) ^ j)⁻¹ * 2⁻¹)) := by ring
        calc ediam F ≤ (R : ℝ≥0∞) / 2 ^ j := hj_le
          _ = 2 * ((R : ℝ≥0∞) / 2 ^ (j + 1)) := h2eq
          _ ≤ 2 * ediam F' := by gcongr; exact hF'L.2.1.le
      · push Not at hprev
        rcases hprev with ⟨k, hkj, F', hF', hnd⟩
        have hF'L : F' ∈ L k := ((hG_spec k).1 hF').1
        refine ⟨F', Or.inr (mem_iUnion.mpr ⟨k, hF'⟩), not_disjoint_iff_nonempty_inter.mp hnd, ?_⟩
        have hpow : (2 : ℝ≥0∞) ^ (k + 1) ≤ (2 : ℝ≥0∞) ^ j :=
          pow_le_pow_right₀ (by norm_num) hkj
        calc ediam F ≤ (R : ℝ≥0∞) / 2 ^ j := hj_le
          _ ≤ (R : ℝ≥0∞) / 2 ^ (k + 1) := ENNReal.div_le_div_left hpow _
          _ ≤ ediam F' := hF'L.2.1.le
          _ ≤ 2 * ediam F' := le_mul_of_one_le_left zero_le (by norm_num)

/-! ### Part 3: Outer Regularity and Local Diameter Domination (Lemma T6) -/

lemma exists_open_cover_hausdorff {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {d : ℝ} (hd : 0 ≤ d)
    {δ ε : ℝ≥0∞} (hδ0 : 0 < δ) (hδT : δ ≠ ⊤) (hε0 : 0 < ε) (_hεT : ε ≠ ⊤)
    (s : Set X) (hs : μH[d] s ≠ ⊤) :
    ∃ U : ℕ → Set X, (∀ n, IsOpen (U n)) ∧ s ⊆ ⋃ n, U n ∧ (∀ n, ediam (U n) ≤ δ) ∧
      (∑' n, ⨆ _ : (U n).Nonempty, ediam (U n) ^ d) ≤ μH[d] s + ε := by
  have hδ2 : 0 < δ / 2 := ENNReal.div_pos hδ0.ne' (by norm_num)
  have hε2 : 0 < ε / 2 := ENNReal.div_pos hε0.ne' (by norm_num)
  have hlt : hContent (δ / 2) d s < μH[d] s + ε / 2 :=
    (hContent_le_hausdorffMeasure hδ2 d s).trans_lt (ENNReal.lt_add_right hs hε2.ne')
  simp only [hContent, iInf_lt_iff] at hlt
  rcases hlt with ⟨t, htsub, htdiam, htsum⟩
  have hstep : ∀ n : ℕ, ∃ U : Set X, IsOpen U ∧ t n ⊆ U ∧ ediam U ≤ δ ∧
      (⨆ _ : U.Nonempty, ediam U ^ d) ≤
        (⨆ _ : (t n).Nonempty, ediam (t n) ^ d) + (ε / 2) * (2⁻¹ : ℝ≥0∞) ^ (n + 1) := by
    intro n
    by_cases hne : (t n).Nonempty
    · have hdiamT : ediam (t n) ≠ ⊤ := ne_top_of_le_ne_top (ENNReal.div_ne_top hδT (by norm_num)) (htdiam n)
      let D : ℝ≥0 := (ediam (t n)).toNNReal
      have hD : (D : ℝ≥0∞) = ediam (t n) := ENNReal.coe_toNNReal hdiamT
      have hcont : Continuous (fun r : ℝ≥0 => (((D + 2 * r : ℝ≥0) : ℝ≥0∞) ^ d)) :=
        ENNReal.continuous_rpow_const.comp
          (ENNReal.continuous_coe.comp (continuous_const.add (continuous_const.mul continuous_id)))
      have hpos_err : (0 : ℝ≥0∞) < (ε / 2) * (2⁻¹ : ℝ≥0∞) ^ (n + 1) :=
        ENNReal.mul_pos hε2.ne' (ENNReal.pow_pos (by simp) _).ne'
      have hpowT : ediam (t n) ^ d ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hd hdiamT
      have hnhds : ∀ᶠ r : ℝ≥0 in 𝓝 0,
          (((D + 2 * r : ℝ≥0) : ℝ≥0∞) ^ d) < ediam (t n) ^ d + (ε / 2) * (2⁻¹ : ℝ≥0∞) ^ (n + 1) := by
        refine hcont.continuousAt.eventually (gt_mem_nhds ?_)
        simpa [hD] using ENNReal.lt_add_right hpowT hpos_err.ne'
      have hδ4_pos : (0 : ℝ≥0) < (δ / 2).toNNReal / 4 := by
        have h1 : (0 : ℝ≥0) < (δ / 2).toNNReal :=
          ENNReal.toNNReal_pos hδ2.ne' (ENNReal.div_ne_top hδT (by norm_num))
        positivity
      have hnhds2 : ∀ᶠ r : ℝ≥0 in 𝓝 0, r < (δ / 2).toNNReal / 4 :=
        eventually_lt_nhds hδ4_pos
      have hev : ∀ᶠ r : ℝ≥0 in 𝓝[>] 0,
          (((D + 2 * r : ℝ≥0) : ℝ≥0∞) ^ d) < ediam (t n) ^ d + (ε / 2) * (2⁻¹ : ℝ≥0∞) ^ (n + 1) ∧
          r < (δ / 2).toNNReal / 4 :=
        eventually_nhdsWithin_of_eventually_nhds (hnhds.and hnhds2)
      obtain ⟨r, ⟨hr1, hr2⟩, hr0⟩ := (hev.and self_mem_nhdsWithin).exists
      have hrpos : (0 : ℝ) < (r : ℝ) := hr0
      have h2r_le : 2 * (r : ℝ≥0∞) ≤ δ / 2 := by
        have h1 : (2 * r : ℝ≥0) ≤ (δ / 2).toNNReal := by
          have : (r : ℝ) ≤ ((δ / 2).toNNReal : ℝ) / 4 := hr2.le
          exact_mod_cast (by linarith : (2 : ℝ) * (r : ℝ) ≤ ((δ / 2).toNNReal : ℝ))
        calc 2 * (r : ℝ≥0∞) = ((2 * r : ℝ≥0) : ℝ≥0∞) := by simp
          _ ≤ ((δ / 2).toNNReal : ℝ≥0∞) := ENNReal.coe_le_coe.mpr h1
          _ = δ / 2 := ENNReal.coe_toNNReal (ENNReal.div_ne_top hδT (by norm_num))
      refine ⟨thickening (r : ℝ) (t n), isOpen_thickening, self_subset_thickening hrpos (t n), ?_, ?_⟩
      · calc ediam (thickening (r : ℝ) (t n))
            ≤ ediam (t n) + 2 * (r : ℝ≥0∞) := ediam_thickening_le r
          _ ≤ δ / 2 + δ / 2 := add_le_add (htdiam n) h2r_le
          _ = δ := ENNReal.add_halves δ
      · have hne' : (thickening (r : ℝ) (t n)).Nonempty := hne.mono (self_subset_thickening hrpos _)
        simp only [hne, hne', ciSup_pos]
        have heq_add : ediam (t n) + 2 * (r : ℝ≥0∞) = ((D + 2 * r : ℝ≥0) : ℝ≥0∞) := by
          simp [hD]
        calc ediam (thickening (r : ℝ) (t n)) ^ d
            ≤ (ediam (t n) + 2 * (r : ℝ≥0∞)) ^ d :=
              ENNReal.rpow_le_rpow (ediam_thickening_le r) hd
          _ = (((D + 2 * r : ℝ≥0) : ℝ≥0∞) ^ d) := by rw [heq_add]
          _ ≤ ediam (t n) ^ d + (ε / 2) * (2⁻¹ : ℝ≥0∞) ^ (n + 1) := hr1.le
    · rw [not_nonempty_iff_eq_empty] at hne
      refine ⟨∅, isOpen_empty, by simp [hne], by simp, by simp⟩
  choose U hUo hUsub hUdiam hUest using hstep
  refine ⟨U, hUo, htsub.trans (iUnion_mono hUsub), hUdiam, ?_⟩
  calc ∑' n, ⨆ _ : (U n).Nonempty, ediam (U n) ^ d
      ≤ ∑' n, ((⨆ _ : (t n).Nonempty, ediam (t n) ^ d) + (ε / 2) * (2⁻¹ : ℝ≥0∞) ^ (n + 1)) :=
        ENNReal.tsum_le_tsum hUest
    _ = (∑' n, ⨆ _ : (t n).Nonempty, ediam (t n) ^ d) + ∑' n, (ε / 2) * (2⁻¹ : ℝ≥0∞) ^ (n + 1) :=
        ENNReal.tsum_add
    _ ≤ (μH[d] s + ε / 2) + ε / 2 := by
        refine add_le_add htsum.le ?_
        rw [ENNReal.tsum_mul_left, enn_tsum_inv_two_succ, mul_one]
    _ = μH[d] s + ε := by rw [add_assoc, ENNReal.add_halves]

lemma exists_isOpen_hausdorffMeasure_lt {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {d : ℝ} (hd : 0 ≤ d) (hfin : μH[d] (Set.univ : Set X) ≠ ⊤)
    (E : Set X) {c : ℝ≥0∞} (hc : μH[d] E < c) :
    ∃ U : Set X, IsOpen U ∧ E ⊆ U ∧ μH[d] U < c := by
  have hEfin : μH[d] E ≠ ⊤ := ne_top_of_le_ne_top hfin (measure_mono (subset_univ E))
  have hex : ∀ i : ℕ, ∃ U : ℕ → Set X, (∀ n, IsOpen (U n)) ∧ E ⊆ ⋃ n, U n ∧
      (∀ n, ediam (U n) ≤ ((i + 1 : ℝ≥0∞)⁻¹)) ∧
      (∑' n, ⨆ _ : (U n).Nonempty, ediam (U n) ^ d) ≤ μH[d] E + ((i + 1 : ℝ≥0∞)⁻¹) := by
    intro i
    have hi0 : (0 : ℝ≥0∞) < ((i + 1 : ℝ≥0∞)⁻¹) :=
      ENNReal.inv_pos.mpr (by exact_mod_cast ENNReal.natCast_ne_top (i + 1))
    have hiT : ((i + 1 : ℝ≥0∞)⁻¹) ≠ ⊤ := ENNReal.inv_ne_top.mpr (by positivity)
    exact exists_open_cover_hausdorff hd hi0 hiT hi0 hiT E hEfin
  choose U hUo hUsub hUdiam hUsum using hex
  let W : ℕ → Set X := fun i => ⋃ n, U i n
  let V : ℕ → Set X := fun i => ⋂ k ≤ i, W k
  have hVo : ∀ i, IsOpen (V i) := fun i => by
    simpa [V, Finset.mem_range, Nat.lt_succ_iff] using
      isOpen_biInter_finset (s := Finset.range (i + 1)) (fun k _ => isOpen_iUnion (hUo k))
  have hVsub : ∀ i, E ⊆ V i := fun i => subset_iInter₂ fun k _ => hUsub k
  have hVanti : Antitone V := fun i j hij =>
    iInter₂_mono' fun k hk => ⟨k, le_trans hk hij, Subset.rfl⟩
  let Etilde : Set X := ⋂ i, V i
  have hEt_eq : μH[d] Etilde = μH[d] E := by
    apply le_antisymm
    · rw [hausdorffMeasure_eq_iSup_nat]
      refine iSup_le fun i => ?_
      refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
      obtain ⟨j, hj⟩ := ENNReal.exists_inv_nat_lt (ENNReal.coe_pos.mpr hε).ne'
      let k := max i j
      have hki : ((k + 1 : ℝ≥0∞)⁻¹) ≤ ((i + 1 : ℝ≥0∞)⁻¹) := by
        gcongr; exact le_max_left i j
      have hkj : ((k + 1 : ℝ≥0∞)⁻¹) ≤ (ε : ℝ≥0∞) := by
        refine le_trans ?_ hj.le
        gcongr; norm_cast; omega
      have hEtWk : Etilde ⊆ W k := fun x hx =>
        (mem_iInter.mp ((mem_iInter.mp (mem_iInter.mp hx k)) k)) le_rfl
      calc hContent ((i + 1 : ℝ≥0∞)⁻¹) d Etilde
          ≤ hContent ((k + 1 : ℝ≥0∞)⁻¹) d Etilde := hContent_anti hki d Etilde
        _ ≤ hContent ((k + 1 : ℝ≥0∞)⁻¹) d (W k) := hContent_mono _ d hEtWk
        _ ≤ ∑' n, ⨆ _ : (U k n).Nonempty, ediam (U k n) ^ d :=
            iInf₂_le_of_le (U k) Subset.rfl (iInf_le _ (hUdiam k))
        _ ≤ μH[d] E + ((k + 1 : ℝ≥0∞)⁻¹) := hUsum k
        _ ≤ μH[d] E + ε := by gcongr
    · exact measure_mono (subset_iInter hVsub)
  have htend : Tendsto (fun i => μH[d] (V i)) atTop (𝓝 (μH[d] Etilde)) :=
    tendsto_measure_iInter_atTop (fun i => (hVo i).measurableSet.nullMeasurableSet) hVanti
      ⟨0, ne_top_of_le_ne_top hfin (measure_mono (subset_univ _))⟩
  rw [hEt_eq] at htend
  obtain ⟨i, hi⟩ := (htend.eventually (gt_mem_nhds hc)).exists
  exact ⟨V i, hVo i, hVsub i, hi⟩

lemma countable_of_pairwiseDisjoint_pos_measure {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {U : Set X} (hU : μ U ≠ ⊤)
    {ℱ' : Set (Set X)} (hsub : ∀ F ∈ ℱ', F ⊆ U) (hm : ∀ F ∈ ℱ', MeasurableSet F)
    (hdisj : ℱ'.PairwiseDisjoint id) (hpos : ∀ F ∈ ℱ', 0 < μ F) :
    ℱ'.Countable := by
  have hcov : ℱ' ⊆ ⋃ n : ℕ, {F ∈ ℱ' | ((n + 1 : ℝ≥0∞)⁻¹) ≤ μ F} := by
    intro F hF
    obtain ⟨n, hn⟩ := ENNReal.exists_inv_nat_lt (hpos F hF).ne'
    refine mem_iUnion.mpr ⟨n, hF, le_trans ?_ hn.le⟩
    gcongr; norm_cast; omega
  refine (Set.countable_iUnion fun n => Set.Finite.countable ?_).mono hcov
  by_contra hinf
  have hsub_fin : ∀ N : ℕ, ∃ s : Finset (Set X), (s : Set (Set X)) ⊆ {F ∈ ℱ' | ((n + 1 : ℝ≥0∞)⁻¹) ≤ μ F} ∧
      s.card = N := fun N => Set.Infinite.exists_subset_card_eq hinf N
  obtain ⟨N, hN⟩ := ENNReal.exists_nat_gt (ENNReal.mul_ne_top hU (by exact_mod_cast ENNReal.natCast_ne_top (n + 1)))
  obtain ⟨s, hs, hscard⟩ := hsub_fin N
  have hsum : (N : ℝ≥0∞) * ((n + 1 : ℝ≥0∞)⁻¹) ≤ μ U := by
    calc (N : ℝ≥0∞) * ((n + 1 : ℝ≥0∞)⁻¹)
        = ∑ _ ∈ s, ((n + 1 : ℝ≥0∞)⁻¹) := by simp [hscard]
      _ ≤ ∑ F ∈ s, μ F := Finset.sum_le_sum fun F hF => (hs hF).2
      _ = μ (⋃ F ∈ s, F) := (measure_biUnion_finset (hdisj.subset fun F hF => (hs hF).1)
            (fun F hF => hm F (hs hF).1)).symm
      _ ≤ μ U := measure_mono (iUnion₂_subset fun F hF => hsub F (hs hF).1)
  have hlt : μ U < (N : ℝ≥0∞) * ((n + 1 : ℝ≥0∞)⁻¹) := by
    have h1 : (n + 1 : ℝ≥0∞) ≠ 0 := by positivity
    have h2 : (n + 1 : ℝ≥0∞) ≠ ⊤ := by exact_mod_cast ENNReal.natCast_ne_top (n + 1)
    rw [← ENNReal.mul_lt_mul_iff_left h1 h2, mul_assoc, ENNReal.inv_mul_cancel h1 h2, mul_one]
    simpa using hN
  exact hlt.not_ge hsum

lemma hausdorff_density_bound {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {d : ℝ} (hd : 0 ≤ d) (hfin : μH[d] (Set.univ : Set X) ≠ ⊤)
    {ε : ℝ≥0} (hε : 0 < ε) :
    ∃ E : Set X, μH[d] E = 0 ∧
      ∀ x ∈ Eᶜ, ∃ j : ℕ, ∀ F : Set X, x ∈ F → F ⊆ closedBall x (1 / (j + 1 : ℝ)) →
        μH[d] F ≤ (1 + (ε : ℝ≥0∞)) * ediam F ^ d := by
  rcases hd.eq_or_lt with rfl | hdpos
  · -- Case d = 0: X is finite since μH[0] univ < ⊤
    have hfinX : (Set.univ : Set X).Finite := by
      by_contra hinf
      obtain ⟨N, hN⟩ := ENNReal.exists_nat_gt hfin
      obtain ⟨s, _, hscard⟩ := Set.Infinite.exists_subset_card_eq hinf N
      have hle : (N : ℝ≥0∞) ≤ μH[0] (Set.univ : Set X) := by
        calc (N : ℝ≥0∞) = ∑ _ ∈ s, (1 : ℝ≥0∞) := by simp [hscard]
          _ = ∑ x ∈ s, μH[0] ({x} : Set X) := by simp
          _ = μH[0] (⋃ x ∈ s, ({x} : Set X)) :=
              (measure_biUnion_finset (fun x _ y _ hxy => disjoint_singleton.mpr hxy)
                (fun x _ => measurableSet_singleton x)).symm
          _ ≤ μH[0] Set.univ := measure_mono (subset_univ _)
      exact hN.not_ge hle
    refine ⟨∅, measure_empty, fun x _ => ?_⟩
    have hsep : ∃ r : ℝ, 0 < r ∧ ∀ y : X, y ≠ x → r < dist y x := by
      let S := hfinX.toFinset.erase x
      by_cases hS : S.Nonempty
      · obtain ⟨y₀, hy₀, hmin⟩ := S.exists_min_image (fun y => dist y x) hS
        have hpos : 0 < dist y₀ x := dist_pos.mpr (Finset.ne_of_mem_erase hy₀)
        refine ⟨dist y₀ x / 2, half_pos hpos, fun y hy => ?_⟩
        have hyS : y ∈ S := Finset.mem_erase.mpr ⟨hy, hfinX.mem_toFinset.mpr (mem_univ y)⟩
        linarith [hmin y hyS]
      · refine ⟨1, zero_lt_one, fun y hy => ?_⟩
        exfalso
        exact hS ⟨y, Finset.mem_erase.mpr ⟨hy, hfinX.mem_toFinset.mpr (mem_univ y)⟩⟩
    obtain ⟨r, hr0, hr⟩ := hsep
    obtain ⟨j, hj⟩ := exists_nat_one_div_lt hr0
    refine ⟨j, fun F hxF hFsub => ?_⟩
    have hFeq : F = {x} := by
      ext y; constructor
      · intro hy
        by_contra hne
        have h1 : dist y x ≤ 1 / (j + 1 : ℝ) := mem_closedBall.mp (hFsub hy)
        linarith [hr y hne]
      · rintro rfl; exact hxF
    rw [hFeq, Measure.hausdorffMeasure_zero_singleton, ENNReal.rpow_zero, mul_one]
    exact le_add_right le_rfl
  · -- Case d > 0: Lemma T6 from Esmayli-Hajlasz
    let E : Set X := {x | ∀ j : ℕ, ∃ F : Set X, IsClosed F ∧ x ∈ F ∧
      F ⊆ closedBall x (1 / (j + 1 : ℝ)) ∧ (1 + (ε : ℝ≥0∞)) * ediam F ^ d < μH[d] F}
    have hEprop : ∀ x ∈ Eᶜ, ∃ j : ℕ, ∀ F : Set X, x ∈ F → F ⊆ closedBall x (1 / (j + 1 : ℝ)) →
        μH[d] F ≤ (1 + (ε : ℝ≥0∞)) * ediam F ^ d := by
      intro x hx
      simp only [E, mem_compl_iff, mem_ofPred_eq, not_forall, not_exists, not_and, not_lt] at hx
      obtain ⟨j, hj⟩ := hx
      refine ⟨j, fun F hxF hFsub => ?_⟩
      have hcl : closure F ⊆ closedBall x (1 / (j + 1 : ℝ)) :=
        closure_minimal hFsub isClosed_closedBall
      calc μH[d] F ≤ μH[d] (closure F) := measure_mono subset_closure
        _ ≤ (1 + (ε : ℝ≥0∞)) * ediam (closure F) ^ d := hj (closure F) isClosed_closure (subset_closure hxF) hcl
        _ = (1 + (ε : ℝ≥0∞)) * ediam F ^ d := by rw [ediam_closure]
    refine ⟨E, ?_, hEprop⟩
    by_contra hE0
    have hEpos : 0 < μH[d] E := pos_iff_ne_zero.mpr hE0
    have hEfin : μH[d] E ≠ ⊤ := ne_top_of_le_ne_top hfin (measure_mono (subset_univ E))
    have hε4 : (0 : ℝ≥0∞) < (ε : ℝ≥0∞) / 4 := ENNReal.div_pos (ENNReal.coe_pos.mpr hε).ne' (by norm_num)
    have hUlt : μH[d] E < μH[d] E * (1 + (ε : ℝ≥0∞) / 4) := by
      rw [mul_add, mul_one]
      exact ENNReal.lt_add_right hEfin (mul_ne_zero hE0 hε4.ne')
    obtain ⟨U, hUo, hEU, hUbound⟩ := exists_isOpen_hausdorffMeasure_lt hd hfin E hUlt
    have hUfin : μH[d] U ≠ ⊤ := ne_top_of_le_ne_top hfin (measure_mono (subset_univ U))
    have hle_step : ∀ δ : ℝ≥0, 0 < δ →
        hContent (δ : ℝ≥0∞) d E ≤ μH[d] E * (1 + (ε : ℝ≥0∞) / 2) / (1 + (ε : ℝ≥0∞)) := by
      intro δ hδ
      let ℱ : Set (Set X) := {F | IsClosed F ∧ F ⊆ U ∧ F.Nonempty ∧
        ediam F ≤ (δ : ℝ≥0∞) / 5 ∧ (1 + (ε : ℝ≥0∞)) * ediam F ^ d < μH[d] F}
      obtain ⟨ℱ', hℱ'sub, hℱ'disj, hℱ'cov⟩ :=
        vitali_5r ℱ (δ / 5) (fun F hF => by simpa [ENNReal.coe_div] using hF.2.2.2.1)
      have hℱ'cnt : ℱ'.Countable :=
        countable_of_pairwiseDisjoint_pos_measure hUfin
          (fun F hF => (hℱ'sub hF).2.1)
          (fun F hF => (hℱ'sub hF).1.measurableSet)
          hℱ'disj
          (fun F hF => zero_le.trans_lt (hℱ'sub hF).2.2.2.2)
      let _ : Countable ℱ' := hℱ'cnt.to_subtype
      have hsum_le : (∑' F' : ℱ', μH[d] F'.1) ≤ μH[d] U := by
        rw [← measure_iUnion (f := fun i : ℱ' => i.1)
          (fun i j hij => hℱ'disj i.2 j.2 (Subtype.coe_ne_coe.mpr hij))
          (fun i => (hℱ'sub i.2).1.measurableSet)]
        exact measure_mono (iUnion_subset fun i : ℱ' => (hℱ'sub i.2).2.1)
      have hsum_fin : (∑' F' : ℱ', μH[d] F'.1) ≠ ⊤ := ne_top_of_le_ne_top hUfin hsum_le
      have htail_pos : (0 : ℝ≥0∞) < (5 : ℝ≥0∞)⁻¹ ^ d * μH[d] E * ((ε : ℝ≥0∞) / 4) := by
        refine ENNReal.mul_pos (ENNReal.mul_pos ?_ hE0).ne' hε4.ne'
        exact (ENNReal.rpow_pos (ENNReal.inv_pos.mpr (by norm_num)) (by simp)).ne'
      -- Choose a finite subset S ⊆ ℱ' capturing all but htail_pos of the sum
      have hexS : ∃ S : Finset ℱ', (∑' F' : {x : ℱ' // x ∉ S}, μH[d] F'.1.1) ≤
          (5 : ℝ≥0∞)⁻¹ ^ d * μH[d] E * ((ε : ℝ≥0∞) / 4) := by
        have hlt_tsum : (∑' F' : ℱ', μH[d] F'.1) - (5 : ℝ≥0∞)⁻¹ ^ d * μH[d] E * ((ε : ℝ≥0∞) / 4) <
            ∑' F' : ℱ', μH[d] F'.1 ∨ ∑' F' : ℱ', μH[d] F'.1 = 0 := by
          by_cases hz : (∑' F' : ℱ', μH[d] F'.1) = 0
          · exact Or.inr hz
          · exact Or.inl (ENNReal.sub_lt_self hsum_fin hz htail_pos.ne')
        rcases hlt_tsum with hlt' | hz
        · rw [ENNReal.tsum_eq_iSup_sum] at hlt'
          obtain ⟨S, hS⟩ := lt_iSup_iff.mp hlt'
          rw [← ENNReal.tsum_eq_iSup_sum] at hS
          refine ⟨S, ?_⟩
          have hsplit : (∑' F' : ℱ', μH[d] F'.1) =
              (∑ F' ∈ S, μH[d] F'.1) + ∑' F' : {x : ℱ' // x ∉ S}, μH[d] F'.1.1 :=
            enn_tsum_split_finset S (fun F' : ℱ' => μH[d] F'.1)
          have hSfin : (∑ F' ∈ S, μH[d] F'.1) ≠ ⊤ := by
            refine ne_top_of_le_ne_top hsum_fin ?_
            rw [hsplit]; exact le_self_add
          have h1 : (∑' F' : ℱ', μH[d] F'.1) ≤ (∑ F' ∈ S, μH[d] F'.1) +
              (5 : ℝ≥0∞)⁻¹ ^ d * μH[d] E * ((ε : ℝ≥0∞) / 4) :=
            tsub_le_iff_right.mp hS.le
          rw [hsplit] at h1
          exact (ENNReal.add_le_add_iff_left hSfin).mp h1
        · refine ⟨∅, ?_⟩
          have h0 : ∀ F' : ℱ', μH[d] F'.1 = 0 := ENNReal.tsum_eq_zero.mp hz
          simp [h0]
      obtain ⟨S, hS⟩ := hexS
      -- Build countable cover indexed by S ⊕ {x : ℱ' // x ∉ S}
      let ι := {x : ℱ' // x ∈ S} ⊕ {x : ℱ' // x ∉ S}
      let cov : ι → Set X := Sum.elim (fun x => x.1.1) (fun x => fiveFold ℱ x.1.1)
      have hcov_sub : E ⊆ ⋃ i : ι, cov i := by
        intro x hx
        by_cases hxS : ∃ y : {x : ℱ' // x ∈ S}, x ∈ y.1.1
        · rcases hxS with ⟨y, hy⟩
          exact mem_iUnion.mpr ⟨Sum.inl y, hy⟩
        · push Not at hxS
          have hVopen : IsOpen (U \ ⋃ y ∈ S, y.1) :=
            hUo.sdiff (isClosed_biUnion_finset fun y _ => (hℱ'sub y.2).1)
          have hxV : x ∈ U \ ⋃ y ∈ S, y.1 := by
            refine ⟨hEU hx, ?_⟩
            intro hmem
            rcases mem_iUnion₂.mp hmem with ⟨y, hyS, hxy⟩
            exact hxS ⟨y, hyS⟩ hxy
          obtain ⟨r, hr0, hrsub⟩ := Metric.isOpen_iff.mp hVopen x hxV
          have hmin : 0 < min (r / 2) ((δ : ℝ) / 10) := lt_min (half_pos hr0) (by positivity)
          obtain ⟨j, hj⟩ := exists_nat_one_div_lt hmin
          obtain ⟨F, hFc, hxF, hFball, hFmeas⟩ := hx j
          have hFsubV : F ⊆ U \ ⋃ y ∈ S, y.1 := by
            refine hFball.trans ((closedBall_subset_ball ?_).trans hrsub)
            exact hj.trans_le ((min_le_left _ _).trans (half_lt_self hr0).le)
          have hFdiam : ediam F ≤ (δ : ℝ≥0∞) / 5 := by
            calc ediam F ≤ ediam (closedBall x (1 / (j + 1 : ℝ))) := ediam_mono hFball
              _ ≤ 2 * ENNReal.ofReal (1 / (j + 1 : ℝ)) := ediam_closedBall_le x (by positivity)
              _ ≤ 2 * ENNReal.ofReal ((δ : ℝ) / 10) :=
                  mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal (hj.le.trans (min_le_right _ _))) zero_le
              _ = (δ : ℝ≥0∞) / 5 := by
                  rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_coe_nnreal,
                    show (ENNReal.ofReal 10 : ℝ≥0∞) = 2 * 5 by norm_num,
                    div_eq_mul_inv, div_eq_mul_inv,
                    ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]
                  calc 2 * ((δ : ℝ≥0∞) * (2⁻¹ * 5⁻¹))
                      = (2 * 2⁻¹) * ((δ : ℝ≥0∞) * 5⁻¹) := by ring
                    _ = (δ : ℝ≥0∞) * 5⁻¹ := by rw [enn_two_mul_inv_two, one_mul]
          have hFmem : F ∈ ℱ := ⟨hFc, hFsubV.trans sdiff_subset, ⟨x, hxF⟩, hFdiam, hFmeas⟩
          obtain ⟨F', hF'mem, hFinter, hF'd⟩ := hℱ'cov F hFmem ⟨x, hxF⟩
          have hF'notS : (⟨F', hF'mem⟩ : ℱ') ∉ S := by
            intro hmemS
            rcases hFinter with ⟨z, hzF, hzF'⟩
            exact (hFsubV hzF).2 (mem_iUnion₂.mpr ⟨⟨F', hF'mem⟩, hmemS, hzF'⟩)
          refine mem_iUnion.mpr ⟨Sum.inr ⟨⟨F', hF'mem⟩, hF'notS⟩, ?_⟩
          exact mem_iUnion₂.mpr ⟨F, ⟨hFmem, hFinter, hF'd⟩, hxF⟩
      have hcov_diam : ∀ i : ι, ediam (cov i) ≤ (δ : ℝ≥0∞) := by
        rintro (y | y)
        · exact ((hℱ'sub y.1.2).2.2.2.1).trans
            (ENNReal.div_le_of_le_mul (le_mul_of_one_le_right zero_le (by norm_num)))
        · calc ediam (fiveFold ℱ y.1.1) ≤ 5 * ediam y.1.1 := ediam_fiveFold_le ℱ y.1.1
            _ ≤ 5 * ((δ : ℝ≥0∞) / 5) := by gcongr; exact (hℱ'sub y.1.2).2.2.2.1
            _ = (δ : ℝ≥0∞) := ENNReal.mul_div_cancel (by norm_num) (by norm_num)
      have hcov_est := hContent_le_tsum_countable (δ : ℝ≥0∞) d cov hcov_sub hcov_diam
      have h1e0 : (1 + (ε : ℝ≥0∞)) ≠ 0 := by positivity
      have h1eT : (1 + (ε : ℝ≥0∞)) ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top, ENNReal.coe_ne_top⟩
      have hsum_split : (∑' i : ι, ⨆ _ : (cov i).Nonempty, ediam (cov i) ^ d) =
          (∑' y : {x : ℱ' // x ∈ S}, ⨆ _ : (y.1.1).Nonempty, ediam y.1.1 ^ d) +
          (∑' y : {x : ℱ' // x ∉ S}, ⨆ _ : (fiveFold ℱ y.1.1).Nonempty, ediam (fiveFold ℱ y.1.1) ^ d) :=
        enn_tsum_sum (fun i : ι => ⨆ _ : (cov i).Nonempty, ediam (cov i) ^ d)
      have hpart1 : (∑' y : {x : ℱ' // x ∈ S}, ⨆ _ : (y.1.1).Nonempty, ediam y.1.1 ^ d) ≤
          (1 + (ε : ℝ≥0∞))⁻¹ * μH[d] U := by
        calc (∑' y : {x : ℱ' // x ∈ S}, ⨆ _ : (y.1.1).Nonempty, ediam y.1.1 ^ d)
            ≤ ∑' y : {x : ℱ' // x ∈ S}, (1 + (ε : ℝ≥0∞))⁻¹ * μH[d] y.1.1 := by
              refine ENNReal.tsum_le_tsum fun y => iSup_le fun _ => ?_
              rw [← ENNReal.mul_le_mul_iff_right h1e0 h1eT, ← mul_assoc,
                ENNReal.mul_inv_cancel h1e0 h1eT, one_mul]
              exact (hℱ'sub y.1.2).2.2.2.2.le
          _ = (1 + (ε : ℝ≥0∞))⁻¹ * ∑' y : {x : ℱ' // x ∈ S}, μH[d] y.1.1 := ENNReal.tsum_mul_left
          _ ≤ (1 + (ε : ℝ≥0∞))⁻¹ * ∑' F' : ℱ', μH[d] F'.1 := by
              gcongr; exact ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective _
          _ ≤ (1 + (ε : ℝ≥0∞))⁻¹ * μH[d] U := by gcongr
      have hpart2 : (∑' y : {x : ℱ' // x ∉ S}, ⨆ _ : (fiveFold ℱ y.1.1).Nonempty, ediam (fiveFold ℱ y.1.1) ^ d) ≤
          (1 + (ε : ℝ≥0∞))⁻¹ * (μH[d] E * ((ε : ℝ≥0∞) / 4)) := by
        calc (∑' y : {x : ℱ' // x ∉ S}, ⨆ _ : (fiveFold ℱ y.1.1).Nonempty, ediam (fiveFold ℱ y.1.1) ^ d)
            ≤ ∑' y : {x : ℱ' // x ∉ S}, (5 : ℝ≥0∞) ^ d * ((1 + (ε : ℝ≥0∞))⁻¹ * μH[d] y.1.1) := by
              refine ENNReal.tsum_le_tsum fun y => iSup_le fun _ => ?_
              calc ediam (fiveFold ℱ y.1.1) ^ d
                  ≤ (5 * ediam y.1.1) ^ d := ENNReal.rpow_le_rpow (ediam_fiveFold_le ℱ y.1.1) hd
                _ = (5 : ℝ≥0∞) ^ d * ediam y.1.1 ^ d := ENNReal.mul_rpow_of_nonneg _ _ hd
                _ ≤ (5 : ℝ≥0∞) ^ d * ((1 + (ε : ℝ≥0∞))⁻¹ * μH[d] y.1.1) := by
                    gcongr
                    rw [← ENNReal.mul_le_mul_iff_right h1e0 h1eT, ← mul_assoc,
                      ENNReal.mul_inv_cancel h1e0 h1eT, one_mul]
                    exact (hℱ'sub y.1.2).2.2.2.2.le
          _ = (1 + (ε : ℝ≥0∞))⁻¹ * ((5 : ℝ≥0∞) ^ d * ∑' y : {x : ℱ' // x ∉ S}, μH[d] y.1.1) := by
              simp_rw [← mul_assoc, mul_comm ((5 : ℝ≥0∞) ^ d) ((1 + (ε : ℝ≥0∞))⁻¹), mul_assoc]
              rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]
          _ ≤ (1 + (ε : ℝ≥0∞))⁻¹ * ((5 : ℝ≥0∞) ^ d * ((5 : ℝ≥0∞)⁻¹ ^ d * μH[d] E * ((ε : ℝ≥0∞) / 4))) := by gcongr
          _ = (1 + (ε : ℝ≥0∞))⁻¹ * (μH[d] E * ((ε : ℝ≥0∞) / 4)) := by
              congr 1
              rw [← mul_assoc, ← mul_assoc, ← ENNReal.mul_rpow_of_nonneg _ _ hd,
                ENNReal.mul_inv_cancel (by norm_num) (by norm_num), ENNReal.one_rpow, one_mul]
      calc hContent (δ : ℝ≥0∞) d E
          ≤ (1 + (ε : ℝ≥0∞))⁻¹ * μH[d] U + (1 + (ε : ℝ≥0∞))⁻¹ * (μH[d] E * ((ε : ℝ≥0∞) / 4)) := by
            rw [hsum_split] at hcov_est
            exact hcov_est.trans (add_le_add hpart1 hpart2)
        _ = (1 + (ε : ℝ≥0∞))⁻¹ * (μH[d] U + μH[d] E * ((ε : ℝ≥0∞) / 4)) := (mul_add _ _ _).symm
        _ ≤ (1 + (ε : ℝ≥0∞))⁻¹ * (μH[d] E * (1 + (ε : ℝ≥0∞) / 4) + μH[d] E * ((ε : ℝ≥0∞) / 4)) := by
            gcongr
        _ = μH[d] E * (1 + (ε : ℝ≥0∞) / 2) / (1 + (ε : ℝ≥0∞)) := by
            have h44 : (ε : ℝ≥0∞) / 4 + (ε : ℝ≥0∞) / 4 = (ε : ℝ≥0∞) / 2 := by
              rw [← ENNReal.add_div, ← two_mul, show (4 : ℝ≥0∞) = 2 * 2 by norm_num,
                div_eq_mul_inv, div_eq_mul_inv,
                ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]
              calc 2 * (ε : ℝ≥0∞) * (2⁻¹ * 2⁻¹)
                  = (2 * 2⁻¹) * ((ε : ℝ≥0∞) * 2⁻¹) := by ring
                _ = (ε : ℝ≥0∞) * 2⁻¹ := by rw [enn_two_mul_inv_two, one_mul]
            rw [← mul_add, add_assoc, h44, mul_comm, ← div_eq_mul_inv]
    -- Now take supremum over δ > 0
    have hE_le : μH[d] E ≤ μH[d] E * (1 + (ε : ℝ≥0∞) / 2) / (1 + (ε : ℝ≥0∞)) := by
      conv_lhs => rw [hausdorffMeasure_eq_iSup_nat]
      refine iSup_le fun n => ?_
      have hpos : (0 : ℝ≥0) < ((n + 1 : ℝ≥0)⁻¹) := by positivity
      simpa [ENNReal.coe_inv] using hle_step ((n + 1 : ℝ≥0)⁻¹) hpos
    have h1e0 : (1 + (ε : ℝ≥0∞)) ≠ 0 := by positivity
    have h1eT : (1 + (ε : ℝ≥0∞)) ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top, ENNReal.coe_ne_top⟩
    have hcontra : μH[d] E * (1 + (ε : ℝ≥0∞)) ≤ μH[d] E * (1 + (ε : ℝ≥0∞) / 2) := by
      rwa [ENNReal.le_div_iff_mul_le (Or.inl h1e0) (Or.inl h1eT)] at hE_le
    have hlt2 : μH[d] E * (1 + (ε : ℝ≥0∞) / 2) < μH[d] E * (1 + (ε : ℝ≥0∞)) := by
      rw [ENNReal.mul_lt_mul_iff_right hE0 hEfin]
      refine ENNReal.add_lt_add_left ENNReal.one_ne_top ?_
      exact ENNReal.half_lt_self (ENNReal.coe_pos.mpr hε).ne' ENNReal.coe_ne_top
    exact hlt2.not_ge hcontra

/-! ### Part 4: Nazarov's Weighted Covering Theorem (Theorem T11 & Corollary T13) -/

lemma nazarov_finite {X ι : Type*} [MetricSpace X] [DecidableEq ι]
    (c : ι → X) (r : ι → ℝ) (hr : ∀ i, 0 ≤ r i)
    (b : ι → ℝ) (hb : ∀ i, 0 ≤ b i) :
    ∀ (n : ℕ) (s : Finset ι), s.card = n →
      ∀ (E : Set X) (a : ι → ℝ), (∀ i ∈ s, 0 ≤ a i) →
        (∀ x ∈ E, 1 ≤ ∑ i ∈ s, if x ∈ closedBall (c i) (r i) then a i else 0) →
        ∃ t ⊆ s,
          (t : Set ι).PairwiseDisjoint (fun i => closedBall (c i) (r i)) ∧
          E ⊆ ⋃ i ∈ t, closedBall (c i) (3 * r i) ∧
          ∑ i ∈ t, b i ≤ 2 * ∑ i ∈ s, a i * b i := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro s hs E a ha hcov
    by_cases hE : E = ∅
    · refine ⟨∅, Finset.empty_subset s, by simp, by simp [hE], ?_⟩
      simp only [Finset.sum_empty]
      exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun i hi => mul_nonneg (ha i hi) (hb i))
    have hEne : E.Nonempty := Set.nonempty_iff_ne_empty.mpr hE
    by_cases hs0 : s = ∅
    · rcases hEne with ⟨x, hx⟩
      have := hcov x hx
      simp [hs0] at this
      linarith
    have hsne : s.Nonempty := Finset.nonempty_iff_ne_empty.mpr hs0
    -- Compact feasible set W_c ⊆ ({i // i ∈ s} → ℝ)
    let Wc : Set ({i // i ∈ s} → ℝ) :=
      {α | (∀ i, 0 ≤ α i ∧ α i ≤ 1) ∧
        ∀ x ∈ E, 1 ≤ ∑ i : {i // i ∈ s}, if x ∈ closedBall (c i.1) (r i.1) then α i else 0}
    have hWc_sub : Wc ⊆ Set.univ.pi (fun _ : {i // i ∈ s} => Set.Icc (0 : ℝ) 1) :=
      fun α hα i _ => hα.1 i
    have hWc_closed : IsClosed Wc := by
      have h1eq : {α : {i // i ∈ s} → ℝ | ∀ i, 0 ≤ α i ∧ α i ≤ 1} =
          ⋂ i : {i // i ∈ s}, ({α : {i // i ∈ s} → ℝ | (0 : ℝ) ≤ α i} ∩ {α | α i ≤ 1}) := by
        ext α; simp
      have h1 : IsClosed {α : {i // i ∈ s} → ℝ | ∀ i, 0 ≤ α i ∧ α i ≤ 1} := by
        rw [h1eq]
        exact isClosed_iInter fun i =>
          (isClosed_le continuous_const (continuous_apply i)).inter
            (isClosed_le (continuous_apply i) continuous_const)
      have h2eq : {α : {i // i ∈ s} → ℝ | ∀ x ∈ E,
          1 ≤ ∑ i : {i // i ∈ s}, if x ∈ closedBall (c i.1) (r i.1) then α i else 0} =
          ⋂ x ∈ E, {α : {i // i ∈ s} → ℝ |
            (1 : ℝ) ≤ ∑ i : {i // i ∈ s}, if x ∈ closedBall (c i.1) (r i.1) then α i else 0} := by
        ext α; simp
      have h2 : IsClosed {α : {i // i ∈ s} → ℝ | ∀ x ∈ E,
          1 ≤ ∑ i : {i // i ∈ s}, if x ∈ closedBall (c i.1) (r i.1) then α i else 0} := by
        rw [h2eq]
        refine isClosed_biInter fun x _ => isClosed_le continuous_const ?_
        refine continuous_finsetSum Finset.univ fun i _ => ?_
        by_cases hxi : x ∈ closedBall (c i.1) (r i.1)
        · have : (fun α : {i // i ∈ s} → ℝ => if x ∈ closedBall (c i.1) (r i.1) then α i else 0) =
              fun α => α i := by ext α; simp [hxi]
          rw [this]; exact continuous_apply i
        · have : (fun α : {i // i ∈ s} → ℝ => if x ∈ closedBall (c i.1) (r i.1) then α i else 0) =
              fun _ => 0 := by ext α; simp [hxi]
          rw [this]; exact continuous_const
      exact h1.inter h2
    have hWc_compact : IsCompact Wc :=
      (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset hWc_closed hWc_sub
    let a' : {i // i ∈ s} → ℝ := fun i => min (a i.1) 1
    have ha'_mem : a' ∈ Wc := by
      refine ⟨fun i => ⟨le_min (ha i.1 i.2) zero_le_one, min_le_right _ _⟩, fun x hx => ?_⟩
      by_cases hge1 : ∃ i : {i // i ∈ s}, x ∈ closedBall (c i.1) (r i.1) ∧ 1 ≤ a i.1
      · rcases hge1 with ⟨i₀, hi₀, ha₀⟩
        calc (1 : ℝ) = if x ∈ closedBall (c i₀.1) (r i₀.1) then a' i₀ else 0 := by
              simp [hi₀, a', min_eq_right ha₀]
          _ ≤ ∑ i : {i // i ∈ s}, if x ∈ closedBall (c i.1) (r i.1) then a' i else 0 :=
              Finset.single_le_sum
                (f := fun i : {i // i ∈ s} => if x ∈ closedBall (c i.1) (r i.1) then a' i else 0)
                (fun i _ => by split_ifs <;> [exact le_min (ha i.1 i.2) zero_le_one; exact le_rfl])
                (Finset.mem_univ i₀)
      · push Not at hge1
        have hsum_eq : (∑ i : {i // i ∈ s}, if x ∈ closedBall (c i.1) (r i.1) then a' i else 0) =
            ∑ i ∈ s, if x ∈ closedBall (c i) (r i) then a i else 0 := by
          rw [← Finset.sum_coe_sort s]
          refine Finset.sum_congr rfl fun i _ => ?_
          split_ifs with hx'
          · exact min_eq_left (hge1 i hx').le
          · rfl
        rw [hsum_eq]; exact hcov x hx
    let ψ : ({i // i ∈ s} → ℝ) → ℝ := fun α => ∑ i : {i // i ∈ s}, α i * b i.1
    have hψ_cont : Continuous ψ :=
      continuous_finsetSum _ fun i _ => (continuous_apply i).mul continuous_const
    obtain ⟨α, hαWc, hαmin⟩ := hWc_compact.exists_isMinOn ⟨a', ha'_mem⟩ hψ_cont.continuousOn
    have hψ_le_a : ψ α ≤ ∑ i ∈ s, a i * b i := by
      calc ψ α ≤ ψ a' := hαmin ha'_mem
        _ ≤ ∑ i : {i // i ∈ s}, a i.1 * b i.1 :=
            Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (min_le_left _ _) (hb i.1)
        _ = ∑ i ∈ s, a i * b i := Finset.sum_coe_sort s (fun i => a i * b i)
    -- Also ψ α ≤ ψ β for any nonnegative β covering E (even without β ≤ 1)
    have hαmin_W : ∀ β : {i // i ∈ s} → ℝ, (∀ i, 0 ≤ β i) →
        (∀ x ∈ E, 1 ≤ ∑ i : {i // i ∈ s}, if x ∈ closedBall (c i.1) (r i.1) then β i else 0) →
        ψ α ≤ ψ β := by
      intro β hβ0 hβcov
      let β' : {i // i ∈ s} → ℝ := fun i => min (β i) 1
      have hβ'Wc : β' ∈ Wc := by
        refine ⟨fun i => ⟨le_min (hβ0 i) zero_le_one, min_le_right _ _⟩, fun x hx => ?_⟩
        by_cases hge1 : ∃ i : {i // i ∈ s}, x ∈ closedBall (c i.1) (r i.1) ∧ 1 ≤ β i
        · rcases hge1 with ⟨i₀, hi₀, hb₀⟩
          calc (1 : ℝ) = if x ∈ closedBall (c i₀.1) (r i₀.1) then β' i₀ else 0 := by
                simp [hi₀, β', min_eq_right hb₀]
            _ ≤ ∑ i : {i // i ∈ s}, if x ∈ closedBall (c i.1) (r i.1) then β' i else 0 :=
                Finset.single_le_sum
                  (f := fun i : {i // i ∈ s} => if x ∈ closedBall (c i.1) (r i.1) then β' i else 0)
                  (fun i _ => by split_ifs <;> [exact le_min (hβ0 i) zero_le_one; exact le_rfl])
                  (Finset.mem_univ i₀)
        · push Not at hge1
          have heq : (∑ i : {i // i ∈ s}, if x ∈ closedBall (c i.1) (r i.1) then β' i else 0) =
              ∑ i : {i // i ∈ s}, if x ∈ closedBall (c i.1) (r i.1) then β i else 0 :=
            Finset.sum_congr rfl fun i _ => by split_ifs with hx' <;> [exact min_eq_left (hge1 i hx').le; rfl]
          rw [heq]; exact hβcov x hx
      exact (hαmin hβ'Wc).trans
        (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (min_le_left _ _) (hb i.1))
    -- If some α i₀ = 0, reduce by erasing i₀
    by_cases hzero : ∃ i₀ : {i // i ∈ s}, α i₀ = 0
    · rcases hzero with ⟨i₀, hi₀⟩
      let s' := s.erase i₀.1
      have hs'lt : s'.card < n := hs ▸ Finset.card_erase_lt_of_mem i₀.2
      let a₂ : ι → ℝ := fun i => if h : i ∈ s then α ⟨i, h⟩ else 0
      have ha₂0 : ∀ i ∈ s', 0 ≤ a₂ i := fun i hi => by
        have his : i ∈ s := Finset.mem_of_mem_erase hi
        simp only [a₂, his, ↓reduceDIte]
        exact (hαWc.1 ⟨i, his⟩).1
      have hcov₂ : ∀ x ∈ E, 1 ≤ ∑ i ∈ s', if x ∈ closedBall (c i) (r i) then a₂ i else 0 := by
        intro x hx
        have h1 := hαWc.2 x hx
        have heq : (∑ i : {i // i ∈ s}, if x ∈ closedBall (c i.1) (r i.1) then α i else 0) =
            ∑ i ∈ s, if x ∈ closedBall (c i) (r i) then a₂ i else 0 := by
          rw [← Finset.sum_coe_sort s (fun i => if x ∈ closedBall (c i) (r i) then a₂ i else 0)]
          refine Finset.sum_congr rfl fun i _ => by simp [a₂, i.2]
        rw [heq] at h1
        have hsplit := Finset.add_sum_erase s (fun i => if x ∈ closedBall (c i) (r i) then a₂ i else 0) i₀.2
        have h0term : (if x ∈ closedBall (c i₀.1) (r i₀.1) then a₂ i₀.1 else 0) = 0 := by
          simp [a₂, i₀.2, hi₀]
        rw [h0term, zero_add] at hsplit
        change 1 ≤ ∑ i ∈ s.erase i₀.1, if x ∈ closedBall (c i) (r i) then a₂ i else 0
        rwa [hsplit]
      obtain ⟨t, hts', htdisj, htcov, htsum⟩ := ih s'.card hs'lt s' rfl E a₂ ha₂0 hcov₂
      refine ⟨t, hts'.trans (Finset.erase_subset _ _), htdisj, htcov, ?_⟩
      have hsum_eq : ∑ i ∈ s', a₂ i * b i = ψ α := by
        have hsplit := Finset.add_sum_erase s (fun i => a₂ i * b i) i₀.2
        have h0t : a₂ i₀.1 * b i₀.1 = 0 := by simp [a₂, i₀.2, hi₀]
        rw [h0t, zero_add] at hsplit
        change ∑ i ∈ s.erase i₀.1, a₂ i * b i = ψ α
        rw [hsplit, ← Finset.sum_coe_sort s (fun i => a₂ i * b i)]
        exact Finset.sum_congr rfl fun i _ => by simp [a₂, i.2]
      linarith
    -- Now α i > 0 for all i
    push Not at hzero
    have hαpos : ∀ i : {i // i ∈ s}, 0 < α i := fun i => lt_of_le_of_ne (hαWc.1 i).1 (Ne.symm (hzero i))
    -- Pick i₁ ∈ s maximizing radius r i₁
    obtain ⟨i₁, hi₁s, hi₁max⟩ := s.exists_max_image r hsne
    let j₁ : {i // i ∈ s} := ⟨i₁, hi₁s⟩
    -- Lemma T12: b i₁ / 2 ≤ ∑_{i ∈ I} α i * b i
    let I : Finset {i // i ∈ s} := Finset.univ.filter (fun i => (closedBall (c i.1) (r i.1) ∩ closedBall (c i₁) (r i₁)).Nonempty)
    have hT12 : b i₁ / 2 ≤ ∑ i ∈ I, α i * b i.1 := by
      by_cases hhalf : (1 / 2 : ℝ) ≤ α j₁
      · have hj₁I : j₁ ∈ I := by
          simp only [I, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨c i₁, mem_closedBall_self (hr i₁), mem_closedBall_self (hr i₁)⟩
        calc b i₁ / 2 = (1 / 2) * b i₁ := by ring
          _ ≤ α j₁ * b i₁ := mul_le_mul_of_nonneg_right hhalf (hb i₁)
          _ ≤ ∑ i ∈ I, α i * b i.1 :=
              Finset.single_le_sum (fun i _ => mul_nonneg (hαWc.1 i).1 (hb i.1)) hj₁I
      · push Not at hhalf
        let h : ℝ := α j₁ / 2
        have hhpos : 0 < h := half_pos (hαpos j₁)
        let αt : {i // i ∈ s} → ℝ := fun i =>
          if i = j₁ then α i - h
          else if i ∈ I then α i * (1 + 2 * h)
          else α i
        have hαt0 : ∀ i, 0 ≤ αt i := by
          intro i; dsimp [αt]
          split_ifs with h1
          · subst h1; dsimp [h]; linarith [hαpos j₁]
          · exact mul_nonneg (hαWc.1 i).1 (by linarith)
          · exact (hαWc.1 i).1
        have hαtcov : ∀ x ∈ E, 1 ≤ ∑ i : {i // i ∈ s}, if x ∈ closedBall (c i.1) (r i.1) then αt i else 0 := by
          intro x hx
          by_cases hxB : x ∈ closedBall (c i₁) (r i₁)
          · have hbase := hαWc.2 x hx
            have hj₁_eq : (if x ∈ closedBall (c j₁.1) (r j₁.1) then α j₁ else 0) = α j₁ := if_pos hxB
            have hj₁_eq' : (if x ∈ closedBall (c j₁.1) (r j₁.1) then αt j₁ else 0) = α j₁ - h := by
              rw [if_pos hxB]; simp [αt]
            have hrest_ge : 1 - α j₁ ≤ ∑ i ∈ Finset.univ.erase j₁,
                if x ∈ closedBall (c i.1) (r i.1) then α i else 0 := by
              have hsp := Finset.add_sum_erase Finset.univ
                (fun i : {i // i ∈ s} => if x ∈ closedBall (c i.1) (r i.1) then α i else 0) (Finset.mem_univ j₁)
              rw [hj₁_eq] at hsp; linarith
            have hsp' := Finset.add_sum_erase Finset.univ
              (fun i : {i // i ∈ s} => if x ∈ closedBall (c i.1) (r i.1) then αt i else 0) (Finset.mem_univ j₁)
            rw [← hsp', hj₁_eq']
            have hrest_eq : ∑ i ∈ Finset.univ.erase j₁, (if x ∈ closedBall (c i.1) (r i.1) then αt i else 0) =
                (1 + 2 * h) * ∑ i ∈ Finset.univ.erase j₁, (if x ∈ closedBall (c i.1) (r i.1) then α i else 0) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun i hi => ?_
              have hne : i ≠ j₁ := Finset.ne_of_mem_erase hi
              split_ifs with hxi
              · have hiI : i ∈ I := by
                  simp only [I, Finset.mem_filter, Finset.mem_univ, true_and]
                  exact ⟨x, hxi, hxB⟩
                simp [αt, hne, hiI, mul_comm]
              · ring
            rw [hrest_eq]
            nlinarith
          · refine (hαWc.2 x hx).trans (Finset.sum_le_sum fun i _ => ?_)
            split_ifs with hxi
            · have hne : i ≠ j₁ := fun e => by subst e; exact hxB hxi
              dsimp [αt]; rw [if_neg hne]
              split_ifs
              · nlinarith [(hαWc.1 i).1]
              · exact le_rfl
            · exact le_rfl
        have hmin := hαmin_W αt hαt0 hαtcov
        have hdiff : 0 ≤ ∑ i : {i // i ∈ s}, (αt i - α i) * b i.1 := by
          simp_rw [sub_mul, Finset.sum_sub_distrib]
          exact sub_nonneg.mpr hmin
        have hterm : ∀ i : {i // i ∈ s}, (αt i - α i) * b i.1 =
            if i = j₁ then -h * b i₁
            else if i ∈ I then 2 * h * (α i * b i.1)
            else 0 := by
          intro i; dsimp [αt]
          split_ifs with h1 h2
          · subst h1; ring
          · ring
          · ring
        simp_rw [hterm] at hdiff
        have hsp := Finset.add_sum_erase Finset.univ
          (fun i : {i // i ∈ s} => if i = j₁ then -h * b i₁ else if i ∈ I then 2 * h * (α i * b i.1) else 0)
          (Finset.mem_univ j₁)
        rw [← hsp, if_pos rfl] at hdiff
        have hsum2 : ∑ i ∈ Finset.univ.erase j₁,
            (if i = j₁ then -h * b i₁ else if i ∈ I then 2 * h * (α i * b i.1) else 0) ≤
            2 * h * ∑ i ∈ I, α i * b i.1 := by
          rw [Finset.mul_sum]
          calc ∑ i ∈ Finset.univ.erase j₁,
                (if i = j₁ then -h * b i₁ else if i ∈ I then 2 * h * (α i * b i.1) else 0)
              = ∑ i ∈ (Finset.univ.erase j₁).filter (· ∈ I), 2 * h * (α i * b i.1) := by
                rw [Finset.sum_filter]
                refine Finset.sum_congr rfl fun i hi => by simp [Finset.ne_of_mem_erase hi]
            _ ≤ ∑ i ∈ I, 2 * h * (α i * b i.1) :=
                Finset.sum_le_sum_of_subset_of_nonneg (fun i hi => (Finset.mem_filter.mp hi).2)
                  (fun i _ _ => mul_nonneg (by linarith) (mul_nonneg (hαWc.1 i).1 (hb i.1)))
        nlinarith
    -- Every ball in I is contained in 3 * B_{i₁}
    have hI_sub : ∀ i ∈ I, closedBall (c i.1) (r i.1) ⊆ closedBall (c i₁) (3 * r i₁) := by
      intro i hi y hy
      rcases (Finset.mem_filter.mp hi).2 with ⟨z, hzi, hzi₁⟩
      have hri : r i.1 ≤ r i₁ := hi₁max i.1 i.2
      rw [mem_closedBall] at hy hzi hzi₁ ⊢
      calc dist y (c i₁) ≤ dist y (c i.1) + dist (c i.1) (c i₁) := dist_triangle _ _ _
        _ ≤ dist y (c i.1) + (dist (c i.1) z + dist z (c i₁)) := by gcongr; exact dist_triangle _ _ _
        _ = dist y (c i.1) + (dist z (c i.1) + dist z (c i₁)) := by rw [dist_comm (c i.1) z]
        _ ≤ r i.1 + (r i.1 + r i₁) := add_le_add hy (add_le_add hzi hzi₁)
        _ ≤ 3 * r i₁ := by linarith
    -- Split into E \ 3 B_{i₁} empty vs nonempty
    let E' := E \ closedBall (c i₁) (3 * r i₁)
    by_cases hE' : E' = ∅
    · refine ⟨{i₁}, Finset.singleton_subset_iff.mpr hi₁s, by simp, ?_, ?_⟩
      · simp only [Finset.mem_singleton, iUnion_iUnion_eq_left]
        exact sdiff_eq_empty.mp hE'
      · simp only [Finset.sum_singleton]
        have hI_le : ∑ i ∈ I, α i * b i.1 ≤ ψ α :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ I)
            (fun i _ _ => mul_nonneg (hαWc.1 i).1 (hb i.1))
        linarith
    · let s' : Finset ι := s.filter (fun i => Disjoint (closedBall (c i) (r i)) (closedBall (c i₁) (r i₁)))
      have hi₁_not_s' : i₁ ∉ s' := by
        intro hm
        have hd := (Finset.mem_filter.mp hm).2
        exact Set.disjoint_left.mp hd (mem_closedBall_self (hr i₁)) (mem_closedBall_self (hr i₁))
      have hs'lt : s'.card < n := by
        rw [← hs]
        exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
          ⟨Finset.filter_subset _ _, fun e => hi₁_not_s' (e ▸ hi₁s)⟩)
      let a₂ : ι → ℝ := fun i => if h : i ∈ s then α ⟨i, h⟩ else 0
      have ha₂0 : ∀ i ∈ s', 0 ≤ a₂ i := fun i hi => by
        have his : i ∈ s := (Finset.mem_filter.mp hi).1
        simp [a₂, his, (hαWc.1 ⟨i, his⟩).1]
      have hcov' : ∀ x ∈ E', 1 ≤ ∑ i ∈ s', if x ∈ closedBall (c i) (r i) then a₂ i else 0 := by
        intro x hx
        have h1 := hαWc.2 x hx.1
        have heq : (∑ i : {i // i ∈ s}, if x ∈ closedBall (c i.1) (r i.1) then α i else 0) =
            ∑ i ∈ s', if x ∈ closedBall (c i) (r i) then a₂ i else 0 := by
          rw [Finset.sum_filter, ← Finset.sum_coe_sort s]
          refine Finset.sum_congr rfl fun i _ => ?_
          by_cases hd : Disjoint (closedBall (c i.1) (r i.1)) (closedBall (c i₁) (r i₁))
          · simp [hd, a₂, i.2]
          · have hiI : i ∈ I := by
              simp only [I, Finset.mem_filter, Finset.mem_univ, true_and]
              exact not_disjoint_iff_nonempty_inter.mp hd
            have hxni : x ∉ closedBall (c i.1) (r i.1) := fun hxi => hx.2 (hI_sub i hiI hxi)
            simp [hd, hxni]
        linarith
      obtain ⟨t', ht's', ht'disj, ht'cov, ht'sum⟩ := ih s'.card hs'lt s' rfl E' a₂ ha₂0 hcov'
      refine ⟨insert i₁ t', Finset.insert_subset hi₁s (ht's'.trans (Finset.filter_subset _ _)), ?_, ?_, ?_⟩
      · rw [Finset.coe_insert]
        refine Set.pairwiseDisjoint_insert.mpr ⟨ht'disj, fun i hi _ => ?_⟩
        exact (Finset.mem_filter.mp (ht's' hi)).2.symm
      · intro x hx
        by_cases hx3 : x ∈ closedBall (c i₁) (3 * r i₁)
        · exact mem_iUnion₂.mpr ⟨i₁, Finset.mem_insert_self i₁ t', hx3⟩
        · rcases mem_iUnion₂.mp (ht'cov ⟨hx, hx3⟩) with ⟨i, hit', hxi⟩
          exact mem_iUnion₂.mpr ⟨i, Finset.mem_insert_of_mem hit', hxi⟩
      · have hi₁_not_t' : i₁ ∉ t' := fun h => hi₁_not_s' (ht's' h)
        rw [Finset.sum_insert hi₁_not_t']
        have hsum_split : (∑ i ∈ I, α i * b i.1) + (∑ i ∈ s', a₂ i * b i) = ψ α := by
          have hs'_eq : ∑ i ∈ s', a₂ i * b i = ∑ i ∈ Iᶜ, α i * b i.1 := by
            have hIc : Iᶜ = Finset.univ.filter (fun i : {i // i ∈ s} =>
                Disjoint (closedBall (c i.1) (r i.1)) (closedBall (c i₁) (r i₁))) := by
              ext i
              simp [I, Set.disjoint_iff_inter_eq_empty, Set.not_nonempty_iff_eq_empty]
            rw [hIc, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_coe_sort s]
            refine Finset.sum_congr rfl fun i _ => by simp [a₂, i.2]
          rw [hs'_eq, Finset.sum_add_sum_compl]
        linarith

lemma nazarov_countable {X : Type*} [MetricSpace X]
    (c : ℕ → X) (r : ℕ → ℝ) (hr : ∀ i, 0 ≤ r i)
    (a b : ℕ → ℝ≥0∞) (E : Set X)
    (hcov : ∀ x ∈ E, 1 ≤ ∑' i, (closedBall (c i) (r i)).indicator (fun _ => a i) x) :
    ∃ (ι : Type) (_ : Countable ι) (idx : ι → ℕ),
      (∀ j : ι, a (idx j) ≠ 0) ∧
      E ⊆ ⋃ j : ι, closedBall (c (idx j)) (3 * r (idx j)) ∧
      (∑' j : ι, b (idx j)) ≤ 8 * ∑' i, a i * b i := by
  classical
  set M := ∑' i, a i * b i
  by_cases hMT : M = ⊤
  · refine ⟨{i : ℕ // a i ≠ 0}, inferInstance, Subtype.val, fun j => j.2, ?_, by rw [hMT, ENNReal.mul_top (by norm_num)]; exact le_top⟩
    intro x hx
    have h1 := hcov x hx
    by_contra hnone
    simp only [mem_iUnion, not_exists] at hnone
    have h0 : ∀ i, (closedBall (c i) (r i)).indicator (fun _ => a i) x = 0 := by
      intro i
      by_cases ha0 : a i = 0
      · simp [ha0]
      · have hni : x ∉ closedBall (c i) (r i) := fun hxi =>
          hnone ⟨i, ha0⟩ (closedBall_subset_closedBall (by linarith [hr i]) hxi)
        simp [hni]
    simp [h0] at h1
  by_cases hM0 : M = 0
  · have hterm0 : ∀ i, a i = 0 ∨ b i = 0 := fun i => mul_eq_zero.mp (ENNReal.tsum_eq_zero.mp hM0 i)
    refine ⟨{i : ℕ // a i ≠ 0}, inferInstance, Subtype.val, fun j => j.2, ?_, ?_⟩
    · intro x hx
      have h1 := hcov x hx
      by_contra hnone
      simp only [mem_iUnion, not_exists] at hnone
      have h0 : ∀ i, (closedBall (c i) (r i)).indicator (fun _ => a i) x = 0 := by
        intro i
        by_cases ha0 : a i = 0
        · simp [ha0]
        · have hni : x ∉ closedBall (c i) (r i) := fun hxi =>
            hnone ⟨i, ha0⟩ (closedBall_subset_closedBall (by linarith [hr i]) hxi)
          simp [hni]
      simp [h0] at h1
    · have hb0 : ∀ j : {i : ℕ // a i ≠ 0}, b j.1 = 0 := fun j =>
        (hterm0 j.1).resolve_left j.2
      simp [hb0]
  -- Case 0 < M < ⊤
  have hMpos : 0 < M := pos_iff_ne_zero.mpr hM0
  -- Replace a i by min (a i) 1 and zero out b i where a i = 0
  let a' : ℕ → ℝ≥0∞ := fun i => min (a i) 1
  let b' : ℕ → ℝ≥0∞ := fun i => if a i = 0 then 0 else b i
  have ha'_le : ∀ i, a' i ≤ a i := fun i => min_le_left _ _
  have ha'_le1 : ∀ i, a' i ≤ 1 := fun i => min_le_right _ _
  have ha'_neT : ∀ i, a' i ≠ ⊤ := fun i => ne_top_of_le_ne_top ENNReal.one_ne_top (ha'_le1 i)
  have hb'_neT : ∀ i, b' i ≠ ⊤ := by
    intro i; dsimp [b']
    split_ifs with h0
    · exact ENNReal.zero_ne_top
    · intro hbT
      have : a i * b i = ⊤ := by rw [hbT, ENNReal.mul_top h0]
      exact hMT (top_unique (this ▸ ENNReal.le_tsum i))
  have hcov' : ∀ x ∈ E, 1 ≤ ∑' i, (closedBall (c i) (r i)).indicator (fun _ => a' i) x := by
    intro x hx
    by_cases hbig : ∃ i, x ∈ closedBall (c i) (r i) ∧ 1 ≤ a i
    · rcases hbig with ⟨i, hxi, hai⟩
      calc (1 : ℝ≥0∞) = (closedBall (c i) (r i)).indicator (fun _ => a' i) x := by
            simp [hxi, a', min_eq_right hai]
        _ ≤ ∑' j, (closedBall (c j) (r j)).indicator (fun _ => a' j) x := ENNReal.le_tsum i
    · push Not at hbig
      refine (hcov x hx).trans (ENNReal.tsum_le_tsum fun i => ?_)
      by_cases hxi : x ∈ closedBall (c i) (r i)
      · simp [hxi, a', min_eq_left (hbig i hxi).le]
      · simp [hxi]
  have hab'_le : ∀ i, a' i * b' i ≤ a i * b i := by
    intro i; dsimp [b']
    split_ifs with h0
    · simp [h0]
    · gcongr; exact ha'_le i
  -- Choose strictly increasing N : ℕ → ℕ with N 0 = 0 and tail from N k ≤ 4⁻¹^k * M
  have hexN : ∀ k : ℕ, ∃ m : ℕ, (∑' i, if m ≤ i then a i * b i else 0) ≤ (4⁻¹ : ℝ≥0∞) ^ k * M := by
    intro k
    have hpos : 0 < (4⁻¹ : ℝ≥0∞) ^ k * M := ENNReal.mul_pos (ENNReal.pow_pos (by simp) _).ne' hM0
    have ht : Tendsto (fun m : ℕ => ∑ i ∈ Finset.range m, a i * b i) atTop (𝓝 M) :=
      ENNReal.summable.hasSum.tendsto_sum_nat
    have hlt : M - (4⁻¹ : ℝ≥0∞) ^ k * M < M := ENNReal.sub_lt_self hMT hM0 hpos.ne'
    obtain ⟨m, hm⟩ := (ht.eventually (lt_mem_nhds hlt)).exists
    refine ⟨m, ?_⟩
    have hsplit : M = (∑ i ∈ Finset.range m, a i * b i) + ∑' i, if m ≤ i then a i * b i else 0 := by
      have h1 := enn_tsum_split_finset (Finset.range m) (fun i => a i * b i)
      change (∑' i, a i * b i) = _
      rw [h1]; congr 1
      change (∑' i : ↑((Finset.range m : Set ℕ)ᶜ), a i.1 * b i.1) = _
      rw [tsum_subtype (s := (Finset.range m : Set ℕ)ᶜ) (fun i => a i * b i)]
      refine tsum_congr fun i => ?_
      by_cases hi : m ≤ i
      · simp [Set.indicator, hi]
      · simp [Set.indicator, hi]
    have hfinm : (∑ i ∈ Finset.range m, a i * b i) ≠ ⊤ :=
      ne_top_of_le_ne_top hMT (hsplit ▸ le_self_add)
    have hle1 : M ≤ (∑ i ∈ Finset.range m, a i * b i) + (4⁻¹ : ℝ≥0∞) ^ k * M :=
      tsub_le_iff_right.mp hm.le
    conv_lhs at hle1 => rw [hsplit]
    exact (ENNReal.add_le_add_iff_left hfinm).mp hle1
  let N : ℕ → ℕ := Nat.rec 0 (fun k prev => max (prev + 1) (hexN (k + 1)).choose)
  have hN0 : N 0 = 0 := rfl
  have hNmono : StrictMono N := strictMono_nat_of_lt_succ fun k => by
    show N k < max (N k + 1) _
    omega
  have hNblock : ∀ k : ℕ, ∑ i ∈ Finset.Ico (N k) (N (k + 1)), a' i * b' i ≤ (4⁻¹ : ℝ≥0∞) ^ k * M := by
    intro k
    cases k with
    | zero =>
      simp only [pow_zero, one_mul]
      calc ∑ i ∈ Finset.Ico (N 0) (N 1), a' i * b' i
          ≤ ∑ i ∈ Finset.Ico (N 0) (N 1), a i * b i := Finset.sum_le_sum fun i _ => hab'_le i
        _ ≤ M := ENNReal.sum_le_tsum _
    | succ k =>
      have hge : (hexN (k + 1)).choose ≤ N (k + 1) := le_max_right _ _
      calc ∑ i ∈ Finset.Ico (N (k + 1)) (N (k + 2)), a' i * b' i
          ≤ ∑ i ∈ Finset.Ico (N (k + 1)) (N (k + 2)), if (hexN (k + 1)).choose ≤ i then a i * b i else 0 :=
            Finset.sum_le_sum fun i hi => by
              rw [if_pos (hge.trans (Finset.mem_Ico.mp hi).1)]
              exact hab'_le i
        _ ≤ ∑' i, if (hexN (k + 1)).choose ≤ i then a i * b i else 0 := ENNReal.sum_le_tsum _
        _ ≤ (4⁻¹ : ℝ≥0∞) ^ (k + 1) * M := (hexN (k + 1)).choose_spec
  -- Partition E into E_k
  let E_k : ℕ → Set X := fun k =>
    {x ∈ E | 1 ≤ ∑ i ∈ Finset.Ico (N k) (N (k + 1)),
      (closedBall (c i) (r i)).indicator (fun _ => (2 : ℝ≥0∞) ^ (k + 1) * a' i) x}
  have hE_cov : E ⊆ ⋃ k, E_k k := by
    intro x hx
    by_contra hnone
    simp only [mem_iUnion, not_exists] at hnone
    have hlt_k : ∀ k, (∑ i ∈ Finset.Ico (N k) (N (k + 1)),
        (closedBall (c i) (r i)).indicator (fun _ => a' i) x) < (2⁻¹ : ℝ≥0∞) ^ (k + 1) := by
      intro k
      have hnk : ¬ (1 ≤ ∑ i ∈ Finset.Ico (N k) (N (k + 1)),
          (closedBall (c i) (r i)).indicator (fun _ => (2 : ℝ≥0∞) ^ (k + 1) * a' i) x) :=
        fun h => hnone k ⟨hx, h⟩
      push Not at hnk
      have hfac : (∑ i ∈ Finset.Ico (N k) (N (k + 1)),
          (closedBall (c i) (r i)).indicator (fun _ => (2 : ℝ≥0∞) ^ (k + 1) * a' i) x) =
          (2 : ℝ≥0∞) ^ (k + 1) * ∑ i ∈ Finset.Ico (N k) (N (k + 1)),
            (closedBall (c i) (r i)).indicator (fun _ => a' i) x := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by
          by_cases hxi : x ∈ closedBall (c i) (r i) <;> simp [hxi]
      rw [hfac] at hnk
      have h20 : (2 : ℝ≥0∞) ^ (k + 1) ≠ 0 := by positivity
      have h2T : (2 : ℝ≥0∞) ^ (k + 1) ≠ ⊤ := ENNReal.pow_ne_top (by norm_num)
      rw [← ENNReal.mul_lt_mul_iff_right h20 h2T, ← mul_pow, enn_two_mul_inv_two, one_pow]
      exact hnk
    have hsum_eq : (∑' i, (closedBall (c i) (r i)).indicator (fun _ => a' i) x) =
        ∑' k, ∑ i ∈ Finset.Ico (N k) (N (k + 1)),
          (closedBall (c i) (r i)).indicator (fun _ => a' i) x := by
      have hbij : ∀ i : ℕ, ∃! k : ℕ, i ∈ Finset.Ico (N k) (N (k + 1)) := by
        intro i
        have hex' : ∃ k, i < N (k + 1) := ⟨i, lt_of_le_of_lt (hNmono.id_le i) (hNmono (Nat.lt_succ_self i))⟩
        let k := Nat.find hex'
        have hk_le : N k ≤ i := by
          cases hk0 : k with
          | zero => rw [hN0]; exact Nat.zero_le i
          | succ m =>
            have hmin := Nat.find_min hex' (show m < k by omega)
            exact not_lt.mp hmin
        have hk_lt : i < N (k + 1) := Nat.find_spec hex'
        refine ⟨k, Finset.mem_Ico.mpr ⟨hk_le, hk_lt⟩, fun k' hk' => ?_⟩
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt' | hgt'
        · have h1 := (Finset.mem_Ico.mp hk').2
          have h2 := hNmono.monotone (show k' + 1 ≤ k by omega)
          omega
        · have h2 := hNmono.monotone (show k + 1 ≤ k' by omega)
          have h3 := (Finset.mem_Ico.mp hk').1
          omega
      rw [ENNReal.tsum_eq_iSup_sum]
      apply le_antisymm
      · refine iSup_le fun s => ?_
        obtain ⟨K, hK⟩ : ∃ K, ∀ i ∈ s, i < N K := by
          by_cases hs : s.Nonempty
          · obtain ⟨m, _, hm⟩ := s.exists_max_image id hs
            exact ⟨m + 1, fun i hi => lt_of_le_of_lt (hm i hi) (lt_of_le_of_lt (hNmono.id_le m) (hNmono (Nat.lt_succ_self m)))⟩
          · exact ⟨0, fun i hi => absurd ⟨i, hi⟩ hs⟩
        have hsub_u : s ⊆ (Finset.range K).biUnion (fun k => Finset.Ico (N k) (N (k + 1))) := by
          intro i hi
          obtain ⟨k, hk, _⟩ := hbij i
          refine Finset.mem_biUnion.mpr ⟨k, Finset.mem_range.mpr ?_, hk⟩
          by_contra hge; push Not at hge
          have := hNmono.monotone hge
          have := (Finset.mem_Ico.mp hk).1
          have := hK i hi
          omega
        calc ∑ i ∈ s, (closedBall (c i) (r i)).indicator (fun _ => a' i) x
            ≤ ∑ i ∈ (Finset.range K).biUnion (fun k => Finset.Ico (N k) (N (k + 1))),
                (closedBall (c i) (r i)).indicator (fun _ => a' i) x :=
              Finset.sum_le_sum_of_subset hsub_u
          _ = ∑ k ∈ Finset.range K, ∑ i ∈ Finset.Ico (N k) (N (k + 1)),
                (closedBall (c i) (r i)).indicator (fun _ => a' i) x := by
              refine Finset.sum_biUnion fun k₁ _ k₂ _ hne => Finset.disjoint_left.mpr fun i h1 h2 => ?_
              exact hne ((hbij i).unique h1 h2)
          _ ≤ ∑' k, ∑ i ∈ Finset.Ico (N k) (N (k + 1)),
                (closedBall (c i) (r i)).indicator (fun _ => a' i) x := ENNReal.sum_le_tsum _
      · rw [ENNReal.tsum_eq_iSup_sum]
        refine iSup_le fun S => ?_
        calc ∑ k ∈ S, ∑ i ∈ Finset.Ico (N k) (N (k + 1)),
              (closedBall (c i) (r i)).indicator (fun _ => a' i) x
            = ∑ i ∈ S.biUnion (fun k => Finset.Ico (N k) (N (k + 1))),
                (closedBall (c i) (r i)).indicator (fun _ => a' i) x := by
              symm
              refine Finset.sum_biUnion fun k₁ _ k₂ _ hne => Finset.disjoint_left.mpr fun i h1 h2 => ?_
              exact hne ((hbij i).unique h1 h2)
          _ ≤ ⨆ s : Finset ℕ, ∑ i ∈ s, (closedBall (c i) (r i)).indicator (fun _ => a' i) x :=
              le_iSup (fun s : Finset ℕ => ∑ i ∈ s, (closedBall (c i) (r i)).indicator (fun _ => a' i) x) _
    have hlt1 : (∑' k : ℕ, ∑ i ∈ Finset.Ico (N k) (N (k + 1)),
        (closedBall (c i) (r i)).indicator (fun _ => a' i) x) < 1 := by
      rw [← enn_tsum_inv_two_succ]
      have h0lt : (∑ i ∈ Finset.Ico (N 0) (N 1), (closedBall (c i) (r i)).indicator (fun _ => a' i) x) <
          (2⁻¹ : ℝ≥0∞) ^ 1 := hlt_k 0
      rw [ENNReal.tsum_eq_add_tsum_ite 0, ENNReal.tsum_eq_add_tsum_ite (f := fun k => (2⁻¹ : ℝ≥0∞) ^ (k + 1)) 0]
      have htail_le : (∑' k : ℕ, if k = 0 then 0 else ∑ i ∈ Finset.Ico (N k) (N (k + 1)),
            (closedBall (c i) (r i)).indicator (fun _ => a' i) x) ≤
          ∑' k : ℕ, if k = 0 then 0 else (2⁻¹ : ℝ≥0∞) ^ (k + 1) :=
        ENNReal.tsum_le_tsum fun k => by split_ifs <;> [exact le_rfl; exact (hlt_k k).le]
      have htail_fin : (∑' k : ℕ, if k = 0 then 0 else (2⁻¹ : ℝ≥0∞) ^ (k + 1)) ≠ ⊤ := by
        refine ne_top_of_le_ne_top ENNReal.one_ne_top ?_
        rw [← enn_tsum_inv_two_succ]
        exact ENNReal.tsum_le_tsum fun k => by split_ifs <;> [exact zero_le; exact le_rfl]
      exact ENNReal.add_lt_add_of_lt_of_le (by convert ne_top_of_le_ne_top htail_fin htail_le) h0lt (by convert htail_le)
    have h1 := hcov' x hx
    rw [hsum_eq] at h1
    exact hlt1.not_ge h1
  -- Apply nazarov_finite on each block (filtered to a i ≠ 0 so b' i = b i)
  have hblk : ∀ k : ℕ, ∃ t ⊆ (Finset.Ico (N k) (N (k + 1))).filter (fun i => a i ≠ 0),
      E_k k ⊆ ⋃ i ∈ t, closedBall (c i) (3 * r i) ∧
      ∑ i ∈ t, b i ≤ 2 * (2 : ℝ≥0∞) ^ (k + 1) * ((4⁻¹ : ℝ≥0∞) ^ k * M) := by
    intro k
    let sk := (Finset.Ico (N k) (N (k + 1))).filter (fun i => a i ≠ 0)
    let aR : ℕ → ℝ := fun i => ((2 : ℝ≥0∞) ^ (k + 1) * a' i).toReal
    let bR : ℕ → ℝ := fun i => (b' i).toReal
    have haR0 : ∀ i ∈ sk, 0 ≤ aR i := fun _ _ => ENNReal.toReal_nonneg
    have hbR0 : ∀ i, 0 ≤ bR i := fun _ => ENNReal.toReal_nonneg
    have ha'f : ∀ i, ((2 : ℝ≥0∞) ^ (k + 1) * a' i) ≠ ⊤ := fun i =>
      ENNReal.mul_ne_top (ENNReal.pow_ne_top (by norm_num)) (ha'_neT i)
    have hcovR : ∀ x ∈ E_k k, 1 ≤ ∑ i ∈ sk,
        if x ∈ closedBall (c i) (r i) then aR i else 0 := by
      intro x hx
      have h1 := hx.2
      have hsum_eq : (∑ i ∈ Finset.Ico (N k) (N (k + 1)),
          (closedBall (c i) (r i)).indicator (fun _ => (2 : ℝ≥0∞) ^ (k + 1) * a' i) x) =
          ∑ i ∈ sk, (closedBall (c i) (r i)).indicator (fun _ => (2 : ℝ≥0∞) ^ (k + 1) * a' i) x := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases ha0 : a i = 0
        · simp [ha0, a']
        · simp [ha0]
      rw [hsum_eq] at h1
      have hfin_sum : (∑ i ∈ sk,
          (closedBall (c i) (r i)).indicator (fun _ => (2 : ℝ≥0∞) ^ (k + 1) * a' i) x) ≠ ⊤ :=
        ENNReal.sum_ne_top.mpr fun i _ => by
          by_cases hxi : x ∈ closedBall (c i) (r i) <;> simp [hxi, ha'f i]
      have hto : (1 : ℝ) ≤ (∑ i ∈ sk,
          (closedBall (c i) (r i)).indicator (fun _ => (2 : ℝ≥0∞) ^ (k + 1) * a' i) x).toReal :=
        ENNReal.toReal_mono hfin_sum h1
      rw [ENNReal.toReal_sum (fun i _ => by by_cases hxi : x ∈ closedBall (c i) (r i) <;> simp [hxi, ha'f i])] at hto
      refine hto.trans_eq (Finset.sum_congr rfl fun i _ => ?_)
      by_cases hxi : x ∈ closedBall (c i) (r i) <;> simp [hxi, aR]
    obtain ⟨t, htsub, _, htcov, htsum⟩ :=
      nazarov_finite c r hr bR hbR0 sk.card sk rfl (E_k k) aR haR0 hcovR
    refine ⟨t, htsub, htcov, ?_⟩
    have ht_eq : ∑ i ∈ t, b i = ∑ i ∈ t, b' i :=
      Finset.sum_congr rfl fun i hi => by
        have hne0 : a i ≠ 0 := (Finset.mem_filter.mp (htsub hi)).2
        simp [b', hne0]
    rw [ht_eq]
    have htsum_enn : ∑ i ∈ t, b' i ≤ 2 * ∑ i ∈ sk, ((2 : ℝ≥0∞) ^ (k + 1) * a' i) * b' i := by
      have hL : ∑ i ∈ t, b' i = ENNReal.ofReal (∑ i ∈ t, bR i) := by
        rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => hbR0 i)]
        exact Finset.sum_congr rfl fun i _ => (ENNReal.ofReal_toReal (hb'_neT i)).symm
      have hR : 2 * ∑ i ∈ sk, ((2 : ℝ≥0∞) ^ (k + 1) * a' i) * b' i =
          ENNReal.ofReal (2 * ∑ i ∈ sk, aR i * bR i) := by
        rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat,
          ENNReal.ofReal_sum_of_nonneg (fun i _ => mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)]
        congr 1; refine Finset.sum_congr rfl fun i _ => ?_
        rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg,
          ENNReal.ofReal_toReal (ha'f i), ENNReal.ofReal_toReal (hb'_neT i)]
      rw [hL, hR]
      exact ENNReal.ofReal_le_ofReal htsum
    refine htsum_enn.trans ?_
    have hsub_le : ∑ i ∈ sk, ((2 : ℝ≥0∞) ^ (k + 1) * a' i) * b' i ≤
        ∑ i ∈ Finset.Ico (N k) (N (k + 1)), ((2 : ℝ≥0∞) ^ (k + 1) * a' i) * b' i :=
      Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    refine (mul_le_mul_right hsub_le 2).trans ?_
    have hfac : ∑ i ∈ Finset.Ico (N k) (N (k + 1)), ((2 : ℝ≥0∞) ^ (k + 1) * a' i) * b' i =
        (2 : ℝ≥0∞) ^ (k + 1) * ∑ i ∈ Finset.Ico (N k) (N (k + 1)), a' i * b' i := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => mul_assoc _ _ _
    rw [hfac, ← mul_assoc]
    gcongr; exact hNblock k
  choose t htsub htcov htsum using hblk
  refine ⟨Σ k : ℕ, {i : ℕ // i ∈ t k}, inferInstance, fun p => p.2.1,
    fun p => (Finset.mem_filter.mp (htsub p.1 p.2.2)).2, ?_, ?_⟩
  · intro x hx
    rcases mem_iUnion.mp (hE_cov hx) with ⟨k, hxk⟩
    rcases mem_iUnion₂.mp (htcov k hxk) with ⟨i, hit, hxi⟩
    exact mem_iUnion.mpr ⟨⟨k, ⟨i, hit⟩⟩, hxi⟩
  · change (∑' p : (k : ℕ) × {i : ℕ // i ∈ t k}, b p.2.1) ≤ 8 * M
    rw [ENNReal.tsum_sigma (f := fun (k : ℕ) (p : {i : ℕ // i ∈ t k}) => b p.1)]
    calc ∑' k : ℕ, ∑' p : {i : ℕ // i ∈ t k}, b p.1
        = ∑' k : ℕ, ∑ i ∈ t k, b i := by
          refine tsum_congr fun k => ?_
          rw [tsum_fintype, Finset.sum_coe_sort]
      _ ≤ ∑' k : ℕ, 2 * (2 : ℝ≥0∞) ^ (k + 1) * ((4⁻¹ : ℝ≥0∞) ^ k * M) := ENNReal.tsum_le_tsum htsum
      _ = ∑' k : ℕ, (4 * M) * (2⁻¹ : ℝ≥0∞) ^ k := by
          refine tsum_congr fun k => ?_
          have h24 : (2 : ℝ≥0∞) ^ k * (4⁻¹ : ℝ≥0∞) ^ k = (2⁻¹ : ℝ≥0∞) ^ k := by
            rw [← mul_pow]
            congr 1
            rw [show (4 : ℝ≥0∞) = 2 * 2 by norm_num, ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)),
              ← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
          calc 2 * (2 : ℝ≥0∞) ^ (k + 1) * ((4⁻¹ : ℝ≥0∞) ^ k * M)
              = 2 * (2 * (2 : ℝ≥0∞) ^ k) * ((4⁻¹ : ℝ≥0∞) ^ k * M) := by rw [pow_succ']
            _ = (4 * M) * ((2 : ℝ≥0∞) ^ k * (4⁻¹ : ℝ≥0∞) ^ k) := by ring
            _ = (4 * M) * (2⁻¹ : ℝ≥0∞) ^ k := by rw [h24]
      _ = (4 * M) * ∑' k : ℕ, (2⁻¹ : ℝ≥0∞) ^ k := ENNReal.tsum_mul_left
      _ = 8 * M := by
          rw [ENNReal.tsum_geometric, enn_one_sub_inv_two, inv_inv]; ring

/-! ### Part 5: Weighted Content Bound (Theorem T7 eq. 21) and Upper ≤ Weighted (Theorem T5) -/

lemma hContent_le_wIntδ {Y : Type*} [MetricSpace Y] {d : ℝ} (hd : 0 ≤ d)
    {δ : ℝ≥0∞} (hδT : δ ≠ ⊤) (E : Set Y) :
    hContent (6 * δ) d E ≤ 8 * (6 : ℝ≥0∞) ^ d * wIntδ δ d (E.indicator (fun _ => 1)) := by
  by_cases hE : E = ∅
  · subst hE
    have h0 : hContent (6 * δ) d (∅ : Set Y) = 0 := by
      rw [← nonpos_iff_eq_zero]
      exact iInf₂_le_of_le (fun _ => (∅ : Set Y)) (by simp) (iInf_le _ (by simp)) |> fun h =>
        h.trans (by simp)
    rw [h0]; exact zero_le
  obtain ⟨y₀, _⟩ := Set.nonempty_iff_ne_empty.mpr hE
  set C : ℝ≥0∞ := 8 * (6 : ℝ≥0∞) ^ d
  have hC0 : C ≠ 0 := (ENNReal.mul_pos (by norm_num) (ENNReal.rpow_pos (by norm_num) (by norm_num)).ne').ne'
  have hCT : C ≠ ⊤ := ENNReal.mul_ne_top (by norm_num) (ENNReal.rpow_ne_top_of_nonneg hd (by norm_num))
  rw [mul_comm C, ← ENNReal.div_le_iff_le_mul (Or.inl hC0) (Or.inl hCT)]
  refine le_iInf fun a => le_iInf fun A => le_iInf fun hcov => le_iInf fun hdiam => ?_
  rw [ENNReal.div_le_iff_le_mul (Or.inl hC0) (Or.inl hCT), mul_comm _ C]
  let c : ℕ → Y := fun i => if h : (A i).Nonempty then h.choose else y₀
  let r : ℕ → ℝ := fun i => if (A i).Nonempty then (ediam (A i)).toReal else 0
  have hr : ∀ i, 0 ≤ r i := fun i => by dsimp [r]; split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]
  let a' : ℕ → ℝ≥0∞ := fun i => if (A i).Nonempty then a i else 0
  let b : ℕ → ℝ≥0∞ := fun i => ⨆ _ : (A i).Nonempty, ediam (A i) ^ d
  have hA_sub : ∀ i, A i ⊆ closedBall (c i) (r i) := by
    intro i x hx
    have hne : (A i).Nonempty := ⟨x, hx⟩
    simp only [c, r, hne, ↓reduceDIte, ↓reduceIte, mem_closedBall]
    rw [dist_edist]
    exact ENNReal.toReal_mono (ne_top_of_le_ne_top hδT (hdiam i))
      (edist_le_ediam_of_mem hx hne.choose_spec)
  have hcovB : ∀ x ∈ E, 1 ≤ ∑' i, (closedBall (c i) (r i)).indicator (fun _ => a' i) x := by
    intro x hx
    have h1 := hcov x
    simp only [Set.indicator_of_mem hx] at h1
    refine h1.trans (ENNReal.tsum_le_tsum fun i => ?_)
    by_cases hxA : x ∈ A i
    · have hne : (A i).Nonempty := ⟨x, hxA⟩
      simp [hxA, hA_sub i hxA, a', hne]
    · simp [hxA]
  obtain ⟨ι, hcnt, idx, hidx_ne0, hEcov, hsumB⟩ := nazarov_countable c r hr a' b E hcovB
  have h3B_diam : ∀ i, ediam (closedBall (c i) (3 * r i)) ≤ 6 * ediam (A i) := by
    intro i
    by_cases hne : (A i).Nonempty
    · have hdT : ediam (A i) ≠ ⊤ := ne_top_of_le_ne_top hδT (hdiam i)
      calc ediam (closedBall (c i) (3 * r i))
          ≤ 2 * ENNReal.ofReal (3 * r i) := ediam_closedBall_le (c i) (by linarith [hr i])
        _ = 2 * (3 * ENNReal.ofReal (r i)) := by
            rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
        _ = 6 * ediam (A i) := by
            simp only [r, hne, ↓reduceIte, ENNReal.ofReal_toReal hdT]
            ring
    · simp only [r, hne, ↓reduceIte, mul_zero, closedBall_zero, ediam_singleton, zero_le]
  have h3B_le6δ : ∀ j : ι, ediam (closedBall (c (idx j)) (3 * r (idx j))) ≤ 6 * δ := fun j =>
    (h3B_diam (idx j)).trans (by gcongr; exact hdiam (idx j))
  have hstep1 := hContent_le_tsum_countable (6 * δ) d
    (fun j : ι => closedBall (c (idx j)) (3 * r (idx j))) hEcov h3B_le6δ
  refine hstep1.trans ?_
  have hterm : ∀ j : ι, (⨆ _ : (closedBall (c (idx j)) (3 * r (idx j))).Nonempty,
      ediam (closedBall (c (idx j)) (3 * r (idx j))) ^ d) ≤ (6 : ℝ≥0∞) ^ d * b (idx j) := by
    intro j
    have hne : (A (idx j)).Nonempty := by
      by_contra h0
      exact hidx_ne0 j (by simp [a', h0])
    refine iSup_le fun _ => ?_
    simp only [b, hne, ciSup_pos]
    calc ediam (closedBall (c (idx j)) (3 * r (idx j))) ^ d
        ≤ (6 * ediam (A (idx j))) ^ d := ENNReal.rpow_le_rpow (h3B_diam (idx j)) hd
      _ = (6 : ℝ≥0∞) ^ d * ediam (A (idx j)) ^ d := ENNReal.mul_rpow_of_nonneg _ _ hd
  calc (∑' j : ι, ⨆ _ : (closedBall (c (idx j)) (3 * r (idx j))).Nonempty,
          ediam (closedBall (c (idx j)) (3 * r (idx j))) ^ d)
      ≤ ∑' j : ι, (6 : ℝ≥0∞) ^ d * b (idx j) := ENNReal.tsum_le_tsum hterm
    _ = (6 : ℝ≥0∞) ^ d * ∑' j : ι, b (idx j) := ENNReal.tsum_mul_left
    _ ≤ (6 : ℝ≥0∞) ^ d * (8 * ∑' i, a' i * b i) := by gcongr
    _ = C * ∑' i, a' i * b i := by dsimp [C]; ring
    _ ≤ C * ∑' i, a i * b i := by
        gcongr with i
        dsimp [a']; split_ifs <;> [exact le_rfl; exact zero_le]

lemma upperIntegral_le_wInt_finite_support {Y : Type*} [MetricSpace Y] [MeasurableSpace Y]
    [BorelSpace Y] {d : ℝ} (hd : 0 ≤ d) {g : Y → ℝ≥0∞}
    (hsupp : μH[d] {y | 0 < g y} ≠ ⊤) :
    upperIntegral (μH[d]) g ≤ wInt d g := by
  classical
  by_cases hwT : wInt d g = ⊤
  · rw [hwT]; exact le_top
  let S : Set Y := {y | 0 < g y}
  let St : Set Y := toMeasurable (μH[d]) S
  have hSt_sub : S ⊆ St := subset_toMeasurable (μH[d]) S
  have hSt_meas : MeasurableSet St := measurableSet_toMeasurable (μH[d]) S
  have hSt_fin : μH[d] St ≠ ⊤ := by rwa [measure_toMeasurable]
  -- Apply hausdorff_density_bound to the metric space St
  have hSt_univ_fin : (μH[d] (Set.univ : Set St)) ≠ ⊤ := by
    have himg : μH[d] ((Subtype.val : St → Y) '' (Set.univ : Set St)) = μH[d] (Set.univ : Set St) :=
      isometry_subtype_coe.hausdorffMeasure_image (Or.inl hd) Set.univ
    rw [← himg, Subtype.coe_image_univ]
    exact hSt_fin
  -- Show upperIntegral ≤ (1 + ε) * (wInt d g + ε) for all ε > 0
  suffices hε_all : ∀ ε : ℝ≥0, 0 < ε →
      upperIntegral (μH[d]) g ≤ (1 + (ε : ℝ≥0∞)) * (wInt d g + (ε : ℝ≥0∞)) by
    have ht : Tendsto (fun ε : ℝ≥0 => (1 + (ε : ℝ≥0∞)) * (wInt d g + (ε : ℝ≥0∞)))
        (𝓝[>] 0) (𝓝 ((1 + 0) * (wInt d g + 0))) := by
      refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
      refine ENNReal.Tendsto.mul ?_ (Or.inl (by simp)) ?_ (Or.inr (by simp))
      · exact tendsto_const_nhds.add ENNReal.continuous_coe.continuousAt
      · exact tendsto_const_nhds.add ENNReal.continuous_coe.continuousAt
    simp only [add_zero, one_mul] at ht
    exact ge_of_tendsto ht (eventually_nhdsWithin_of_forall fun ε hε => hε_all ε hε)
  intro ε hε
  obtain ⟨E₀, hE₀_zero, hE₀_prop⟩ := hausdorff_density_bound (X := St) hd hSt_univ_fin hε
  let E : Set Y := Subtype.val '' E₀
  have hE_zero : μH[d] E = 0 := by
    rw [isometry_subtype_coe.hausdorffMeasure_image (Or.inl hd), hE₀_zero]
  let Et : Set Y := toMeasurable (μH[d]) E
  have hEt_sub : E ⊆ Et := subset_toMeasurable (μH[d]) E
  have hEt_meas : MeasurableSet Et := measurableSet_toMeasurable (μH[d]) E
  have hEt_zero : μH[d] Et = 0 := by rwa [measure_toMeasurable]
  let W : ℕ → Set Y := fun j =>
    {y ∈ St | ∀ F : Set Y, y ∈ F → F ⊆ closedBall y (1 / (j + 1 : ℝ)) →
      μH[d] (St ∩ F) ≤ (1 + (ε : ℝ≥0∞)) * ediam F ^ d}
  have hW_mono : Monotone W := by
    intro i j hij y hy
    refine ⟨hy.1, fun F hyF hFsub => hy.2 F hyF (hFsub.trans (closedBall_subset_closedBall ?_))⟩
    gcongr
  have hSt_cov : St ⊆ Et ∪ ⋃ j, W j := by
    intro y hySt
    by_cases hyE : (⟨y, hySt⟩ : St) ∈ E₀
    · exact Or.inl (hEt_sub ⟨⟨y, hySt⟩, hyE, rfl⟩)
    · obtain ⟨j, hj⟩ := hE₀_prop ⟨y, hySt⟩ hyE
      refine Or.inr (mem_iUnion.mpr ⟨j, hySt, fun F hyF hFsub => ?_⟩)
      let F' : Set St := Subtype.val ⁻¹' F
      have hyF' : (⟨y, hySt⟩ : St) ∈ F' := hyF
      have hF'sub : F' ⊆ closedBall (⟨y, hySt⟩ : St) (1 / (j + 1 : ℝ)) := by
        intro z hz; exact hFsub hz
      have h1 := hj F' hyF' hF'sub
      have himg : (Subtype.val : St → Y) '' F' = St ∩ F := by
        ext z; simp [F', and_comm]
      have hmeas_eq : μH[d] (St ∩ F) = μH[d] F' := by
        rw [← himg, isometry_subtype_coe.hausdorffMeasure_image (Or.inl hd)]
      have hdiam_le : ediam F' ≤ ediam F := by
        rw [← isometry_subtype_coe.ediam_image, himg]
        exact ediam_mono inter_subset_right
      rw [hmeas_eq]
      exact h1.trans (by gcongr)
  -- Now bound upperIntegral of (W j ∪ Et).indicator g for each j
  have hstep : ∀ j : ℕ, upperIntegral (μH[d]) ((W j ∪ Et).indicator g) ≤
      (1 + (ε : ℝ≥0∞)) * (wInt d g + (ε : ℝ≥0∞)) := by
    intro j
    have hj_pos : (0 : ℝ≥0∞) < ((j + 1 : ℝ≥0∞)⁻¹) :=
      ENNReal.inv_pos.mpr (by exact_mod_cast ENNReal.natCast_ne_top (j + 1))
    have hlt : wIntδ ((j + 1 : ℝ≥0∞)⁻¹) d g < wInt d g + (ε : ℝ≥0∞) :=
      (wIntδ_le_wInt hj_pos d g).trans_lt (ENNReal.lt_add_right hwT (ENNReal.coe_pos.mpr hε).ne')
    simp only [wIntδ, iInf_lt_iff] at hlt
    rcases hlt with ⟨a, A, hcov, hdiam, hsum⟩
    let B : ℕ → Set Y := fun k => closure (A k)
    let I : Set ℕ := {k | (W j ∩ B k).Nonempty}
    let hfun : Y → ℝ≥0∞ :=
      Et.indicator (fun _ => ⊤) +
        fun y => ∑' k : I, (St ∩ B k).indicator (fun _ => a k.1) y
    have hfun_meas : Measurable hfun := by
      refine (measurable_const.indicator hEt_meas).add ?_
      exact Measurable.tsum fun k =>
        measurable_const.indicator (hSt_meas.inter isClosed_closure.measurableSet)
    have hfun_ge : (W j ∪ Et).indicator g ≤ hfun := by
      intro y
      by_cases hyEt : y ∈ Et
      · simp [hfun, hyEt]
      · by_cases hyW : y ∈ W j
        · simp only [Set.indicator_of_mem (Set.mem_union_left Et hyW), hfun, Pi.add_apply,
            Set.indicator_of_notMem hyEt, zero_add]
          refine (hcov y).trans ?_
          have hsub_sum : (∑' k : ℕ, (A k).indicator (fun _ => a k) y) ≤
              ∑' k : I, (St ∩ B k).indicator (fun _ => a k.1) y := by
            rw [ENNReal.tsum_eq_iSup_sum]
            refine iSup_le fun s => ?_
            have hle_filt : ∑ k ∈ s, (A k).indicator (fun _ => a k) y ≤
                ∑ k ∈ s.filter (· ∈ I), (St ∩ B k).indicator (fun _ => a k) y := by
              rw [Finset.sum_filter]
              refine Finset.sum_le_sum fun k _ => ?_
              by_cases hyA : y ∈ A k
              · have hyB : y ∈ B k := subset_closure hyA
                have hkI : k ∈ I := ⟨y, hyW, hyB⟩
                simp [hyA, hkI, hyW.1, hyB]
              · simp [hyA]
            refine hle_filt.trans ?_
            let s' : Finset I := (s.filter (· ∈ I)).attach.map
              ⟨fun (p : {x // x ∈ s.filter (· ∈ I)}) => ⟨p.1, (Finset.mem_filter.mp p.2).2⟩,
                fun p q h => Subtype.ext (congrArg (Subtype.val : I → ℕ) h)⟩
            have hEq : ∑ k ∈ s.filter (· ∈ I), (St ∩ B k).indicator (fun _ => a k) y =
                ∑ k ∈ s', (St ∩ B k.1).indicator (fun _ => a k.1) y := by
              simp only [s', Finset.sum_map]
              exact (Finset.sum_attach (s.filter (· ∈ I))
                (fun k => (St ∩ B k).indicator (fun _ => a k) y)).symm
            rw [hEq]
            exact ENNReal.sum_le_tsum s'
          exact hsub_sum
        · simp [hyW, hyEt]
    refine (upperIntegral_le_lintegral hfun_meas hfun_ge).trans ?_
    dsimp only [hfun, Pi.add_apply]
    rw [lintegral_add_left (measurable_const.indicator hEt_meas),
      lintegral_indicator hEt_meas, setLIntegral_const, hEt_zero, mul_zero, zero_add,
      lintegral_tsum (fun k => (measurable_const.indicator (hSt_meas.inter isClosed_closure.measurableSet)).aemeasurable)]
    have hterm_le : ∀ k : I, ∫⁻ y, (St ∩ B k.1).indicator (fun _ => a k.1) y ∂μH[d] ≤
        (1 + (ε : ℝ≥0∞)) * (a k.1 * (⨆ _ : (A k.1).Nonempty, ediam (A k.1) ^ d)) := by
      intro k
      rw [lintegral_indicator (hSt_meas.inter isClosed_closure.measurableSet), setLIntegral_const]
      rcases k.2 with ⟨x, hxW, hxB⟩
      have hAne : (A k.1).Nonempty := by
        by_contra h0
        rw [not_nonempty_iff_eq_empty] at h0
        simp [B, h0] at hxB
      have hBdiam : ediam (B k.1) ≤ ((j + 1 : ℝ≥0∞)⁻¹) := by
        rw [ediam_closure]; exact hdiam k.1
      have hBball : B k.1 ⊆ closedBall x (1 / (j + 1 : ℝ)) := by
        intro z hz
        rw [mem_closedBall, dist_edist]
        have h1 : edist z x ≤ ((j + 1 : ℝ≥0∞)⁻¹) := (edist_le_ediam_of_mem hz hxB).trans hBdiam
        have hT : ((j + 1 : ℝ≥0∞)⁻¹) ≠ ⊤ := ENNReal.inv_ne_top.mpr (by positivity)
        calc (edist z x).toReal ≤ ((j + 1 : ℝ≥0∞)⁻¹).toReal := ENNReal.toReal_mono hT h1
          _ = 1 / (j + 1 : ℝ) := by
              rw [ENNReal.toReal_inv, one_div,
                ENNReal.toReal_add (ENNReal.natCast_ne_top j) ENNReal.one_ne_top,
                ENNReal.toReal_natCast, ENNReal.toReal_one]
      have hWbound := hxW.2 (B k.1) hxB hBball
      rw [ediam_closure] at hWbound
      simp only [hAne, ciSup_pos]
      calc a k.1 * μH[d] (St ∩ B k.1)
          ≤ a k.1 * ((1 + (ε : ℝ≥0∞)) * ediam (A k.1) ^ d) := by gcongr
        _ = (1 + (ε : ℝ≥0∞)) * (a k.1 * ediam (A k.1) ^ d) := by ring
    calc (∑' k : I, ∫⁻ y, (St ∩ B k.1).indicator (fun _ => a k.1) y ∂μH[d])
        ≤ ∑' k : I, (1 + (ε : ℝ≥0∞)) * (a k.1 * (⨆ _ : (A k.1).Nonempty, ediam (A k.1) ^ d)) :=
          ENNReal.tsum_le_tsum hterm_le
      _ = (1 + (ε : ℝ≥0∞)) * ∑' k : I, a k.1 * (⨆ _ : (A k.1).Nonempty, ediam (A k.1) ^ d) :=
          ENNReal.tsum_mul_left
      _ ≤ (1 + (ε : ℝ≥0∞)) * ∑' k : ℕ, a k * (⨆ _ : (A k).Nonempty, ediam (A k) ^ d) := by
          gcongr; exact ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective _
      _ ≤ (1 + (ε : ℝ≥0∞)) * (wInt d g + (ε : ℝ≥0∞)) := by gcongr
  have hmono_ind : Monotone (fun j : ℕ => (W j ∪ Et).indicator g) := fun i j hij y => by
    by_cases hy : y ∈ W i ∪ Et
    · have hy' : y ∈ W j ∪ Et := hy.elim (fun h => Or.inl (hW_mono hij h)) Or.inr
      simp [hy, hy']
    · simp [hy]
  have hg_le_sup : g ≤ fun y => ⨆ j : ℕ, (W j ∪ Et).indicator g y := by
    intro y
    by_cases hgy : g y = 0
    · simp [hgy]
    · have hyS : y ∈ S := pos_iff_ne_zero.mpr hgy
      rcases hSt_cov (hSt_sub hyS) with hyEt | hyW
      · refine le_iSup_of_le 0 ?_
        simp [Or.inr hyEt]
      · rcases mem_iUnion.mp hyW with ⟨j, hj⟩
        refine le_iSup_of_le j ?_
        simp [Or.inl hj]
  calc upperIntegral (μH[d]) g
      ≤ upperIntegral (μH[d]) (fun y => ⨆ j : ℕ, (W j ∪ Et).indicator g y) := upperIntegral_mono hg_le_sup
    _ ≤ ⨆ j : ℕ, upperIntegral (μH[d]) ((W j ∪ Et).indicator g) :=
        upperIntegral_iSup_mono (μH[d]) _ hmono_ind
    _ ≤ (1 + (ε : ℝ≥0∞)) * (wInt d g + (ε : ℝ≥0∞)) := iSup_le hstep

lemma upperIntegral_le_wInt {Y : Type*} [MetricSpace Y] [MeasurableSpace Y]
    [BorelSpace Y] {d : ℝ} (hd : 0 ≤ d) (g : Y → ℝ≥0∞) :
    upperIntegral (μH[d]) g ≤ wInt d g := by
  classical
  by_cases hwT : wInt d g = ⊤
  · rw [hwT]; exact le_top
  let E : ℕ → Set Y := fun n => {y | ((n + 1 : ℝ≥0∞)⁻¹) ≤ g y}
  -- Check whether every E n has finite μH[d]-measure
  by_cases hall : ∀ n : ℕ, μH[d] (E n) ≠ ⊤
  · -- Case 2: {g > 0} = ⋃ n, E n is σ-finite (and E is monotone!)
    have hE_mono : Monotone E := fun i j hij y hy =>
      le_trans (ENNReal.inv_le_inv.mpr (by exact_mod_cast Nat.add_le_add_right hij 1)) hy
    have hmono_ind : Monotone (fun n : ℕ => (E n).indicator g) := fun i j hij y => by
      by_cases hy : y ∈ E i
      · simp [hy, hE_mono hij hy]
      · simp [hy]
    have hg_le : g ≤ fun y => ⨆ n : ℕ, (E n).indicator g y := by
      intro y
      by_cases h0 : g y = 0
      · simp [h0]
      · obtain ⟨n, hn⟩ := ENNReal.exists_inv_nat_lt h0
        have hyE : y ∈ E n := le_trans (by gcongr; norm_cast; omega) hn.le
        exact le_iSup_of_le n (by simp [hyE])
    calc upperIntegral (μH[d]) g
        ≤ upperIntegral (μH[d]) (fun y => ⨆ n : ℕ, (E n).indicator g y) := upperIntegral_mono hg_le
      _ ≤ ⨆ n : ℕ, upperIntegral (μH[d]) ((E n).indicator g) :=
          upperIntegral_iSup_mono (μH[d]) _ hmono_ind
      _ ≤ wInt d g := by
          refine iSup_le fun n => ?_
          have hsupp : μH[d] {y | 0 < (E n).indicator g y} ≠ ⊤ := by
            refine ne_top_of_le_ne_top (hall n) (measure_mono fun y hy => ?_)
            by_contra hny
            simp [hny] at hy
          exact (upperIntegral_le_wInt_finite_support hd hsupp).trans
            (wInt_mono_fun d (Set.indicator_le_self (E n) g))
  · -- Case 3: some E n has μH[d] (E n) = ⊤, contradicting wInt d g ≠ ⊤
    push Not at hall
    rcases hall with ⟨n, hn⟩
    exfalso
    set t : ℝ≥0∞ := ((n + 1 : ℝ≥0∞)⁻¹)
    have ht0 : t ≠ 0 := (ENNReal.inv_pos.mpr (by exact_mod_cast ENNReal.natCast_ne_top (n + 1))).ne'
    have htT : t ≠ ⊤ := ENNReal.inv_ne_top.mpr (by positivity)
    set C : ℝ≥0∞ := 8 * (6 : ℝ≥0∞) ^ d
    have hCT : C ≠ ⊤ := ENNReal.mul_ne_top (by norm_num) (ENNReal.rpow_ne_top_of_nonneg hd (by norm_num))
    -- Pick M > C * wInt d g / t
    obtain ⟨M, hM⟩ := ENNReal.exists_nat_gt (ENNReal.div_ne_top (ENNReal.mul_ne_top hCT hwT) ht0)
    have hsup : ⨆ k : ℕ, hContent ((k + 1 : ℝ≥0∞)⁻¹) d (E n) = ⊤ := by
      rw [← hausdorffMeasure_eq_iSup_nat]; exact hn
    have hltM : (M : ℝ≥0∞) < ⨆ k : ℕ, hContent ((k + 1 : ℝ≥0∞)⁻¹) d (E n) := by
      rw [hsup]; exact ENNReal.natCast_lt_top M
    obtain ⟨k, hk⟩ := lt_iSup_iff.mp hltM
    let δ : ℝ≥0∞ := ((k + 1 : ℝ≥0∞)⁻¹) / 6
    have hδ0 : 0 < δ := ENNReal.div_pos (ENNReal.inv_pos.mpr (by exact_mod_cast ENNReal.natCast_ne_top (k + 1))).ne' (by norm_num)
    have hδT : δ ≠ ⊤ := ENNReal.div_ne_top (ENNReal.inv_ne_top.mpr (by positivity)) (by norm_num)
    have h6δ : 6 * δ = ((k + 1 : ℝ≥0∞)⁻¹) := ENNReal.mul_div_cancel (by norm_num) (by norm_num)
    have h1 := hContent_le_wIntδ hd hδT (E n)
    rw [h6δ] at h1
    have h2 : t * wIntδ δ d ((E n).indicator (fun _ => 1)) ≤ wInt d g := by
      calc t * wIntδ δ d ((E n).indicator (fun _ => 1))
          ≤ wIntδ δ d (fun y => t * (E n).indicator (fun _ => 1) y) := wIntδ_const_mul δ d t ht0 htT _
        _ ≤ wIntδ δ d g := wIntδ_mono_fun δ d fun y => by
            by_cases hy : y ∈ E n
            · simp only [Set.indicator_of_mem hy, mul_one]; exact hy
            · simp [hy]
        _ ≤ wInt d g := wIntδ_le_wInt hδ0 d g
    have h3 : t * (M : ℝ≥0∞) ≤ C * wInt d g := by
      calc t * (M : ℝ≥0∞)
          ≤ t * hContent ((k + 1 : ℝ≥0∞)⁻¹) d (E n) := by gcongr
        _ ≤ t * (C * wIntδ δ d ((E n).indicator (fun _ => 1))) := by gcongr
        _ = C * (t * wIntδ δ d ((E n).indicator (fun _ => 1))) := by ring
        _ ≤ C * wInt d g := by gcongr
    have h4 : (M : ℝ≥0∞) ≤ C * wInt d g / t := by
      rwa [ENNReal.le_div_iff_mul_le (Or.inl ht0) (Or.inl htT), mul_comm]
    exact hM.not_ge h4

/-! ### Part 6: Coarea Inequality for Weighted Integrals and Main Proof -/

lemma coarea_L_zero {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
    (f : X → Y) (hf : LipschitzWith 0 f) (A : Set X) {k m : ℝ} (_hk : 0 ≤ k) (hm : 0 ≤ m) :
    upperIntegral (μH[m]) (fun y => μH[k] (A ∩ f ⁻¹' {y})) ≤
      ((0 : ℝ≥0∞) ^ m) * μH[k + m] A := by
  by_cases hX : Nonempty X
  · obtain ⟨x₀⟩ := hX
    have hfconst : ∀ x : X, f x = f x₀ := fun x => by
      have := hf.edist_le_mul x x₀
      simp only [ENNReal.coe_zero, zero_mul, nonpos_iff_eq_zero] at this
      exact edist_eq_zero.mp this
    rcases hm.eq_or_lt with rfl | hmpos
    · -- m = 0: 0^0 = 1, μH[0] {f x₀} = 1
      rw [ENNReal.rpow_zero, one_mul, add_zero]
      let h : Y → ℝ≥0∞ := ({f x₀} : Set Y).indicator (fun _ => μH[k] A)
      have hmeas : Measurable h := measurable_const.indicator (measurableSet_singleton (f x₀))
      have hge : (fun y => μH[k] (A ∩ f ⁻¹' {y})) ≤ h := by
        intro y
        by_cases hy : y = f x₀
        · subst hy; simp [h]; exact measure_mono inter_subset_left
        · have hemp : A ∩ f ⁻¹' {y} = ∅ := by
            ext x; simp [hfconst x, Ne.symm hy]
          simp [h, hemp]
      refine (upperIntegral_le_lintegral hmeas hge).trans ?_
      rw [lintegral_indicator (measurableSet_singleton (f x₀)), setLIntegral_const,
        Measure.hausdorffMeasure_zero_singleton, mul_one]
    · -- m > 0: 0^m = 0, μH[m] {f x₀} = 0
      rw [ENNReal.zero_rpow_of_pos hmpos, zero_mul]
      let h : Y → ℝ≥0∞ := ({f x₀} : Set Y).indicator (fun _ => ⊤)
      have hmeas : Measurable h := measurable_const.indicator (measurableSet_singleton (f x₀))
      have hge : (fun y => μH[k] (A ∩ f ⁻¹' {y})) ≤ h := by
        intro y
        by_cases hy : y = f x₀
        · subst hy; simp [h]
        · have hemp : A ∩ f ⁻¹' {y} = ∅ := by
            ext x; simp [hfconst x, Ne.symm hy]
          simp [h, hemp]
      refine (upperIntegral_le_lintegral hmeas hge).trans ?_
      have _ := Measure.nullSingletonClass_hausdorff Y hmpos
      rw [lintegral_indicator (measurableSet_singleton (f x₀)), setLIntegral_const,
        measure_singleton, mul_zero]
  · -- X is empty, so A = ∅
    have hA : A = ∅ := by ext x; exact (hX ⟨x⟩).elim
    subst hA
    have h0 : (fun y : Y => μH[k] (∅ ∩ f ⁻¹' {y})) ≤ (fun _ => 0) := fun y => by simp
    refine (upperIntegral_le_lintegral measurable_const h0).trans ?_
    simp

lemma coarea_main {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
    (f : X → Y) (L : ℝ≥0) (hf : LipschitzWith L f)
    (A : Set X) (k m : ℝ) (hk : 0 ≤ k) (hm : 0 ≤ m) :
    upperIntegral (μH[m]) (fun y => μH[k] (A ∩ f ⁻¹' {y})) ≤
      ((L : ℝ≥0∞) ^ m) * μH[k + m] A := by
  by_cases hL0 : L = 0
  · subst hL0; simpa using coarea_L_zero f hf A hk hm
  have hLpos : (0 : ℝ≥0∞) < (L : ℝ≥0∞) := ENNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hL0)
  have hLT : (L : ℝ≥0∞) ≠ ⊤ := ENNReal.coe_ne_top
  -- Approximate μH[k] by hContent (n+1)⁻¹
  let g : ℕ → Y → ℝ≥0∞ := fun n y => hContent ((n + 1 : ℝ≥0∞)⁻¹) k (A ∩ f ⁻¹' {y})
  have hg_mono : Monotone g := fun i j hij y =>
    hContent_anti (by gcongr) k (A ∩ f ⁻¹' {y})
  have hg_sup : (fun y => μH[k] (A ∩ f ⁻¹' {y})) = fun y => ⨆ n : ℕ, g n y := by
    ext y; exact hausdorffMeasure_eq_iSup_nat k (A ∩ f ⁻¹' {y})
  rw [hg_sup]
  refine (upperIntegral_iSup_mono (μH[m]) g hg_mono).trans (iSup_le fun n => ?_)
  refine (upperIntegral_le_wInt hm (g n)).trans ?_
  -- Show wInt m (g n) ≤ L^m * μH[k + m] A
  refine iSup₂_le fun η hη => ?_
  set δ₀ : ℝ≥0∞ := ((n + 1 : ℝ≥0∞)⁻¹)
  have hδ₀_pos : 0 < δ₀ := ENNReal.inv_pos.mpr (by exact_mod_cast ENNReal.natCast_ne_top (n + 1))
  set δ : ℝ≥0∞ := min δ₀ (η / (L : ℝ≥0∞))
  have hδ_pos : 0 < δ := lt_min hδ₀_pos (ENNReal.div_pos hη.ne' hLT)
  -- Show wIntδ η m (g n) ≤ L^m * hContent δ (k + m) A
  have hstep : wIntδ η m (g n) ≤ ((L : ℝ≥0∞) ^ m) * hContent δ (k + m) A := by
    have hLm0 : ((L : ℝ≥0∞) ^ m) ≠ 0 := (ENNReal.rpow_pos hLpos hLT).ne'
    have hLmT : ((L : ℝ≥0∞) ^ m) ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hm hLT
    rw [mul_comm ((L : ℝ≥0∞) ^ m), ← ENNReal.div_le_iff_le_mul (Or.inl hLm0) (Or.inl hLmT)]
    refine le_iInf fun t => le_iInf fun htsub => le_iInf fun htdiam => ?_
    rw [ENNReal.div_le_iff_le_mul (Or.inl hLm0) (Or.inl hLmT), mul_comm _ ((L : ℝ≥0∞) ^ m)]
    let F : ℕ → Set Y := fun i => f '' (t i)
    let a : ℕ → ℝ≥0∞ := fun i => ⨆ _ : (t i).Nonempty, ediam (t i) ^ k
    have hFdiam : ∀ i, ediam (F i) ≤ η := fun i => by
      calc ediam (f '' t i) ≤ (L : ℝ≥0∞) * ediam (t i) := hf.ediam_image_le (t i)
        _ ≤ (L : ℝ≥0∞) * δ := by gcongr; exact htdiam i
        _ ≤ (L : ℝ≥0∞) * (η / (L : ℝ≥0∞)) := by gcongr; exact min_le_right _ _
        _ = η := ENNReal.mul_div_cancel hLpos.ne' hLT
    have hcov : ∀ y : Y, g n y ≤ ∑' i : ℕ, (F i).indicator (fun _ => a i) y := by
      intro y
      let u : ℕ → Set X := fun i => if y ∈ F i then t i else ∅
      have hu_sub : A ∩ f ⁻¹' {y} ⊆ ⋃ i, u i := by
        intro x ⟨hxA, hxy⟩
        rcases mem_iUnion.mp (htsub hxA) with ⟨i, hxi⟩
        have hyF : y ∈ F i := ⟨x, hxi, hxy⟩
        exact mem_iUnion.mpr ⟨i, by simp [u, hyF, hxi]⟩
      have hu_diam : ∀ i, ediam (u i) ≤ δ₀ := fun i => by
        dsimp [u]; split_ifs
        · exact (htdiam i).trans (min_le_left _ _)
        · simp
      refine (iInf₂_le_of_le u hu_sub (iInf_le _ hu_diam)).trans (ENNReal.tsum_le_tsum fun i => ?_)
      by_cases hyF : y ∈ F i
      · simp [u, a, hyF]
      · simp [u, hyF]
    refine (iInf₂_le_of_le a F (iInf₂_le_of_le hcov hFdiam le_rfl)).trans ?_
    rw [← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun i => ?_
    by_cases hne : (t i).Nonempty
    · have hFne : (F i).Nonempty := hne.image f
      simp only [a, hne, hFne, ciSup_pos]
      calc ediam (t i) ^ k * ediam (f '' t i) ^ m
          ≤ ediam (t i) ^ k * ((L : ℝ≥0∞) * ediam (t i)) ^ m := by
            gcongr; exact hf.ediam_image_le (t i)
        _ = ediam (t i) ^ k * ((L : ℝ≥0∞) ^ m * ediam (t i) ^ m) := by
            rw [ENNReal.mul_rpow_of_nonneg _ _ hm]
        _ = (L : ℝ≥0∞) ^ m * (ediam (t i) ^ k * ediam (t i) ^ m) := by ring
        _ = (L : ℝ≥0∞) ^ m * ediam (t i) ^ (k + m) := by
            congr 1
            by_cases hd0 : ediam (t i) = 0
            · rw [hd0]
              rcases hk.eq_or_lt with rfl | hkpos <;> rcases hm.eq_or_lt with rfl | hmpos
              · simp
              · simp [hmpos]
              · simp [hkpos]
              · simp [hkpos, hmpos, add_pos hkpos hmpos]
            · by_cases hdT : ediam (t i) = ⊤
              · rw [hdT]
                rcases hk.eq_or_lt with rfl | hkpos <;> rcases hm.eq_or_lt with rfl | hmpos
                · simp
                · simp [hmpos]
                · simp [hkpos]
                · simp [hkpos, hmpos, add_pos hkpos hmpos]
              · exact (ENNReal.rpow_add k m hd0 hdT).symm
    · have hFne : ¬ (F i).Nonempty := fun h => hne (Nonempty.of_image h)
      simp [a, hne, hFne]
  exact hstep.trans (by gcongr; exact hContent_le_hausdorffMeasure hδ_pos (k + m) A)

private lemma omega_pos {d : ℝ} (hd : 0 ≤ d) : 0 < omega d :=
  div_pos (Real.rpow_pos_of_pos Real.pi_pos _) (Real.Gamma_pos_of_pos (by linarith))

private lemma normalization_factors {m n : ℝ} (hm : 0 ≤ m) (hmn : m ≤ n) :
    ENNReal.ofReal (omega m / 2 ^ m) * ENNReal.ofReal (omega (n - m) / 2 ^ (n - m)) =
      ENNReal.ofReal (omega (n - m) * omega m / omega n) *
        ENNReal.ofReal (omega n / 2 ^ n) := by
  have hωm := omega_pos hm
  have hωk := omega_pos (sub_nonneg.mpr hmn)
  have hωn := omega_pos (hm.trans hmn)
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [div_mul_div_comm, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2), add_sub_cancel]
  field_simp

private lemma upperIntegral_scale_le {Y : Type*} [MeasurableSpace Y] (μ : Measure Y)
    (g : Y → ℝ≥0∞) (a b : ℝ≥0∞) (h₀ : a * b ≠ 0) (hfin : a * b ≠ ∞) :
    upperIntegral (a • μ) (fun y => b * g y) ≤ (a * b) * upperIntegral μ g := by
  unfold upperIntegral
  simp only [ENNReal.mul_iInf_of_ne h₀ hfin]
  refine le_iInf fun h => le_iInf fun hm => le_iInf fun hgh => ?_
  refine (upperIntegral_le_lintegral (μ := a • μ) (measurable_const.mul hm)
    (fun y => mul_le_mul_right (hgh y) b)).trans_eq ?_
  rw [lintegral_smul_measure, smul_eq_mul]
  simp only [Pi.mul_apply, lintegral_const_mul b hm, mul_assoc]

end OMA.Coarea324658

open OMA.S_mo_324658 OMA.Coarea324658

theorem OMA.solution : type_of% @OMA.S_mo_324658.main := by
  intro X Y _ _ _ _ _ _ f L hf A m n hm hmn
  have h := coarea_main f L hf A (n - m) m (sub_nonneg.mpr hmn) hm
  rw [sub_add_cancel] at h
  let c (d : ℝ) := ENNReal.ofReal (omega d / 2 ^ d)
  have hc {d : ℝ} (hd : 0 ≤ d) : 0 < c d :=
    ENNReal.ofReal_pos.mpr (div_pos (omega_pos hd) (Real.rpow_pos_of_pos (by norm_num) _))
  have hscale := upperIntegral_scale_le (μH[m]) (fun y => μH[n - m] (A ∩ f ⁻¹' {y}))
    (c m) (c (n - m)) (mul_ne_zero (hc hm).ne' (hc (sub_nonneg.mpr hmn)).ne')
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
  simp only [normalizedHausdorffMeasure, Measure.smul_apply, smul_eq_mul]
  refine hscale.trans ((mul_le_mul_right h _).trans_eq ?_)
  rw [show c m * c (n - m) = _ from normalization_factors hm hmn]
  ac_rfl
