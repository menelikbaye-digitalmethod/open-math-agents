import OMAStatements.S_mo_162664

/-!
# Optimization problem involving Multivariate Normal

Source: https://mathoverflow.net/questions/162664
Credit: @tbarton16

Let φ be the standard normal density and let Φ(t) be the standard normal
probability of (−∞, t]. For every natural number n ≥ 3 and every real radius
c ≥ 0, define h on ℝⁿ by integrating
(φ(t) / Φ(t)) · ∑ᵢ ∏ⱼ Φ(t + μᵢ − μⱼ)
from −c to c with respect to Lebesgue measure. Both indices range from 1 to n,
represented by `Fin n`, and the product includes the term j = i.

Show that h is minimized on the diagonal: for every vector a whose coordinates
are all equal and every vector μ in ℝⁿ, h(a) ≤ h(μ). This does not require
strict inequality off the diagonal. At c = 0 the integral is zero for every
vector.

The source notes that h is constant on the diagonal and invariant under
permutations. Schur-convexity would suffice, but the source reports that
numerical estimates suggest the Schur criterion fails.
-/

namespace Src.S_mo_162664

open ProbabilityTheory MeasureTheory
open scoped BigOperators

noncomputable def Φ (t : ℝ) : ℝ :=
  cdf (gaussianReal 0 1) t

noncomputable def h {n : ℕ} (c : ℝ) (μ : Fin n → ℝ) : ℝ :=
  ∫ t in (-c)..c,
    (gaussianPDFReal 0 1 t / Φ t) *
      (∑ i : Fin n, ∏ j : Fin n, Φ (t + μ i - μ j))

def Claim : Prop := ∀ (n : ℕ), 3 ≤ n → ∀ (c : ℝ), 0 ≤ c →
    ∀ (a μ : Fin n → ℝ), (∀ i j : Fin n, a i = a j) → h c a ≤ h c μ 

end Src.S_mo_162664


open MeasureTheory ProbabilityTheory Set Finset
open scoped BigOperators

noncomputable def gam (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi (fun _ => gaussianReal 0 1)

lemma gam_prob (n : ℕ) : IsProbabilityMeasure (gam n) := by
  unfold gam
  infer_instance

lemma Phi_eq_real_measure (t : ℝ) :
    Src.S_mo_162664.Φ t = (gaussianReal 0 1).real (Iic t) := by
  unfold Src.S_mo_162664.Φ
  exact cdf_eq_real (gaussianReal 0 1) t

lemma Phi_pos (t : ℝ) : 0 < Src.S_mo_162664.Φ t := by
  rw [Phi_eq_real_measure]
  unfold Measure.real
  have hprob : IsProbabilityMeasure (gaussianReal (0:ℝ) 1) := inferInstance
  have hfin : gaussianReal (0:ℝ) 1 (Iic t) ≠ ⊤ := measure_ne_top _ _
  apply ENNReal.toReal_pos
  · intro hz
    have hac : volume ≪ gaussianReal (0:ℝ) 1 :=
      gaussianReal_absolutelyContinuous' 0 (by norm_num)
    have hv : volume (Iic t) ≠ 0 := by
      simp [Real.volume_Iic]
    exact hv (hac hz)
  · exact hfin

lemma ofReal_Phi (t : ℝ) :
    ENNReal.ofReal (Src.S_mo_162664.Φ t) = gaussianReal 0 1 (Iic t) := by
  unfold Src.S_mo_162664.Φ
  exact ofReal_cdf (gaussianReal 0 1) t

lemma gam_hyperplane {m : ℕ} (i j : Fin (m + 1)) (hij : i ≠ j) (d : ℝ) :
    gam (m + 1) {ε : Fin (m + 1) → ℝ | ε i = ε j + d} = 0 := by
  obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hij
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) j
  let S : Set (ℝ × (Fin m → ℝ)) := {p | p.2 k = p.1 + d}
  have hS : MeasurableSet S := by
    exact measurableSet_eq_fun ((measurable_pi_apply k).comp measurable_snd)
      (measurable_fst.add measurable_const)
  have hmp : MeasurePreserving e (gam (m + 1))
      ((gaussianReal 0 1).prod (Measure.pi (fun l : Fin m => gaussianReal 0 1))) := by
    exact measurePreserving_piFinSuccAbove (fun _ => gaussianReal 0 1) j
  have hH : {ε : Fin (m + 1) → ℝ | ε (j.succAbove k) = ε j + d} = e ⁻¹' S := by
    rfl
  have hγ : gam (m + 1) {ε : Fin (m + 1) → ℝ | ε (j.succAbove k) = ε j + d} =
      ((gaussianReal 0 1).prod (Measure.pi (fun l : Fin m => gaussianReal 0 1))) S := by
    rw [hH]
    calc
      gam (m + 1) (e ⁻¹' S) = (Measure.map e (gam (m + 1))) S :=
        (Measure.map_apply hmp.measurable hS).symm
      _ = _ := by rw [hmp.map_eq]
  rw [hγ, Measure.prod_apply hS]
  have hzero : ∀ t : ℝ,
      (Measure.pi (fun l : Fin m => gaussianReal 0 1)) (Prod.mk t ⁻¹' S) = 0 := by
    intro t
    haveI : NullSingletonClass (gaussianReal (0:ℝ) 1) := nullSingletonClass_gaussianReal (by norm_num)
    have hsec : Prod.mk t ⁻¹' S = {u : Fin m → ℝ | u k = t + d} := rfl
    rw [hsec]
    have hset : {u : Fin m → ℝ | u k = t + d} =
        Set.pi Set.univ (fun l => if l = k then {t + d} else Set.univ) := by
      ext u
      by_cases hl : u k = t + d <;> simp [Set.pi, Set.mem_univ, hl]
    rw [hset, Measure.pi_pi]
    apply Finset.prod_eq_zero (Finset.mem_univ k)
    simp
  simp [hzero]

def pairs (m : ℕ) : Finset (Fin (m + 1) × Fin (m + 1)) :=
  Finset.univ.filter (fun p => p.1 ≠ p.2)

def Gset {m : ℕ} (μ : Fin (m + 1) → ℝ) : Set (Fin (m + 1) → ℝ) :=
  (⋃ p ∈ pairs m,
    ({ε : Fin (m + 1) → ℝ | μ p.1 + ε p.1 = μ p.2 + ε p.2} ∪
      {ε : Fin (m + 1) → ℝ | ε p.1 = ε p.2}))ᶜ

lemma Gset_measurable {m : ℕ} (μ : Fin (m + 1) → ℝ) : MeasurableSet (Gset μ) := by
  unfold Gset
  apply MeasurableSet.compl
  apply MeasurableSet.biUnion (pairs m).countable_toSet
  intro p hp
  apply MeasurableSet.union
  · exact measurableSet_eq_fun ((measurable_const.add (measurable_pi_apply p.1)))
      ((measurable_const.add (measurable_pi_apply p.2)))
  · exact measurableSet_eq_fun (measurable_pi_apply p.1) (measurable_pi_apply p.2)

lemma Gset_eq {m : ℕ} (μ : Fin (m + 1) → ℝ) (ε : Fin (m + 1) → ℝ) :
    ε ∈ Gset μ ↔
      (∀ i j : Fin (m + 1), i ≠ j → μ i + ε i ≠ μ j + ε j) ∧
        ∀ i j : Fin (m + 1), i ≠ j → ε i ≠ ε j := by
  simp [Gset, pairs]
  constructor
  · intro h
    exact ⟨fun i j hij => (h i j hij).1, fun i j hij => (h i j hij).2⟩
  · intro h i j hij
    exact ⟨h.1 i j hij, h.2 i j hij⟩

lemma gam_Gset_compl {m : ℕ} (μ : Fin (m + 1) → ℝ) : gam (m + 1) (Gset μ)ᶜ = 0 := by
  unfold Gset
  rw [compl_compl]
  apply le_antisymm _ bot_le
  calc
    gam (m + 1) (⋃ p ∈ pairs m,
        ({ε : Fin (m + 1) → ℝ | μ p.1 + ε p.1 = μ p.2 + ε p.2} ∪
          {ε : Fin (m + 1) → ℝ | ε p.1 = ε p.2}))
        ≤ ∑ p ∈ pairs m, gam (m + 1)
          ({ε : Fin (m + 1) → ℝ | μ p.1 + ε p.1 = μ p.2 + ε p.2} ∪
            {ε : Fin (m + 1) → ℝ | ε p.1 = ε p.2}) :=
          measure_biUnion_finset_le _ _
    _ = 0 := by
          apply Finset.sum_eq_zero
          intro p hp
          have hne : p.1 ≠ p.2 := by
            simpa [pairs] using hp
          have hset : {ε : Fin (m + 1) → ℝ | μ p.1 + ε p.1 = μ p.2 + ε p.2} =
              {ε : Fin (m + 1) → ℝ | ε p.1 = ε p.2 + (μ p.2 - μ p.1)} := by
            ext ε
            simp only [Set.mem_setOf_eq]
            constructor <;> intro h <;> linarith
          have hunion : gam (m + 1)
              ({ε : Fin (m + 1) → ℝ | μ p.1 + ε p.1 = μ p.2 + ε p.2} ∪
                {ε : Fin (m + 1) → ℝ | ε p.1 = ε p.2}) = 0 := by
            apply le_antisymm _ bot_le
            calc
              gam (m + 1)
                  ({ε : Fin (m + 1) → ℝ | μ p.1 + ε p.1 = μ p.2 + ε p.2} ∪
                    {ε : Fin (m + 1) → ℝ | ε p.1 = ε p.2})
                  ≤ gam (m + 1) {ε : Fin (m + 1) → ℝ | μ p.1 + ε p.1 = μ p.2 + ε p.2} +
                    gam (m + 1) {ε : Fin (m + 1) → ℝ | ε p.1 = ε p.2} := measure_union_le _ _
              _ = 0 := by
                    rw [hset, gam_hyperplane p.1 p.2 hne _]
                    simpa using gam_hyperplane p.1 p.2 hne (0:ℝ)
          exact hunion

lemma gam_Gset {m : ℕ} (μ : Fin (m + 1) → ℝ) : gam (m + 1) (Gset μ) = 1 := by
  haveI := gam_prob (m + 1)
  have h := measure_add_measure_compl (μ := gam (m + 1)) (Gset_measurable μ)
  rw [gam_Gset_compl μ, add_zero, measure_univ] at h
  exact h

lemma gam_term {m : ℕ} (i : Fin (m + 1)) (μ : Fin (m + 1) → ℝ)
    (S0 : Set ℝ) (hS0 : MeasurableSet S0) :
    (gam (m + 1)).real
      {ε : Fin (m + 1) → ℝ | ε i ∈ S0 ∧
        ∀ j : Fin m, ε (i.succAbove j) ≤ ε i + μ i - μ (i.succAbove j)} =
    ∫ t in S0, gaussianPDFReal 0 1 t *
      ∏ j : Fin m, Src.S_mo_162664.Φ (t + μ i - μ (i.succAbove j)) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) i
  let S : Set (ℝ × (Fin m → ℝ)) :=
    (S0 ×ˢ Set.univ) ∩
      ⋂ j : Fin m, {p : ℝ × (Fin m → ℝ) | p.2 j ≤ p.1 + μ i - μ (i.succAbove j)}
  let F : ℝ → ℝ := fun t =>
    ∏ j : Fin m, Src.S_mo_162664.Φ (t + μ i - μ (i.succAbove j))
  have hS : MeasurableSet S := by
    apply MeasurableSet.inter
    · exact hS0.prod MeasurableSet.univ
    · apply MeasurableSet.iInter
      intro j
      exact measurableSet_le ((measurable_pi_apply j).comp measurable_snd)
        ((measurable_fst.add measurable_const).sub measurable_const)
  have hR : {ε : Fin (m + 1) → ℝ | ε i ∈ S0 ∧
        ∀ j : Fin m, ε (i.succAbove j) ≤ ε i + μ i - μ (i.succAbove j)} = e ⁻¹' S := by
    ext ε
    simp [S, e, Set.mem_preimage, Fin.removeNth_apply]
  have hRmeas : MeasurableSet
      {ε : Fin (m + 1) → ℝ | ε i ∈ S0 ∧
        ∀ j : Fin m, ε (i.succAbove j) ≤ ε i + μ i - μ (i.succAbove j)} := by
    rw [hR]
    exact hS.preimage e.measurable
  have hmp : MeasurePreserving e (gam (m + 1))
      ((gaussianReal 0 1).prod (Measure.pi (fun l : Fin m => gaussianReal 0 1))) := by
    exact measurePreserving_piFinSuccAbove (fun _ => gaussianReal 0 1) i
  have hreal : (gam (m + 1)).real
      {ε : Fin (m + 1) → ℝ | ε i ∈ S0 ∧
        ∀ j : Fin m, ε (i.succAbove j) ≤ ε i + μ i - μ (i.succAbove j)} =
      ∫ ε, ({ε : Fin (m + 1) → ℝ | ε i ∈ S0 ∧
        ∀ j : Fin m, ε (i.succAbove j) ≤ ε i + μ i - μ (i.succAbove j)}).indicator
        (fun _ => (1:ℝ)) ε ∂(gam (m + 1)) := by
    exact (integral_indicator_one hRmeas).symm
  rw [hreal]
  have hind : (fun ε => ({ε : Fin (m + 1) → ℝ | ε i ∈ S0 ∧
        ∀ j : Fin m, ε (i.succAbove j) ≤ ε i + μ i - μ (i.succAbove j)}).indicator
        (fun _ => (1:ℝ)) ε) = (fun ε => S.indicator (fun _ => (1:ℝ)) (e ε)) := by
    funext ε
    rw [hR]
    exact Set.indicator_comp_right e (g := fun _ => (1:ℝ)) (x := ε)
  rw [hind]
  rw [hmp.integral_comp' (fun p => S.indicator (fun _ => (1:ℝ)) p)]
  have hint : Integrable (fun p => S.indicator (fun _ => (1:ℝ)) p)
      ((gaussianReal 0 1).prod (Measure.pi (fun l : Fin m => gaussianReal 0 1))) := by
    haveI : IsProbabilityMeasure (Measure.pi (fun l : Fin m => gaussianReal 0 1)) := inferInstance
    exact (integrable_const (1:ℝ)).indicator hS
  rw [integral_prod _ hint]
  have hinner : ∀ t : ℝ,
      (∫ u, S.indicator (fun _ => (1:ℝ)) (t, u)
        ∂(Measure.pi (fun l : Fin m => gaussianReal 0 1))) =
      S0.indicator F t := by
    intro t
    by_cases ht : t ∈ S0
    · have hsec : Prod.mk t ⁻¹' S =
          Set.pi Set.univ (fun j : Fin m => Iic (t + μ i - μ (i.succAbove j))) := by
        ext u
        simp [S, ht, Set.pi, Set.mem_Iic]
      have hmeassec : MeasurableSet (Prod.mk t ⁻¹' S) :=
        hS.preimage (measurable_prodMk_left (x := t))
      have heq : (fun u => S.indicator (fun _ => (1:ℝ)) (t, u)) =
          (Prod.mk t ⁻¹' S).indicator (fun _ => (1:ℝ)) := by
        funext u
        exact (Set.indicator_comp_right (Prod.mk t) (g := fun _ => (1:ℝ)) (x := u)).symm
      rw [heq]
      change (∫ u, (Prod.mk t ⁻¹' S).indicator (1 : (Fin m → ℝ) → ℝ) u
        ∂(Measure.pi (fun l : Fin m => gaussianReal 0 1))) = _
      rw [integral_indicator_one hmeassec]
      have hpi : (Measure.pi (fun l : Fin m => gaussianReal 0 1)) (Prod.mk t ⁻¹' S) =
          ∏ j : Fin m, gaussianReal 0 1 (Iic (t + μ i - μ (i.succAbove j))) := by
        rw [hsec, Measure.pi_pi]
      rw [Measure.real, hpi, ENNReal.toReal_prod]
      simp [F, ht, Phi_eq_real_measure, Measure.real]
    · have hsec : Prod.mk t ⁻¹' S = ∅ := by
        ext u
        simp [S, ht]
      have heq : (fun u => S.indicator (fun _ => (1:ℝ)) (t, u)) =
          (∅ : Set (Fin m → ℝ)).indicator (fun _ => (1:ℝ)) := by
        funext u
        simp [S, ht, Set.indicator]
      rw [heq]
      change (∫ u, (∅ : Set (Fin m → ℝ)).indicator (1 : (Fin m → ℝ) → ℝ) u
        ∂(Measure.pi (fun l : Fin m => gaussianReal 0 1))) = _
      rw [integral_indicator_one MeasurableSet.empty]
      simp [ht]
  rw [show (∫ t, (∫ u, S.indicator (fun _ => (1:ℝ)) (t, u)
        ∂(Measure.pi (fun l : Fin m => gaussianReal 0 1))) ∂(gaussianReal 0 1)) =
      ∫ t, S0.indicator F t ∂(gaussianReal 0 1) from
        integral_congr_ae (ae_of_all _ hinner)]
  rw [← integral_indicator hS0]
  rw [integral_gaussianReal_eq_integral_smul (μ := (0:ℝ)) (v := 1) (by norm_num)]
  apply integral_congr_ae
  filter_upwards with t
  by_cases ht : t ∈ S0 <;> simp [Set.indicator, ht, F, smul_eq_mul]

lemma exists_unique_max {α : Type*} [Fintype α] [Nonempty α] (f : α → ℝ)
    (hinj : ∀ i j : α, i ≠ j → f i ≠ f j) :
    ∃! i : α, ∀ j : α, j ≠ i → f j < f i := by
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ f (Finset.univ_nonempty)
  refine ⟨i, ?_, ?_⟩
  · intro j hj
    exact lt_of_le_of_ne (hi j (Finset.mem_univ j)) (hinj j i hj)
  · intro k hk
    by_contra hki
    have hltki : f k < f i := lt_of_le_of_ne (hi k (Finset.mem_univ k)) (hinj k i hki)
    have hltik : f i < f k := hk i (fun h => hki h.symm)
    exact lt_asymm hltki hltik

def Wset {m : ℕ} (μ : Fin (m + 1) → ℝ) (i : Fin (m + 1)) :
    Set (Fin (m + 1) → ℝ) :=
  ⋂ j : {j : Fin (m + 1) // j ≠ i}, {ε | μ j.1 + ε j.1 < μ i + ε i}

def Nset {m : ℕ} (j : Fin (m + 1)) : Set (Fin (m + 1) → ℝ) :=
  ⋂ k : {k : Fin (m + 1) // k ≠ j}, {ε | ε k.1 < ε j}

lemma Wset_mem {m : ℕ} (μ : Fin (m + 1) → ℝ) (i : Fin (m + 1))
    (ε : Fin (m + 1) → ℝ) :
    ε ∈ Wset μ i ↔ ∀ j : Fin (m + 1), j ≠ i → μ j + ε j < μ i + ε i := by
  simp [Wset]

lemma Nset_mem {m : ℕ} (j : Fin (m + 1)) (ε : Fin (m + 1) → ℝ) :
    ε ∈ Nset j ↔ ∀ k : Fin (m + 1), k ≠ j → ε k < ε j := by
  simp [Nset]

lemma Wset_measurable {m : ℕ} (μ : Fin (m + 1) → ℝ) (i : Fin (m + 1)) :
    MeasurableSet (Wset μ i) := by
  apply MeasurableSet.iInter
  intro j
  exact measurableSet_lt ((measurable_const.add (measurable_pi_apply j.1)))
    ((measurable_const.add (measurable_pi_apply i)))

lemma Nset_measurable {m : ℕ} (j : Fin (m + 1)) : MeasurableSet (Nset j) := by
  apply MeasurableSet.iInter
  intro k
  exact measurableSet_lt (measurable_pi_apply k.1) (measurable_pi_apply j)

def WEv {m : ℕ} (μ : Fin (m + 1) → ℝ) (P : ℝ → Prop) :
    Set (Fin (m + 1) → ℝ) :=
  ⋃ i : Fin (m + 1), (Gset μ ∩ Wset μ i ∩ {ε | P (ε i)})

def NEv {m : ℕ} (μ : Fin (m + 1) → ℝ) (P : ℝ → Prop) :
    Set (Fin (m + 1) → ℝ) :=
  ⋃ j : Fin (m + 1), (Gset μ ∩ Nset j ∩ {ε | P (ε j)})

lemma WEv_mem {m : ℕ} (μ : Fin (m + 1) → ℝ) (P : ℝ → Prop)
    (ε : Fin (m + 1) → ℝ) :
    ε ∈ WEv μ P ↔ ∃ i : Fin (m + 1), ε ∈ Gset μ ∧ ε ∈ Wset μ i ∧ P (ε i) := by
  constructor
  · intro h
    simp only [WEv, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_setOf_eq] at h
    obtain ⟨i, ⟨⟨hg, hw⟩, hp⟩⟩ := h
    exact ⟨i, hg, hw, hp⟩
  · intro h
    obtain ⟨i, hg, hw, hp⟩ := h
    simp only [WEv, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_setOf_eq]
    exact ⟨i, ⟨⟨hg, hw⟩, hp⟩⟩

lemma NEv_mem {m : ℕ} (μ : Fin (m + 1) → ℝ) (P : ℝ → Prop)
    (ε : Fin (m + 1) → ℝ) :
    ε ∈ NEv μ P ↔ ∃ j : Fin (m + 1), ε ∈ Gset μ ∧ ε ∈ Nset j ∧ P (ε j) := by
  constructor
  · intro h
    simp only [NEv, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_setOf_eq] at h
    obtain ⟨j, ⟨⟨hg, hn⟩, hp⟩⟩ := h
    exact ⟨j, hg, hn, hp⟩
  · intro h
    obtain ⟨j, hg, hn, hp⟩ := h
    simp only [NEv, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_setOf_eq]
    exact ⟨j, ⟨⟨hg, hn⟩, hp⟩⟩

lemma WEv_measurable {m : ℕ} (μ : Fin (m + 1) → ℝ) {P : ℝ → Prop}
    (hP : MeasurableSet {x | P x}) : MeasurableSet (WEv μ P) := by
  apply MeasurableSet.iUnion
  intro i
  exact ((Gset_measurable μ).inter (Wset_measurable μ i)).inter (hP.preimage (measurable_pi_apply i))

lemma NEv_measurable {m : ℕ} (μ : Fin (m + 1) → ℝ) {P : ℝ → Prop}
    (hP : MeasurableSet {x | P x}) : MeasurableSet (NEv μ P) := by
  apply MeasurableSet.iUnion
  intro j
  exact ((Gset_measurable μ).inter (Nset_measurable j)).inter (hP.preimage (measurable_pi_apply j))

lemma Wset_unique {m : ℕ} (μ : Fin (m + 1) → ℝ) {ε : Fin (m + 1) → ℝ}
    {i k : Fin (m + 1)} (hi : ε ∈ Wset μ i) (hk : ε ∈ Wset μ k) : i = k := by
  by_contra h
  have h1 : μ k + ε k < μ i + ε i := (Wset_mem μ i ε).mp hi k (fun hh => h hh.symm)
  have h2 : μ i + ε i < μ k + ε k := (Wset_mem μ k ε).mp hk i h
  exact lt_asymm h1 h2

lemma Nset_unique {m : ℕ} {ε : Fin (m + 1) → ℝ} {j l : Fin (m + 1)}
    (hj : ε ∈ Nset j) (hl : ε ∈ Nset l) : j = l := by
  by_contra h
  have h1 : ε l < ε j := (Nset_mem j ε).mp hj l (fun hh => h hh.symm)
  have h2 : ε j < ε l := (Nset_mem l ε).mp hl j h
  exact lt_asymm h1 h2

lemma Wset_exists {m : ℕ} (μ : Fin (m + 1) → ℝ) {ε : Fin (m + 1) → ℝ}
    (hg : ε ∈ Gset μ) : ∃ i : Fin (m + 1), ε ∈ Wset μ i := by
  have hinj : ∀ i j : Fin (m + 1), i ≠ j → μ i + ε i ≠ μ j + ε j :=
    (Gset_eq μ ε).mp hg |>.1
  obtain ⟨i, hi, _⟩ := exists_unique_max (fun i => μ i + ε i) hinj
  exact ⟨i, (Wset_mem μ i ε).mpr hi⟩

lemma Nset_exists {m : ℕ} (μ : Fin (m + 1) → ℝ) {ε : Fin (m + 1) → ℝ}
    (hg : ε ∈ Gset μ) : ∃ j : Fin (m + 1), ε ∈ Nset j := by
  have hinj : ∀ i j : Fin (m + 1), i ≠ j → ε i ≠ ε j :=
    (Gset_eq μ ε).mp hg |>.2
  obtain ⟨j, hj, _⟩ := exists_unique_max ε hinj
  exact ⟨j, (Nset_mem j ε).mpr hj⟩

set_option maxHeartbeats 800000 in
lemma gam_WEv_real {m : ℕ} (μ : Fin (m + 1) → ℝ) {P : ℝ → Prop}
    (hP : MeasurableSet {x | P x}) :
    (gam (m + 1)).real (WEv μ P) =
      ∑ i : Fin (m + 1), (gam (m + 1)).real
        (Gset μ ∩ Wset μ i ∩ {ε | P (ε i)}) := by
  haveI := gam_prob (m + 1)
  unfold WEv
  rw [← Set.biUnion_univ, ← Finset.coe_univ]
  refine measureReal_biUnion_finset ?_ ?_ (fun b _ => measure_ne_top _ _)
  · intro i _ k _ hik
    apply Set.disjoint_left.2
    intro ε h1 h2
    exact hik (Wset_unique μ h1.1.2 h2.1.2)
  · intro i hi
    exact ((Gset_measurable μ).inter (Wset_measurable μ i)).inter
      (hP.preimage (measurable_pi_apply i))

set_option maxHeartbeats 800000 in
lemma gam_NEv_real {m : ℕ} (μ : Fin (m + 1) → ℝ) {P : ℝ → Prop}
    (hP : MeasurableSet {x | P x}) :
    (gam (m + 1)).real (NEv μ P) =
      ∑ j : Fin (m + 1), (gam (m + 1)).real
        (Gset μ ∩ Nset j ∩ {ε | P (ε j)}) := by
  haveI := gam_prob (m + 1)
  unfold NEv
  rw [← Set.biUnion_univ, ← Finset.coe_univ]
  refine measureReal_biUnion_finset ?_ ?_ (fun b _ => measure_ne_top _ _)
  · intro j _ l _ hjl
    apply Set.disjoint_left.2
    intro ε h1 h2
    exact hjl (Nset_unique h1.1.2 h2.1.2)
  · intro j hj
    exact ((Gset_measurable μ).inter (Nset_measurable j)).inter
      (hP.preimage (measurable_pi_apply j))

lemma WEv_disjoint {m : ℕ} (μ : Fin (m + 1) → ℝ) {P Q : ℝ → Prop}
    (hPQ : ∀ x : ℝ, P x → Q x → False) :
    Disjoint (WEv μ P) (WEv μ Q) := by
  apply Set.disjoint_left.2
  intro ε hP hQ
  obtain ⟨i, _, hi, hp⟩ := (WEv_mem μ P ε).mp hP
  obtain ⟨k, _, hk, hq⟩ := (WEv_mem μ Q ε).mp hQ
  have hik : i = k := Wset_unique μ hi hk
  subst k
  exact hPQ (ε i) hp hq

lemma NEv_disjoint {m : ℕ} (μ : Fin (m + 1) → ℝ) {P Q : ℝ → Prop}
    (hPQ : ∀ x : ℝ, P x → Q x → False) :
    Disjoint (NEv μ P) (NEv μ Q) := by
  apply Set.disjoint_left.2
  intro ε hP hQ
  obtain ⟨j, _, hj, hp⟩ := (NEv_mem μ P ε).mp hP
  obtain ⟨l, _, hl, hq⟩ := (NEv_mem μ Q ε).mp hQ
  have hjl : j = l := Nset_unique hj hl
  subst l
  exact hPQ (ε j) hp hq

lemma Gset_eq_WEv_union {m : ℕ} (μ : Fin (m + 1) → ℝ) (c : ℝ) :
    Gset μ =
      WEv μ (fun x => x < -c) ∪ WEv μ (fun x => x ∈ Icc (-c) c) ∪ WEv μ (fun x => c < x) := by
  ext ε
  constructor
  · intro hg
    obtain ⟨i, hi⟩ := Wset_exists μ hg
    by_cases h1 : -c ≤ ε i
    · by_cases h2 : ε i ≤ c
      · apply Or.inl
        apply Or.inr
        exact (WEv_mem μ _ ε).mpr ⟨i, hg, hi, ⟨h1, h2⟩⟩
      · apply Or.inr
        exact (WEv_mem μ _ ε).mpr ⟨i, hg, hi, lt_of_not_ge h2⟩
    · apply Or.inl
      apply Or.inl
      exact (WEv_mem μ _ ε).mpr ⟨i, hg, hi, lt_of_not_ge h1⟩
  · intro h
    rcases h with (h | h) | h
    · exact ((WEv_mem μ _ ε).mp h).choose_spec.1
    · exact ((WEv_mem μ _ ε).mp h).choose_spec.1
    · exact ((WEv_mem μ _ ε).mp h).choose_spec.1

lemma Gset_eq_NEv_union {m : ℕ} (μ : Fin (m + 1) → ℝ) (c : ℝ) :
    Gset μ =
      NEv μ (fun x => x < -c) ∪ NEv μ (fun x => x ∈ Icc (-c) c) ∪ NEv μ (fun x => c < x) := by
  ext ε
  constructor
  · intro hg
    obtain ⟨j, hj⟩ := Nset_exists μ hg
    by_cases h1 : -c ≤ ε j
    · by_cases h2 : ε j ≤ c
      · apply Or.inl
        apply Or.inr
        exact (NEv_mem μ _ ε).mpr ⟨j, hg, hj, ⟨h1, h2⟩⟩
      · apply Or.inr
        exact (NEv_mem μ _ ε).mpr ⟨j, hg, hj, lt_of_not_ge h2⟩
    · apply Or.inl
      apply Or.inl
      exact (NEv_mem μ _ ε).mpr ⟨j, hg, hj, lt_of_not_ge h1⟩
  · intro h
    rcases h with (h | h) | h
    · exact ((NEv_mem μ _ ε).mp h).choose_spec.1
    · exact ((NEv_mem μ _ ε).mp h).choose_spec.1
    · exact ((NEv_mem μ _ ε).mp h).choose_spec.1

lemma NEv_lt_subset_WEv_lt {m : ℕ} (μ : Fin (m + 1) → ℝ) (c : ℝ) :
    NEv μ (fun x => x < -c) ⊆ WEv μ (fun x => x < -c) := by
  intro ε h
  obtain ⟨j, hg, hj, hjlt⟩ := (NEv_mem μ _ ε).mp h
  obtain ⟨i, hi⟩ := Wset_exists μ hg
  apply (WEv_mem μ _ ε).mpr
  refine ⟨i, hg, hi, ?_⟩
  by_cases hij : i = j
  · subst i
    exact hjlt
  · exact lt_trans ((Nset_mem j ε).mp hj i hij) hjlt

lemma WEv_gt_subset_NEv_gt {m : ℕ} (μ : Fin (m + 1) → ℝ) (c : ℝ) :
    WEv μ (fun x => c < x) ⊆ NEv μ (fun x => c < x) := by
  intro ε h
  obtain ⟨i, hg, hi, hilt⟩ := (WEv_mem μ _ ε).mp h
  obtain ⟨j, hj⟩ := Nset_exists μ hg
  apply (NEv_mem μ _ ε).mpr
  refine ⟨j, hg, hj, ?_⟩
  by_cases hij : i = j
  · subst j
    exact hilt
  · exact lt_trans hilt ((Nset_mem j ε).mp hj i hij)

lemma WEv_subset_Gset {m : ℕ} (μ : Fin (m + 1) → ℝ) (P : ℝ → Prop) :
    WEv μ P ⊆ Gset μ := by
  intro ε h
  exact ((WEv_mem μ P ε).mp h).choose_spec.1

lemma NEv_subset_Gset {m : ℕ} (μ : Fin (m + 1) → ℝ) (P : ℝ → Prop) :
    NEv μ P ⊆ Gset μ := by
  intro ε h
  exact ((NEv_mem μ P ε).mp h).choose_spec.1

lemma L_decomp {m : ℕ} (μ : Fin (m + 1) → ℝ) (c : ℝ) :
    WEv μ (fun x => x < -c) =
      NEv μ (fun x => x < -c) ∪
        (WEv μ (fun x => x < -c) ∩ NEv μ (fun x => x ∈ Icc (-c) c)) ∪
        (WEv μ (fun x => x < -c) ∩ NEv μ (fun x => c < x)) := by
  have hG := Gset_eq_NEv_union μ c
  calc
    WEv μ (fun x => x < -c) = WEv μ (fun x => x < -c) ∩ Gset μ :=
      (Set.inter_eq_left.mpr (WEv_subset_Gset μ _)).symm
    _ = WEv μ (fun x => x < -c) ∩
        (NEv μ (fun x => x < -c) ∪ NEv μ (fun x => x ∈ Icc (-c) c) ∪ NEv μ (fun x => c < x)) := by
          rw [hG]
    _ = (WEv μ (fun x => x < -c) ∩ NEv μ (fun x => x < -c)) ∪
        (WEv μ (fun x => x < -c) ∩ NEv μ (fun x => x ∈ Icc (-c) c)) ∪
        (WEv μ (fun x => x < -c) ∩ NEv μ (fun x => c < x)) := by
          ext ε
          simp only [Set.mem_inter_iff, Set.mem_union]
          constructor
          · intro h
            rcases h with ⟨hL, (h | h) | h⟩
            · exact Or.inl (Or.inl ⟨hL, h⟩)
            · exact Or.inl (Or.inr ⟨hL, h⟩)
            · exact Or.inr ⟨hL, h⟩
          · intro h
            rcases h with (h | h) | h
            · exact ⟨h.1, Or.inl (Or.inl h.2)⟩
            · exact ⟨h.1, Or.inl (Or.inr h.2)⟩
            · exact ⟨h.1, Or.inr h.2⟩
    _ = NEv μ (fun x => x < -c) ∪
        (WEv μ (fun x => x < -c) ∩ NEv μ (fun x => x ∈ Icc (-c) c)) ∪
        (WEv μ (fun x => x < -c) ∩ NEv μ (fun x => c < x)) := by
          rw [Set.inter_eq_right.mpr (NEv_lt_subset_WEv_lt μ c)]

lemma R0_decomp {m : ℕ} (μ : Fin (m + 1) → ℝ) (c : ℝ) :
    NEv μ (fun x => c < x) =
      (NEv μ (fun x => c < x) ∩ WEv μ (fun x => x < -c)) ∪
        (NEv μ (fun x => c < x) ∩ WEv μ (fun x => x ∈ Icc (-c) c)) ∪
        WEv μ (fun x => c < x) := by
  have hG := Gset_eq_WEv_union μ c
  calc
    NEv μ (fun x => c < x) = NEv μ (fun x => c < x) ∩ Gset μ :=
      (Set.inter_eq_left.mpr (NEv_subset_Gset μ _)).symm
    _ = NEv μ (fun x => c < x) ∩
        (WEv μ (fun x => x < -c) ∪ WEv μ (fun x => x ∈ Icc (-c) c) ∪ WEv μ (fun x => c < x)) := by
          rw [hG]
    _ = (NEv μ (fun x => c < x) ∩ WEv μ (fun x => x < -c)) ∪
        (NEv μ (fun x => c < x) ∩ WEv μ (fun x => x ∈ Icc (-c) c)) ∪
        (NEv μ (fun x => c < x) ∩ WEv μ (fun x => c < x)) := by
          ext ε
          simp only [Set.mem_inter_iff, Set.mem_union]
          constructor
          · intro h
            rcases h with ⟨hR, (h | h) | h⟩
            · exact Or.inl (Or.inl ⟨hR, h⟩)
            · exact Or.inl (Or.inr ⟨hR, h⟩)
            · exact Or.inr ⟨hR, h⟩
          · intro h
            rcases h with (h | h) | h
            · exact ⟨h.1, Or.inl (Or.inl h.2)⟩
            · exact ⟨h.1, Or.inl (Or.inr h.2)⟩
            · exact ⟨h.1, Or.inr h.2⟩
    _ = (NEv μ (fun x => c < x) ∩ WEv μ (fun x => x < -c)) ∪
        (NEv μ (fun x => c < x) ∩ WEv μ (fun x => x ∈ Icc (-c) c)) ∪
        WEv μ (fun x => c < x) := by
          rw [Set.inter_eq_right.mpr (WEv_gt_subset_NEv_gt μ c)]

lemma gam_Gset_real {m : ℕ} (μ : Fin (m + 1) → ℝ) :
    (gam (m + 1)).real (Gset μ) = 1 := by
  simp [Measure.real, gam_Gset μ]

lemma WEv_const_eq_NEv {m : ℕ} (a : ℝ) (P : ℝ → Prop) :
    WEv (fun _ : Fin (m + 1) => a) P = NEv (fun _ : Fin (m + 1) => a) P := by
  have hW : ∀ i : Fin (m + 1), Wset (fun _ : Fin (m + 1) => a) i = Nset i := by
    intro i
    ext ε
    simp [Wset_mem, Nset_mem]
  ext ε
  rw [WEv_mem, NEv_mem]
  constructor
  · intro h
    obtain ⟨i, hg, hw, hp⟩ := h
    exact ⟨i, hg, (hW i) ▸ hw, hp⟩
  · intro h
    obtain ⟨i, hg, hn, hp⟩ := h
    exact ⟨i, hg, (hW i).symm ▸ hn, hp⟩

lemma integrable_term {m : ℕ} (i : Fin (m + 1)) (μ : Fin (m + 1) → ℝ) (c : ℝ) :
    Integrable (fun t => (Icc (-c) c).indicator
      (fun t => gaussianPDFReal 0 1 t *
        ∏ j : Fin m, Src.S_mo_162664.Φ (t + μ i - μ (i.succAbove j))) t) := by
  haveI : IsProbabilityMeasure (gaussianReal (0:ℝ) 1) := inferInstance
  have hφ : Integrable (fun t => (Icc (-c) c).indicator (gaussianPDFReal 0 1) t) :=
    (integrable_gaussianPDFReal 0 1).indicator measurableSet_Icc
  apply hφ.mono'
  · apply Measurable.aestronglyMeasurable
    apply Measurable.indicator _ measurableSet_Icc
    exact (measurable_gaussianPDFReal 0 1).mul
      (Finset.measurable_prod _ fun j _ =>
        (monotone_cdf (gaussianReal 0 1)).measurable.comp
          ((measurable_id.add measurable_const).sub measurable_const))
  · apply ae_of_all
    intro t
    by_cases ht : t ∈ Icc (-c) c
    · simp only [Set.indicator_of_mem ht, Real.norm_eq_abs]
      have hprod0 : 0 ≤ ∏ j : Fin m, Src.S_mo_162664.Φ (t + μ i - μ (i.succAbove j)) :=
        Finset.prod_nonneg fun j _ => cdf_nonneg (gaussianReal 0 1) _
      have hprod1 : ∏ j : Fin m, Src.S_mo_162664.Φ (t + μ i - μ (i.succAbove j)) ≤ 1 :=
        Finset.prod_le_one (fun j _ => cdf_nonneg (gaussianReal 0 1) _)
          (fun j _ => cdf_le_one (gaussianReal 0 1) _)
      rw [abs_of_nonneg (mul_nonneg (gaussianPDFReal_nonneg 0 1 t) hprod0)]
      exact mul_le_of_le_one_right (gaussianPDFReal_nonneg 0 1 t) hprod1
    · simp [Set.indicator_of_notMem ht]

lemma h_integrand_eq {m : ℕ} (μ : Fin (m + 1) → ℝ) (t : ℝ) :
    (gaussianPDFReal 0 1 t / Src.S_mo_162664.Φ t) *
        (∑ i : Fin (m + 1), ∏ j : Fin (m + 1),
          Src.S_mo_162664.Φ (t + μ i - μ j)) =
      gaussianPDFReal 0 1 t *
        ∑ i : Fin (m + 1), ∏ j : Fin m,
          Src.S_mo_162664.Φ (t + μ i - μ (i.succAbove j)) := by
  have hPhi : Src.S_mo_162664.Φ t ≠ 0 := ne_of_gt (Phi_pos t)
  have hprod : ∀ i : Fin (m + 1),
      ∏ j : Fin (m + 1), Src.S_mo_162664.Φ (t + μ i - μ j) =
        Src.S_mo_162664.Φ t *
          ∏ j : Fin m, Src.S_mo_162664.Φ (t + μ i - μ (i.succAbove j)) := by
    intro i
    have h := Fin.prod_univ_succAbove
      (fun j : Fin (m + 1) => Src.S_mo_162664.Φ (t + μ i - μ j)) i
    simpa using h
  calc
    (gaussianPDFReal 0 1 t / Src.S_mo_162664.Φ t) *
        (∑ i : Fin (m + 1), ∏ j : Fin (m + 1),
          Src.S_mo_162664.Φ (t + μ i - μ j)) =
        (gaussianPDFReal 0 1 t / Src.S_mo_162664.Φ t) *
          ∑ i : Fin (m + 1), Src.S_mo_162664.Φ t *
            ∏ j : Fin m, Src.S_mo_162664.Φ (t + μ i - μ (i.succAbove j)) := by
          congr 1
          apply Finset.sum_congr rfl
          intro i hi
          exact hprod i
    _ = (gaussianPDFReal 0 1 t / Src.S_mo_162664.Φ t) *
        (Src.S_mo_162664.Φ t *
          ∑ i : Fin (m + 1), ∏ j : Fin m,
            Src.S_mo_162664.Φ (t + μ i - μ (i.succAbove j))) := by
          rw [← Finset.mul_sum]
    _ = gaussianPDFReal 0 1 t *
        ∑ i : Fin (m + 1), ∏ j : Fin m,
          Src.S_mo_162664.Φ (t + μ i - μ (i.succAbove j)) := by
          field_simp [hPhi]

lemma gam_inter_Gset_real {m : ℕ} (μ : Fin (m + 1) → ℝ) {s : Set (Fin (m + 1) → ℝ)} :
    (gam (m + 1)).real (Gset μ ∩ s) = (gam (m + 1)).real s := by
  haveI := gam_prob (m + 1)
  have hG : ∀ᵐ ε ∂(gam (m + 1)), ε ∈ Gset μ := by
    rw [ae_mem_iff_measure_eq (Gset_measurable μ).nullMeasurableSet]
    simp [gam_Gset μ]
  unfold Measure.real
  rw [Measure.measure_inter_eq_of_ae hG]

lemma h_eq_gam {m : ℕ} (μ : Fin (m + 1) → ℝ) {c : ℝ} (hc : 0 ≤ c) :
    Src.S_mo_162664.h c μ =
      (gam (m + 1)).real (WEv μ (fun x => x ∈ Icc (-c) c)) := by
  have hP : MeasurableSet {x : ℝ | x ∈ Icc (-c) c} := measurableSet_Icc
  have hpiece : ∀ i : Fin (m + 1), (gam (m + 1)).real
        ((Gset μ ∩ Wset μ i) ∩ {ε | ε i ∈ Icc (-c) c}) =
        ∫ t in Icc (-c) c, gaussianPDFReal 0 1 t *
          ∏ j : Fin m, Src.S_mo_162664.Φ (t + μ i - μ (i.succAbove j)) := by
    intro i
    have hset : (Gset μ ∩ Wset μ i) ∩ {ε | ε i ∈ Icc (-c) c} =
        Gset μ ∩ {ε : Fin (m + 1) → ℝ | ε i ∈ Icc (-c) c ∧
          ∀ j : Fin m, ε (i.succAbove j) ≤ ε i + μ i - μ (i.succAbove j)} := by
      ext ε
      constructor
      · intro h
        obtain ⟨⟨hg, hw⟩, hp⟩ := h
        refine ⟨hg, hp, ?_⟩
        intro j
        have hk : i.succAbove j ≠ i := Fin.succAbove_ne i j
        have hlt := (Wset_mem μ i ε).mp hw (i.succAbove j) hk
        linarith
      · intro h
        obtain ⟨hg, hp, hweak⟩ := h
        refine ⟨⟨hg, ?_⟩, hp⟩
        apply (Wset_mem μ i ε).mpr
        intro k hk
        obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hk
        have hle := hweak j
        have hne : μ (i.succAbove j) + ε (i.succAbove j) ≠ μ i + ε i :=
          (Gset_eq μ ε).mp hg |>.1 _ _ (Fin.succAbove_ne i j)
        have hle' : μ (i.succAbove j) + ε (i.succAbove j) ≤ μ i + ε i := by linarith
        exact lt_of_le_of_ne hle' hne
    rw [hset, gam_inter_Gset_real μ]
    exact gam_term i μ (Icc (-c) c) measurableSet_Icc
  unfold Src.S_mo_162664.h
  rw [intervalIntegral.integral_of_le (neg_le_self hc)]
  rw [setIntegral_congr_set Ioc_ae_eq_Icc]
  rw [setIntegral_congr_fun measurableSet_Icc (fun t _ => h_integrand_eq μ t)]
  rw [setIntegral_congr_fun measurableSet_Icc
    (fun t _ => Finset.mul_sum Finset.univ _ (gaussianPDFReal 0 1 t))]
  rw [integral_finsetSum Finset.univ
    (fun i _ => (integrable_indicator_iff measurableSet_Icc).mp (integrable_term i μ c))]
  rw [gam_WEv_real μ hP]
  exact Finset.sum_congr rfl (fun i _ => (hpiece i).symm)

lemma gam_real_union3 {m : ℕ} {s t u : Set (Fin (m + 1) → ℝ)}
    (hd1 : Disjoint s t) (hd2 : Disjoint (s ∪ t) u)
    (ht : MeasurableSet t) (hu : MeasurableSet u) :
    (gam (m + 1)).real (s ∪ t ∪ u) =
      (gam (m + 1)).real s + (gam (m + 1)).real t + (gam (m + 1)).real u := by
  haveI := gam_prob (m + 1)
  rw [measureReal_union hd2 hu, measureReal_union hd1 ht]

set_option maxHeartbeats 800000 in
lemma gam_E0_le_E {m : ℕ} (μ : Fin (m + 1) → ℝ) (c : ℝ) (hc : 0 ≤ c)
    (hBC : (gam (m + 1)).real
        (WEv μ (fun x => x < -c) ∩ NEv μ (fun x => x ∈ Icc (-c) c)) ≤
      (gam (m + 1)).real
        (NEv μ (fun x => c < x) ∩ WEv μ (fun x => x ∈ Icc (-c) c))) :
    (gam (m + 1)).real (NEv μ (fun x => x ∈ Icc (-c) c)) ≤
      (gam (m + 1)).real (WEv μ (fun x => x ∈ Icc (-c) c)) := by
  haveI := gam_prob (m + 1)
  have hmeasL : MeasurableSet (WEv μ (fun x => x < -c)) :=
    WEv_measurable μ (measurableSet_lt measurable_id measurable_const)
  have hmeasE : MeasurableSet (WEv μ (fun x => x ∈ Icc (-c) c)) :=
    WEv_measurable μ measurableSet_Icc
  have hmeasR : MeasurableSet (WEv μ (fun x => c < x)) :=
    WEv_measurable μ (measurableSet_lt measurable_const measurable_id)
  have hmeasL0 : MeasurableSet (NEv μ (fun x => x < -c)) :=
    NEv_measurable μ (measurableSet_lt measurable_id measurable_const)
  have hmeasE0 : MeasurableSet (NEv μ (fun x => x ∈ Icc (-c) c)) :=
    NEv_measurable μ measurableSet_Icc
  have hmeasR0 : MeasurableSet (NEv μ (fun x => c < x)) :=
    NEv_measurable μ (measurableSet_lt measurable_const measurable_id)
  have hmeasB : MeasurableSet
      (WEv μ (fun x => x < -c) ∩ NEv μ (fun x => x ∈ Icc (-c) c)) :=
    hmeasL.inter hmeasE0
  have hmeasA : MeasurableSet
      (WEv μ (fun x => x < -c) ∩ NEv μ (fun x => c < x)) :=
    hmeasL.inter hmeasR0
  have hmeasC : MeasurableSet
      (NEv μ (fun x => c < x) ∩ WEv μ (fun x => x ∈ Icc (-c) c)) :=
    hmeasR0.inter hmeasE
  have hmeasA' : MeasurableSet
      (NEv μ (fun x => c < x) ∩ WEv μ (fun x => x < -c)) :=
    hmeasR0.inter hmeasL
  -- Disjointness for the winner decomposition G = L ∪ E ∪ R
  have hdLE : Disjoint (WEv μ (fun x => x < -c)) (WEv μ (fun x => x ∈ Icc (-c) c)) :=
    WEv_disjoint μ (fun x hx hxI => (not_le_of_gt hx) hxI.1)
  have hdLR : Disjoint (WEv μ (fun x => x < -c)) (WEv μ (fun x => c < x)) :=
    WEv_disjoint μ (fun x hx hgt => lt_irrefl x (lt_trans hx (lt_of_le_of_lt (neg_le_self hc) hgt)))
  have hdER : Disjoint (WEv μ (fun x => x ∈ Icc (-c) c)) (WEv μ (fun x => c < x)) :=
    WEv_disjoint μ (fun x hxI hgt => (not_le_of_gt hgt) hxI.2)
  have hdLER : Disjoint
      (WEv μ (fun x => x < -c) ∪ WEv μ (fun x => x ∈ Icc (-c) c))
      (WEv μ (fun x => c < x)) :=
    disjoint_union_left.2 ⟨hdLR, hdER⟩
  -- Disjointness for the noise decomposition G = L0 ∪ E0 ∪ R0
  have hdL0E0 : Disjoint (NEv μ (fun x => x < -c)) (NEv μ (fun x => x ∈ Icc (-c) c)) :=
    NEv_disjoint μ (fun x hx hxI => (not_le_of_gt hx) hxI.1)
  have hdL0R0 : Disjoint (NEv μ (fun x => x < -c)) (NEv μ (fun x => c < x)) :=
    NEv_disjoint μ (fun x hx hgt => lt_irrefl x (lt_trans hx (lt_of_le_of_lt (neg_le_self hc) hgt)))
  have hdE0R0 : Disjoint (NEv μ (fun x => x ∈ Icc (-c) c)) (NEv μ (fun x => c < x)) :=
    NEv_disjoint μ (fun x hxI hgt => (not_le_of_gt hgt) hxI.2)
  have hdL0E0R0 : Disjoint
      (NEv μ (fun x => x < -c) ∪ NEv μ (fun x => x ∈ Icc (-c) c))
      (NEv μ (fun x => c < x)) :=
    disjoint_union_left.2 ⟨hdL0R0, hdE0R0⟩
  -- Disjointness for L = L0 ∪ B ∪ A
  have hdL0B : Disjoint (NEv μ (fun x => x < -c))
      (WEv μ (fun x => x < -c) ∩ NEv μ (fun x => x ∈ Icc (-c) c)) := by
    apply Set.disjoint_left.2
    intro x hxL0 hxB
    exact hdL0E0.le_bot ⟨hxL0, hxB.2⟩
  have hdL0A : Disjoint (NEv μ (fun x => x < -c))
      (WEv μ (fun x => x < -c) ∩ NEv μ (fun x => c < x)) := by
    apply Set.disjoint_left.2
    intro x hxL0 hxA
    exact hdL0R0.le_bot ⟨hxL0, hxA.2⟩
  have hdBA : Disjoint
      (WEv μ (fun x => x < -c) ∩ NEv μ (fun x => x ∈ Icc (-c) c))
      (WEv μ (fun x => x < -c) ∩ NEv μ (fun x => c < x)) := by
    apply Set.disjoint_left.2
    intro x hxB hxA
    exact hdE0R0.le_bot ⟨hxB.2, hxA.2⟩
  have hdL0BA : Disjoint
      (NEv μ (fun x => x < -c) ∪
        (WEv μ (fun x => x < -c) ∩ NEv μ (fun x => x ∈ Icc (-c) c)))
      (WEv μ (fun x => x < -c) ∩ NEv μ (fun x => c < x)) :=
    disjoint_union_left.2 ⟨hdL0A, hdBA⟩
  -- Disjointness for R0 = A' ∪ C ∪ R
  have hdA'C : Disjoint
      (NEv μ (fun x => c < x) ∩ WEv μ (fun x => x < -c))
      (NEv μ (fun x => c < x) ∩ WEv μ (fun x => x ∈ Icc (-c) c)) := by
    apply Set.disjoint_left.2
    intro x hxA' hxC
    exact hdLE.le_bot ⟨hxA'.2, hxC.2⟩
  have hdA'R : Disjoint
      (NEv μ (fun x => c < x) ∩ WEv μ (fun x => x < -c))
      (WEv μ (fun x => c < x)) := by
    apply Set.disjoint_left.2
    intro x hxA' hxR
    exact hdLR.le_bot ⟨hxA'.2, hxR⟩
  have hdCR : Disjoint
      (NEv μ (fun x => c < x) ∩ WEv μ (fun x => x ∈ Icc (-c) c))
      (WEv μ (fun x => c < x)) := by
    apply Set.disjoint_left.2
    intro x hxC hxR
    exact hdER.le_bot ⟨hxC.2, hxR⟩
  have hdA'CR : Disjoint
      (NEv μ (fun x => c < x) ∩ WEv μ (fun x => x < -c) ∪
        (NEv μ (fun x => c < x) ∩ WEv μ (fun x => x ∈ Icc (-c) c)))
      (WEv μ (fun x => c < x)) :=
    disjoint_union_left.2 ⟨hdA'R, hdCR⟩
  have hG := gam_Gset_real μ
  have hLdecomp := L_decomp μ c
  have hRdecomp := R0_decomp μ c
  have hGW := Gset_eq_WEv_union μ c
  have hGN := Gset_eq_NEv_union μ c
  have hWreal := gam_real_union3 hdLE hdLER hmeasE hmeasR
  rw [← hGW, hG] at hWreal
  have hNreal := gam_real_union3 hdL0E0 hdL0E0R0 hmeasE0 hmeasR0
  rw [← hGN, hG] at hNreal
  have hLreal := gam_real_union3 hdL0B hdL0BA hmeasB hmeasA
  rw [← hLdecomp] at hLreal
  have hRreal := gam_real_union3 hdA'C hdA'CR hmeasC hmeasR
  rw [← hRdecomp] at hRreal
  have hA' : (NEv μ (fun x => c < x) ∩ WEv μ (fun x => x < -c)) =
      (WEv μ (fun x => x < -c) ∩ NEv μ (fun x => c < x)) := Set.inter_comm _ _
  rw [hA'] at hRreal
  linarith

noncomputable def negCoord {m : ℕ} (i j : Fin (m + 1)) :
    (Fin (m + 1) → ℝ) → (Fin (m + 1) → ℝ) :=
  fun ε k => (if k = i ∨ k = j then (fun x : ℝ => -x) else id) (ε k)

noncomputable def swapCoord {m : ℕ} (i j : Fin (m + 1)) :
    (Fin (m + 1) → ℝ) → (Fin (m + 1) → ℝ) :=
  MeasurableEquiv.piCongrLeft (fun _ : Fin (m + 1) => ℝ) (Equiv.swap i j)

noncomputable def Tfun {m : ℕ} (i j : Fin (m + 1)) :
    (Fin (m + 1) → ℝ) → (Fin (m + 1) → ℝ) :=
  negCoord i j ∘ swapCoord i j

lemma Tfun_apply_i {m : ℕ} {i j : Fin (m + 1)} (hij : i ≠ j)
    (ε : Fin (m + 1) → ℝ) : Tfun i j ε i = - ε j := by
  simp [Tfun, negCoord, swapCoord, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]

lemma Tfun_apply_j {m : ℕ} {i j : Fin (m + 1)} (hij : i ≠ j)
    (ε : Fin (m + 1) → ℝ) : Tfun i j ε j = - ε i := by
  simp [Tfun, negCoord, swapCoord, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]

lemma Tfun_apply_other {m : ℕ} {i j k : Fin (m + 1)} (hki : k ≠ i) (hkj : k ≠ j)
    (ε : Fin (m + 1) → ℝ) : Tfun i j ε k = ε k := by
  simp [Tfun, negCoord, swapCoord, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft,
    hki, hkj, Equiv.swap_apply_of_ne_of_ne hki hkj]

lemma measurePreserving_neg_gaussian :
    MeasurePreserving (fun x : ℝ => -x) (gaussianReal 0 1) (gaussianReal 0 1) := by
  refine ⟨measurable_neg, ?_⟩
  rw [gaussianReal_map_neg]
  simp

lemma measurePreserving_negCoord {m : ℕ} (i j : Fin (m + 1)) :
    MeasurePreserving (negCoord i j) (gam (m + 1)) (gam (m + 1)) := by
  haveI : ∀ k : Fin (m + 1), SigmaFinite (gaussianReal (0:ℝ) 1) := fun _ => inferInstance
  have h := measurePreserving_pi (μ := fun _ : Fin (m + 1) => gaussianReal 0 1)
    (ν := fun _ : Fin (m + 1) => gaussianReal 0 1)
    (f := fun k : Fin (m + 1) => if k = i ∨ k = j then (fun x : ℝ => -x) else id)
    (fun k => by
      by_cases hk : k = i ∨ k = j
      · simp only [hk, if_true]
        exact measurePreserving_neg_gaussian
      · simp only [hk, if_false]
        exact MeasurePreserving.id _)
  exact h

lemma measurePreserving_swapCoord {m : ℕ} (i j : Fin (m + 1)) :
    MeasurePreserving (swapCoord i j) (gam (m + 1)) (gam (m + 1)) := by
  have h := measurePreserving_piCongrLeft (μ := fun _ : Fin (m + 1) => gaussianReal 0 1)
    (f := Equiv.swap i j)
  exact h

lemma measurePreserving_Tfun {m : ℕ} (i j : Fin (m + 1)) :
    MeasurePreserving (Tfun i j) (gam (m + 1)) (gam (m + 1)) :=
  (measurePreserving_negCoord i j).comp (measurePreserving_swapCoord i j)

lemma gam_affine_hyperplane {m : ℕ} (i j : Fin (m + 1)) (hij : i ≠ j) (a d : ℝ) :
    gam (m + 1) {ε : Fin (m + 1) → ℝ | ε i = a * ε j + d} = 0 := by
  obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hij
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) j
  let S : Set (ℝ × (Fin m → ℝ)) := {p | p.2 k = a * p.1 + d}
  have hS : MeasurableSet S := by
    exact measurableSet_eq_fun ((measurable_pi_apply k).comp measurable_snd)
      ((measurable_const.mul measurable_fst).add measurable_const)
  have hmp : MeasurePreserving e (gam (m + 1))
      ((gaussianReal 0 1).prod (Measure.pi (fun l : Fin m => gaussianReal 0 1))) := by
    exact measurePreserving_piFinSuccAbove (fun _ => gaussianReal 0 1) j
  have hH : {ε : Fin (m + 1) → ℝ | ε (j.succAbove k) = a * ε j + d} = e ⁻¹' S := by
    rfl
  have hγ : gam (m + 1) {ε : Fin (m + 1) → ℝ | ε (j.succAbove k) = a * ε j + d} =
      ((gaussianReal 0 1).prod (Measure.pi (fun l : Fin m => gaussianReal 0 1))) S := by
    rw [hH]
    calc
      gam (m + 1) (e ⁻¹' S) = (Measure.map e (gam (m + 1))) S :=
        (Measure.map_apply hmp.measurable hS).symm
      _ = _ := by rw [hmp.map_eq]
  rw [hγ, Measure.prod_apply hS]
  have hzero : ∀ t : ℝ,
      (Measure.pi (fun l : Fin m => gaussianReal 0 1)) (Prod.mk t ⁻¹' S) = 0 := by
    intro t
    haveI : NullSingletonClass (gaussianReal (0:ℝ) 1) := nullSingletonClass_gaussianReal (by norm_num)
    have hsec : Prod.mk t ⁻¹' S = {u : Fin m → ℝ | u k = a * t + d} := rfl
    rw [hsec]
    have hset : {u : Fin m → ℝ | u k = a * t + d} =
        Set.pi Set.univ (fun l => if l = k then {a * t + d} else Set.univ) := by
      ext u
      by_cases hl : u k = a * t + d <;> simp [Set.pi, Set.mem_univ, hl]
    rw [hset, Measure.pi_pi]
    apply Finset.prod_eq_zero (Finset.mem_univ k)
    simp
  simp [hzero]

def GoodCond {m : ℕ} (μ : Fin (m + 1) → ℝ) (i j : Fin (m + 1)) :
    Set (Fin (m + 1) → ℝ) :=
  ⋂ k : {k : Fin (m + 1) // k ≠ i ∧ k ≠ j},
    ({ε | ε k.1 ≠ - ε j} ∩ {ε | ε k.1 ≠ μ j - μ k.1 - ε i})

lemma GoodCond_mem {m : ℕ} (μ : Fin (m + 1) → ℝ) {i j : Fin (m + 1)}
    (ε : Fin (m + 1) → ℝ) :
    ε ∈ GoodCond μ i j ↔
      ∀ k : Fin (m + 1), k ≠ i → k ≠ j →
        ε k ≠ - ε j ∧ ε k ≠ μ j - μ k - ε i := by
  constructor
  · intro h k hki hkj
    have hk := Set.mem_iInter.mp h ⟨k, hki, hkj⟩
    exact hk
  · intro h
    apply Set.mem_iInter.mpr
    intro k
    exact h k.1 k.2.1 k.2.2

lemma GoodCond_measurable {m : ℕ} (μ : Fin (m + 1) → ℝ) (i j : Fin (m + 1)) :
    MeasurableSet (GoodCond μ i j) := by
  apply MeasurableSet.iInter
  intro k
  apply MeasurableSet.inter
  · exact (measurableSet_eq_fun (by fun_prop) (by fun_prop)).compl
  · exact (measurableSet_eq_fun (by fun_prop) (by fun_prop)).compl

def Bpiece {m : ℕ} (μ : Fin (m + 1) → ℝ) (c : ℝ) (p : Fin (m + 1) × Fin (m + 1)) :
    Set (Fin (m + 1) → ℝ) :=
  Gset μ ∩ Wset μ p.1 ∩ Nset p.2 ∩ {ε | ε p.1 < -c} ∩ {ε | ε p.2 ∈ Icc (-c) c}

lemma Bpiece_measurable {m : ℕ} (μ : Fin (m + 1) → ℝ) (c : ℝ)
    (p : Fin (m + 1) × Fin (m + 1)) : MeasurableSet (Bpiece μ c p) := by
  apply MeasurableSet.inter
  · apply MeasurableSet.inter
    · apply MeasurableSet.inter
      · exact (Gset_measurable μ).inter (Wset_measurable μ p.1)
      · exact Nset_measurable p.2
    · exact measurableSet_lt (measurable_pi_apply p.1) measurable_const
  · exact measurableSet_Icc.preimage (measurable_pi_apply p.2)

lemma gam_inter_of_ae_real {m : ℕ} {t s : Set (Fin (m + 1) → ℝ)}
    (h : ∀ᵐ ε ∂(gam (m + 1)), ε ∈ t) :
    (gam (m + 1)).real (t ∩ s) = (gam (m + 1)).real s := by
  unfold Measure.real
  rw [Measure.measure_inter_eq_of_ae h]

lemma gam_Bgood_real {m : ℕ} (μ : Fin (m + 1) → ℝ) (c : ℝ)
    {i j : Fin (m + 1)} (hij : i ≠ j) :
    (gam (m + 1)).real (Bpiece μ c (i, j) ∩ GoodCond μ i j) =
      (gam (m + 1)).real (Bpiece μ c (i, j)) := by
  have hae : ∀ᵐ ε ∂(gam (m + 1)), ε ∈ GoodCond μ i j := by
    rw [GoodCond]
    simp only [Set.mem_iInter, Set.mem_inter_iff, Set.mem_setOf_eq]
    rw [ae_all_iff]
    intro k
    have h1 : ∀ᵐ ε ∂(gam (m + 1)), ε k.1 ≠ - ε j := by
      have hh := measure_eq_zero_iff_ae_notMem.mp
        (gam_affine_hyperplane k.1 j k.2.2 (-1) 0)
      simpa using hh
    have h2 : ∀ᵐ ε ∂(gam (m + 1)), ε k.1 ≠ μ j - μ k.1 - ε i := by
      have hh := measure_eq_zero_iff_ae_notMem.mp
        (gam_affine_hyperplane k.1 i k.2.1 (-1) (μ j - μ k.1))
      filter_upwards [hh] with ε hε
      intro heq
      apply hε
      linarith
    filter_upwards [h1, h2] with ε hh1 hh2
    exact ⟨hh1, hh2⟩
  rw [Set.inter_comm, gam_inter_of_ae_real hae]

def Cpiece {m : ℕ} (μ : Fin (m + 1) → ℝ) (c : ℝ) (p : Fin (m + 1) × Fin (m + 1)) :
    Set (Fin (m + 1) → ℝ) :=
  Gset μ ∩ Wset μ p.1 ∩ Nset p.2 ∩ {η | c < η p.2} ∩ {η | η p.1 ∈ Icc (-c) c}

lemma Cpiece_subset_C {m : ℕ} (μ : Fin (m + 1) → ℝ) (c : ℝ)
    (p : Fin (m + 1) × Fin (m + 1)) :
    Cpiece μ c p ⊆ NEv μ (fun x => c < x) ∩ WEv μ (fun x => x ∈ Icc (-c) c) := by
  intro η hη
  obtain ⟨⟨⟨⟨hg, hw⟩, hn⟩, hgt⟩, hcc⟩ := hη
  exact ⟨(NEv_mem μ (fun x => c < x) η).mpr ⟨p.2, hg, hn, hgt⟩,
    (WEv_mem μ (fun x => x ∈ Icc (-c) c) η).mpr ⟨p.1, hg, hw, hcc⟩⟩

lemma Cpiece_disjoint {m : ℕ} (μ : Fin (m + 1) → ℝ) (c : ℝ)
    {p q : Fin (m + 1) × Fin (m + 1)} (hpq : p ≠ q) :
    Disjoint (Cpiece μ c p) (Cpiece μ c q) := by
  apply Set.disjoint_left.2
  intro η hp hq
  apply hpq
  obtain ⟨⟨⟨⟨_, hi⟩, hj⟩, _⟩, _⟩ := hp
  obtain ⟨⟨⟨⟨_, hi'⟩, hj'⟩, _⟩, _⟩ := hq
  exact Prod.ext (Wset_unique μ hi hi') (Nset_unique hj hj')

set_option maxHeartbeats 800000 in
lemma image_Bgood_subset_Cpiece {m : ℕ} (μ : Fin (m + 1) → ℝ) (c : ℝ) (hc : 0 ≤ c)
    {i j : Fin (m + 1)} (hij : i ≠ j) :
    Tfun i j '' (Bpiece μ c (i, j) ∩ GoodCond μ i j) ⊆
      Cpiece μ c (i, j) := by
  intro η hη
  obtain ⟨ε, hε, rfl⟩ := hη
  obtain ⟨hB, hgood⟩ := hε
  obtain ⟨⟨⟨⟨hg, hi⟩, hj⟩, hilt⟩, hjin⟩ := hB
  change ε i < -c at hilt
  change ε j ∈ Icc (-c) c at hjin
  have hgood' := (GoodCond_mem μ ε).mp hgood
  have hN : Tfun i j ε ∈ Nset j := by
    apply (Nset_mem j (Tfun i j ε)).mpr
    intro k hk
    by_cases hki : k = i
    · subst k
      rw [Tfun_apply_i hij, Tfun_apply_j hij]
      have hge := hjin.1
      linarith
    · rw [Tfun_apply_other hki hk, Tfun_apply_j hij]
      have hklt := (Nset_mem j ε).mp hj k hk
      have hle := hjin.2
      linarith
  have hW : Tfun i j ε ∈ Wset μ i := by
    apply (Wset_mem μ i (Tfun i j ε)).mpr
    intro k hk
    by_cases hkj : k = j
    · subst k
      rw [Tfun_apply_j hij, Tfun_apply_i hij]
      have hwij := (Wset_mem μ i ε).mp hi j (fun h => hij h.symm)
      linarith
    · rw [Tfun_apply_i hij, Tfun_apply_other hk hkj]
      have hwin := (Wset_mem μ i ε).mp hi k hk
      have hle := hjin.2
      linarith
  have hNgt : c < Tfun i j ε j := by
    rw [Tfun_apply_j hij]
    linarith
  have hIcc : Tfun i j ε i ∈ Icc (-c) c := by
    rw [Tfun_apply_i hij]
    exact ⟨by linarith [hjin.2], by linarith [hjin.1]⟩
  have hGη : Tfun i j ε ∈ Gset μ := by
    apply (Gset_eq μ (Tfun i j ε)).mpr
    constructor
    · intro k l hkl
      by_cases hki : k = i
      · subst k
        by_cases hlj : l = j
        · subst l
          rw [Tfun_apply_i hij, Tfun_apply_j hij]
          intro hXY
          apply ((Gset_eq μ ε).mp hg).1 i j hij
          linarith
        · have hli : l ≠ i := fun h => hkl h.symm
          rw [Tfun_apply_i hij, Tfun_apply_other hli hlj]
          have hwin := (Wset_mem μ i ε).mp hi l hli
          have hle := hjin.2
          intro hXY
          have hlt' : μ l + ε l < μ i - ε j := by linarith
          linarith
      · by_cases hkj : k = j
        · subst k
          by_cases hli : l = i
          · subst l
            rw [Tfun_apply_j hij, Tfun_apply_i hij]
            intro hXY
            apply ((Gset_eq μ ε).mp hg).1 i j hij
            linarith
          · have hlj : l ≠ j := fun h => hkl h.symm
            rw [Tfun_apply_j hij, Tfun_apply_other hli hlj]
            have hgd := (hgood' l hli hlj).2
            intro hXY
            apply hgd
            linarith
        · by_cases hli : l = i
          · subst l
            rw [Tfun_apply_other hki hkj, Tfun_apply_i hij]
            have hwin := (Wset_mem μ i ε).mp hi k hki
            have hle := hjin.2
            intro hXY
            have hlt' : μ k + ε k < μ i - ε j := by linarith
            linarith
          · by_cases hlj : l = j
            · subst l
              rw [Tfun_apply_other hki hkj, Tfun_apply_j hij]
              have hgd := (hgood' k hki hkj).2
              intro hXY
              apply hgd
              linarith
            · rw [Tfun_apply_other hki hkj, Tfun_apply_other hli hlj]
              exact ((Gset_eq μ ε).mp hg).1 k l hkl
    · intro k l hkl
      by_cases hki : k = i
      · subst k
        by_cases hlj : l = j
        · subst l
          rw [Tfun_apply_i hij, Tfun_apply_j hij]
          intro hηη
          apply ((Gset_eq μ ε).mp hg).2 i j hij
          linarith
        · have hli : l ≠ i := fun h => hkl h.symm
          rw [Tfun_apply_i hij, Tfun_apply_other hli hlj]
          have hgd := (hgood' l hli hlj).1
          intro hηη
          apply hgd
          linarith
      · by_cases hkj : k = j
        · subst k
          by_cases hli : l = i
          · subst l
            rw [Tfun_apply_j hij, Tfun_apply_i hij]
            intro hηη
            apply ((Gset_eq μ ε).mp hg).2 i j hij
            linarith
          · have hlj : l ≠ j := fun h => hkl h.symm
            rw [Tfun_apply_j hij, Tfun_apply_other hli hlj]
            have hklt := (Nset_mem j ε).mp hj l hlj
            have hle := hjin.2
            intro hηη
            linarith
        · by_cases hli : l = i
          · subst l
            rw [Tfun_apply_other hki hkj, Tfun_apply_i hij]
            have hgd := (hgood' k hki hkj).1
            intro hηη
            apply hgd
            linarith
          · by_cases hlj : l = j
            · subst l
              rw [Tfun_apply_other hki hkj, Tfun_apply_j hij]
              have hklt := (Nset_mem j ε).mp hj k hkj
              have hle := hjin.2
              intro hηη
              linarith
            · rw [Tfun_apply_other hki hkj, Tfun_apply_other hli hlj]
              exact ((Gset_eq μ ε).mp hg).2 k l hkl
  exact ⟨⟨⟨⟨hGη, hW⟩, hN⟩, hNgt⟩, hIcc⟩

lemma Tfun_involutive {m : ℕ} {i j : Fin (m + 1)} (hij : i ≠ j) :
    Function.Involutive (Tfun i j) := by
  intro ε
  funext k
  by_cases hki : k = i
  · subst k
    rw [Tfun_apply_i hij, Tfun_apply_j hij, neg_neg]
  · by_cases hkj : k = j
    · subst k
      rw [Tfun_apply_j hij, Tfun_apply_i hij, neg_neg]
    · rw [Tfun_apply_other hki hkj, Tfun_apply_other hki hkj]

lemma Bpiece_disjoint {m : ℕ} (μ : Fin (m + 1) → ℝ) (c : ℝ)
    {p q : Fin (m + 1) × Fin (m + 1)} (hpq : p ≠ q) :
    Disjoint (Bpiece μ c p) (Bpiece μ c q) := by
  apply Set.disjoint_left.2
  intro ε hp hq
  apply hpq
  obtain ⟨⟨⟨⟨_, hi⟩, hj⟩, _⟩, _⟩ := hp
  obtain ⟨⟨⟨⟨_, hi'⟩, hj'⟩, _⟩, _⟩ := hq
  exact Prod.ext (Wset_unique μ hi hi') (Nset_unique hj hj')

lemma B_eq_iUnion_pairs {m : ℕ} (μ : Fin (m + 1) → ℝ) (c : ℝ) :
    WEv μ (fun x => x < -c) ∩ NEv μ (fun x => x ∈ Icc (-c) c) =
      ⋃ p ∈ pairs m, Bpiece μ c p := by
  ext ε
  constructor
  · intro h
    obtain ⟨hW, hN⟩ := h
    obtain ⟨i, hg, hi, hilt⟩ := (WEv_mem μ _ ε).mp hW
    obtain ⟨j, _, hj, hjin⟩ := (NEv_mem μ _ ε).mp hN
    change ε i < -c at hilt
    change ε j ∈ Icc (-c) c at hjin
    have hij : i ≠ j := by
      intro hh
      subst j
      exact (not_le_of_gt hilt) hjin.1
    apply Set.mem_iUnion.2
    refine ⟨(i, j), Set.mem_iUnion.2 ⟨?_, ?_⟩⟩
    · simp [pairs, hij]
    · exact ⟨⟨⟨⟨hg, hi⟩, hj⟩, hilt⟩, hjin⟩
  · intro h
    obtain ⟨p, hp⟩ := Set.mem_iUnion.1 h
    obtain ⟨_, hb⟩ := Set.mem_iUnion.1 hp
    obtain ⟨⟨⟨⟨hg, hi⟩, hj⟩, hilt⟩, hjin⟩ := hb
    exact ⟨(WEv_mem μ _ ε).mpr ⟨p.1, hg, hi, hilt⟩,
      (NEv_mem μ _ ε).mpr ⟨p.2, hg, hj, hjin⟩⟩

lemma gam_image_real_of_involutive {m : ℕ} {f : (Fin (m + 1) → ℝ) → (Fin (m + 1) → ℝ)}
    (hfmp : MeasurePreserving f (gam (m + 1)) (gam (m + 1)))
    (hinv : Function.Involutive f) {s : Set (Fin (m + 1) → ℝ)} (hs : MeasurableSet s) :
    (gam (m + 1)).real (f '' s) = (gam (m + 1)).real s := by
  have himage : f '' s = f ⁻¹' s := congrFun hinv.image_eq_preimage_symm s
  rw [himage]
  exact hfmp.measureReal_preimage hs.nullMeasurableSet

lemma gam_image_measurable_of_involutive {m : ℕ}
    {f : (Fin (m + 1) → ℝ) → (Fin (m + 1) → ℝ)}
    (hfmp : MeasurePreserving f (gam (m + 1)) (gam (m + 1)))
    (hinv : Function.Involutive f) {s : Set (Fin (m + 1) → ℝ)} (hs : MeasurableSet s) :
    MeasurableSet (f '' s) := by
  have himage : f '' s = f ⁻¹' s := congrFun hinv.image_eq_preimage_symm s
  rw [himage]
  exact hfmp.measurable hs

lemma image_Bgood_disjoint {m : ℕ} (μ : Fin (m + 1) → ℝ) (c : ℝ) (hc : 0 ≤ c)
    {p q : Fin (m + 1) × Fin (m + 1)} (hp : p ∈ pairs m) (hq : q ∈ pairs m)
    (hpq : p ≠ q) :
    Disjoint (Tfun p.1 p.2 '' (Bpiece μ c p ∩ GoodCond μ p.1 p.2))
      (Tfun q.1 q.2 '' (Bpiece μ c q ∩ GoodCond μ q.1 q.2)) := by
  have hp' : p.1 ≠ p.2 := by simpa [pairs] using hp
  have hq' : q.1 ≠ q.2 := by simpa [pairs] using hq
  have hpsub : Tfun p.1 p.2 '' (Bpiece μ c p ∩ GoodCond μ p.1 p.2) ⊆ Cpiece μ c p := by
    cases p with
    | mk i j => exact image_Bgood_subset_Cpiece μ c hc hp'
  have hqsub : Tfun q.1 q.2 '' (Bpiece μ c q ∩ GoodCond μ q.1 q.2) ⊆ Cpiece μ c q := by
    cases q with
    | mk i j => exact image_Bgood_subset_Cpiece μ c hc hq'
  exact Disjoint.mono hpsub hqsub (Cpiece_disjoint μ c hpq)

set_option maxHeartbeats 800000 in
lemma gam_B_le_C {m : ℕ} (μ : Fin (m + 1) → ℝ) (c : ℝ) (hc : 0 ≤ c) :
    (gam (m + 1)).real
        (WEv μ (fun x => x < -c) ∩ NEv μ (fun x => x ∈ Icc (-c) c)) ≤
      (gam (m + 1)).real
        (NEv μ (fun x => c < x) ∩ WEv μ (fun x => x ∈ Icc (-c) c)) := by
  haveI := gam_prob (m + 1)
  have hBunion : (gam (m + 1)).real
        (WEv μ (fun x => x < -c) ∩ NEv μ (fun x => x ∈ Icc (-c) c)) =
        ∑ p ∈ pairs m, (gam (m + 1)).real (Bpiece μ c p) := by
    rw [B_eq_iUnion_pairs μ c]
    exact measureReal_biUnion_finset (fun p _ q _ hpq => Bpiece_disjoint μ c hpq)
      (fun p _ => Bpiece_measurable μ c p) (fun p _ => measure_ne_top _ _)
  have hpiece : ∀ p ∈ pairs m, (gam (m + 1)).real (Bpiece μ c p) =
        (gam (m + 1)).real (Tfun p.1 p.2 '' (Bpiece μ c p ∩ GoodCond μ p.1 p.2)) := by
    intro p hp
    have hp' : p.1 ≠ p.2 := by simpa [pairs] using hp
    cases p with
    | mk i j =>
      have h1 := gam_Bgood_real μ c hp'
      have h2 := gam_image_real_of_involutive (measurePreserving_Tfun i j)
        (Tfun_involutive hp')
        ((Bpiece_measurable μ c (i, j)).inter (GoodCond_measurable μ i j))
      exact h1.symm.trans h2.symm
  have himageUnion : (gam (m + 1)).real
        (⋃ p ∈ pairs m, Tfun p.1 p.2 '' (Bpiece μ c p ∩ GoodCond μ p.1 p.2)) =
        ∑ p ∈ pairs m, (gam (m + 1)).real
          (Tfun p.1 p.2 '' (Bpiece μ c p ∩ GoodCond μ p.1 p.2)) := by
    exact measureReal_biUnion_finset
      (fun p hp q hq hpq => image_Bgood_disjoint μ c hc hp hq hpq)
      (fun p hp => by
        have hp' : p.1 ≠ p.2 := by simpa [pairs] using hp
        exact gam_image_measurable_of_involutive (measurePreserving_Tfun p.1 p.2)
          (Tfun_involutive hp')
          ((Bpiece_measurable μ c p).inter (GoodCond_measurable μ p.1 p.2)))
      (fun p _ => measure_ne_top _ _)
  have hsub : (⋃ p ∈ pairs m, Tfun p.1 p.2 '' (Bpiece μ c p ∩ GoodCond μ p.1 p.2)) ⊆
        NEv μ (fun x => c < x) ∩ WEv μ (fun x => x ∈ Icc (-c) c) := by
    intro η hη
    obtain ⟨p, hp⟩ := Set.mem_iUnion.1 hη
    obtain ⟨hpP, him⟩ := Set.mem_iUnion.1 hp
    have hp' : p.1 ≠ p.2 := by simpa [pairs] using hpP
    cases p with
    | mk i j =>
      exact Cpiece_subset_C μ c (i, j) (image_Bgood_subset_Cpiece μ c hc hp' him)
  have hmono : (gam (m + 1)).real
        (⋃ p ∈ pairs m, Tfun p.1 p.2 '' (Bpiece μ c p ∩ GoodCond μ p.1 p.2)) ≤
        (gam (m + 1)).real
          (NEv μ (fun x => c < x) ∩ WEv μ (fun x => x ∈ Icc (-c) c)) :=
    measureReal_mono hsub (measure_ne_top _ _)
  calc
    (gam (m + 1)).real
        (WEv μ (fun x => x < -c) ∩ NEv μ (fun x => x ∈ Icc (-c) c)) =
        ∑ p ∈ pairs m, (gam (m + 1)).real (Bpiece μ c p) := hBunion
    _ = ∑ p ∈ pairs m, (gam (m + 1)).real
          (Tfun p.1 p.2 '' (Bpiece μ c p ∩ GoodCond μ p.1 p.2)) :=
        Finset.sum_congr rfl hpiece
    _ = (gam (m + 1)).real
          (⋃ p ∈ pairs m, Tfun p.1 p.2 '' (Bpiece μ c p ∩ GoodCond μ p.1 p.2)) :=
        himageUnion.symm
    _ ≤ (gam (m + 1)).real
          (NEv μ (fun x => c < x) ∩ WEv μ (fun x => x ∈ Icc (-c) c)) := hmono

lemma gam_NEv_real_indep {m : ℕ} (μ ν : Fin (m + 1) → ℝ) {P : ℝ → Prop}
    (hP : MeasurableSet {x | P x}) :
    (gam (m + 1)).real (NEv μ P) = (gam (m + 1)).real (NEv ν P) := by
  rw [gam_NEv_real μ hP, gam_NEv_real ν hP]
  apply Finset.sum_congr rfl
  intro j _
  have hμ : (gam (m + 1)).real ((Gset μ ∩ Nset j) ∩ {ε | P (ε j)}) =
        (gam (m + 1)).real (Nset j ∩ {ε | P (ε j)}) := by
    rw [Set.inter_assoc, gam_inter_Gset_real μ]
  have hν : (gam (m + 1)).real ((Gset ν ∩ Nset j) ∩ {ε | P (ε j)}) =
        (gam (m + 1)).real (Nset j ∩ {ε | P (ε j)}) := by
    rw [Set.inter_assoc, gam_inter_Gset_real ν]
  exact hμ.trans hν.symm

theorem Task.claim_holds : Src.S_mo_162664.Claim := by
  intro n hn c hc a μ ha
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hac : a = fun _ : Fin (m + 1) => a (Fin.last m) := by
    funext i
    exact ha i (Fin.last m)
  rw [hac]
  rw [h_eq_gam (fun _ : Fin (m + 1) => a (Fin.last m)) hc, h_eq_gam μ hc]
  rw [WEv_const_eq_NEv (a (Fin.last m)) (fun x => x ∈ Icc (-c) c)]
  rw [gam_NEv_real_indep (fun _ : Fin (m + 1) => a (Fin.last m)) μ (P := fun x => x ∈ Icc (-c) c) measurableSet_Icc]
  exact gam_E0_le_E μ c hc (gam_B_le_C μ c hc)

namespace Src.S_mo_162664.Bridge

lemma Phi_eq (t : ℝ) : OMA.S_mo_162664.Phi t = Src.S_mo_162664.Φ t := by
  rw [Phi_eq_real_measure]
  unfold OMA.S_mo_162664.Phi OMA.S_mo_162664.phi Measure.real
  rw [gaussianReal_apply_eq_integral 0 (by norm_num) (Iic t),
    ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Iic fun x _ => gaussianPDFReal_nonneg 0 1 x)]

lemma h_eq (n : ℕ) (c : ℝ) (μ : Fin n → ℝ) :
    OMA.S_mo_162664.h n c μ = Src.S_mo_162664.h c μ := by
  have hP : OMA.S_mo_162664.Phi = Src.S_mo_162664.Φ := funext Phi_eq
  unfold OMA.S_mo_162664.h Src.S_mo_162664.h
  rw [hP]
  rfl

end Src.S_mo_162664.Bridge

theorem OMA.solution : type_of% @OMA.S_mo_162664.main := by
  intro n hn c hc μ
  rw [Src.S_mo_162664.Bridge.h_eq, Src.S_mo_162664.Bridge.h_eq]
  exact Task.claim_holds n hn c hc.le (fun _ => 0) μ (fun _ _ => rfl)
