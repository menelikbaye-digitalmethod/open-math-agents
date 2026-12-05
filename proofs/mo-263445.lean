import OMAStatements.S_mo_263445
import Mathlib

namespace OMA.MO263445

open MeasureTheory
open scoped ENNReal

/-- Generalized Hölder inequality in `ℝ≥0∞` for a finite family of measurable functions
with positive weights summing to `1`. -/
private lemma lintegral_prod_rpow_le
    {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (g : ι → α → ℝ≥0∞) (hg : ∀ j ∈ s, Measurable (g j))
    (w : ι → ℝ) (hw_pos : ∀ j ∈ s, 0 < w j) (hw_sum : ∑ j ∈ s, w j = 1) :
    ∫⁻ x, ∏ j ∈ s, (g j x) ^ (w j) ∂μ ≤ ∏ j ∈ s, (∫⁻ x, g j x ∂μ) ^ (w j) := by
  induction s using Finset.induction_on generalizing w with
  | empty =>
    simp at hw_sum
  | @insert a t ha ih =>
    by_cases ht : t = ∅
    · subst ht
      simp at hw_sum
      simp [hw_sum]
    · have ht_ne : t.Nonempty := Finset.nonempty_iff_ne_empty.mpr ht
      set W : ℝ := ∑ j ∈ t, w j with hW_def
      have hW_pos : 0 < W :=
        Finset.sum_pos (fun j hj => hw_pos j (Finset.mem_insert_of_mem hj)) ht_ne
      have hwa_pos : 0 < w a := hw_pos a (Finset.mem_insert_self a t)
      have hsum : w a + W = 1 := by
        simpa [hW_def, Finset.sum_insert ha] using hw_sum
      have hpq : (1 / w a).HolderConjugate (1 / W) := by
        rw [Real.holderConjugate_iff]
        refine ⟨?_, ?_⟩
        · rw [lt_div_iff₀ hwa_pos]
          linarith
        · simp [hsum]
      have hma : Measurable (fun x => (g a x) ^ (w a)) :=
        (hg a (Finset.mem_insert_self a t)).pow_const (w a)
      have hmt : Measurable (fun x => ∏ j ∈ t, (g j x) ^ (w j)) :=
        Finset.measurable_prod t (fun j hj => (hg j (Finset.mem_insert_of_mem hj)).pow_const (w j))
      have hstep :
          ∫⁻ x, ∏ j ∈ insert a t, (g j x) ^ (w j) ∂μ ≤
            (∫⁻ x, ((g a x) ^ (w a)) ^ (1 / w a) ∂μ) ^ (1 / (1 / w a)) *
              (∫⁻ x, (∏ j ∈ t, (g j x) ^ (w j)) ^ (1 / W) ∂μ) ^ (1 / (1 / W)) := by
        have hrew :
            (fun x => ∏ j ∈ insert a t, (g j x) ^ (w j)) =
              (fun x => (g a x) ^ (w a)) * (fun x => ∏ j ∈ t, (g j x) ^ (w j)) := by
          ext x
          exact Finset.prod_insert ha
        rw [hrew]
        exact ENNReal.lintegral_mul_le_Lp_mul_Lq μ hpq hma.aemeasurable hmt.aemeasurable
      have hfirst :
          (∫⁻ x, ((g a x) ^ (w a)) ^ (1 / w a) ∂μ) ^ (1 / (1 / w a)) =
            (∫⁻ x, g a x ∂μ) ^ (w a) := by
        rw [one_div_one_div]
        congr 1
        refine lintegral_congr (fun x => ?_)
        rw [← ENNReal.rpow_mul, mul_one_div_cancel hwa_pos.ne', ENNReal.rpow_one]
      have hsecond_int :
          ∫⁻ x, (∏ j ∈ t, (g j x) ^ (w j)) ^ (1 / W) ∂μ ≤
            ∏ j ∈ t, (∫⁻ x, g j x ∂μ) ^ (w j / W) := by
        have hrew2 :
            (fun x => (∏ j ∈ t, (g j x) ^ (w j)) ^ (1 / W)) =
              (fun x => ∏ j ∈ t, (g j x) ^ (w j / W)) := by
          ext x
          rw [← ENNReal.prod_rpow_of_nonneg (div_nonneg zero_le_one hW_pos.le)]
          refine Finset.prod_congr rfl (fun j _ => ?_)
          rw [← ENNReal.rpow_mul, mul_one_div]
        rw [hrew2]
        refine ih (fun j hj => hg j (Finset.mem_insert_of_mem hj)) (fun j => w j / W)
          (fun j hj => div_pos (hw_pos j (Finset.mem_insert_of_mem hj)) hW_pos) ?_
        rw [← Finset.sum_div, ← hW_def, div_self hW_pos.ne']
      have hsecond :
          (∫⁻ x, (∏ j ∈ t, (g j x) ^ (w j)) ^ (1 / W) ∂μ) ^ (1 / (1 / W)) ≤
            ∏ j ∈ t, (∫⁻ x, g j x ∂μ) ^ (w j) := by
        rw [one_div_one_div]
        calc
          (∫⁻ x, (∏ j ∈ t, (g j x) ^ (w j)) ^ (1 / W) ∂μ) ^ W
              ≤ (∏ j ∈ t, (∫⁻ x, g j x ∂μ) ^ (w j / W)) ^ W :=
                ENNReal.rpow_le_rpow hsecond_int hW_pos.le
          _ = ∏ j ∈ t, ((∫⁻ x, g j x ∂μ) ^ (w j / W)) ^ W :=
                (ENNReal.prod_rpow_of_nonneg hW_pos.le).symm
          _ = ∏ j ∈ t, (∫⁻ x, g j x ∂μ) ^ (w j) := by
                refine Finset.prod_congr rfl (fun j _ => ?_)
                rw [← ENNReal.rpow_mul, div_mul_cancel₀ _ hW_pos.ne']
      calc
        ∫⁻ x, ∏ j ∈ insert a t, (g j x) ^ (w j) ∂μ
            ≤ (∫⁻ x, g a x ∂μ) ^ (w a) *
                (∫⁻ x, (∏ j ∈ t, (g j x) ^ (w j)) ^ (1 / W) ∂μ) ^ (1 / (1 / W)) := by
              rwa [hfirst] at hstep
        _ ≤ (∫⁻ x, g a x ∂μ) ^ (w a) * ∏ j ∈ t, (∫⁻ x, g j x ∂μ) ^ (w j) :=
              mul_le_mul' le_rfl hsecond
        _ = ∏ j ∈ insert a t, (∫⁻ x, g j x ∂μ) ^ (w j) := by
              rw [Finset.prod_insert ha]

/-- Prepending a scalar `t : ℝ` to `x' : Fin d → ℝ`. -/
private def consR {d : ℕ} (t : ℝ) (x' : Fin d → ℝ) : Fin (d + 1) → ℝ :=
  Fin.cons t x'

/-- Restricting a subset `S ⊆ Fin (d + 1)` to `Fin d` by shifting indices via `Fin.succ`. -/
private def shiftSet {d : ℕ} (S : Finset (Fin (d + 1))) : Finset (Fin d) :=
  Finset.univ.filter (fun i : Fin d => i.succ ∈ S)

/-- Index equivalence between `shiftSet S` and `S` when `0 ∉ S`. -/
private def equivShiftOfNotMem {d : ℕ} (S : Finset (Fin (d + 1)))
    (h0 : (0 : Fin (d + 1)) ∉ S) : ↥(shiftSet S) ≃ ↥S where
  toFun i := ⟨i.1.succ, (Finset.mem_filter.mp i.2).2⟩
  invFun a :=
    ⟨a.1.pred (fun h => h0 (h ▸ a.2)),
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [Fin.succ_pred, a.2]⟩⟩
  left_inv i := by
    ext
    simp
  right_inv a := by
    ext
    simp [Fin.succ_pred]

/-- Index equivalence between `{a : S // a.1 ≠ 0}` and `shiftSet S`. -/
private def equivNeZeroShift {d : ℕ} (S : Finset (Fin (d + 1))) :
    {a : ↥S // a.1 ≠ 0} ≃ ↥(shiftSet S) where
  toFun a :=
    ⟨a.1.1.pred a.2,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [Fin.succ_pred, a.1.2]⟩⟩
  invFun i := ⟨⟨i.1.succ, (Finset.mem_filter.mp i.2).2⟩, Fin.succ_ne_zero i.1⟩
  left_inv a := by
    ext
    simp [Fin.succ_pred]
  right_inv i := by
    ext
    simp

/-- Splitting a function on `S` when `0 ∈ S` into its value at `0` and its restriction to
`shiftSet S`, preserving Lebesgue product measure. -/
private noncomputable def splitEquivOfMem {d : ℕ} (S : Finset (Fin (d + 1)))
    (h0 : (0 : Fin (d + 1)) ∈ S) :
    (↥S → ℝ) ≃ᵐ (ℝ × (↥(shiftSet S) → ℝ)) := by
  letI : Unique {a : ↥S // a.1 = 0} :=
    { default := ⟨⟨0, h0⟩, rfl⟩
      uniq := fun x => Subtype.ext (Subtype.ext x.2) }
  exact
    (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ↥S => ℝ) (fun a : ↥S => a.1 = 0)).trans
      ((MeasurableEquiv.funUnique {a : ↥S // a.1 = 0} ℝ).prodCongr
        (MeasurableEquiv.piCongrLeft (fun _ : ↥(shiftSet S) => ℝ) (equivNeZeroShift S)))

private lemma splitEquivOfMem_measurePreserving {d : ℕ} (S : Finset (Fin (d + 1)))
    (h0 : (0 : Fin (d + 1)) ∈ S) :
    MeasurePreserving (splitEquivOfMem S h0) volume volume := by
  let _inst : Unique {a : ↥S // a.1 = 0} :=
    { default := ⟨⟨0, h0⟩, rfl⟩
      uniq := fun x => Subtype.ext (Subtype.ext x.2) }
  have h1 :
      MeasurePreserving
        (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ↥S => ℝ) (fun a : ↥S => a.1 = 0))
        volume volume :=
    volume_preserving_piEquivPiSubtypeProd (fun _ : ↥S => ℝ) (fun a : ↥S => a.1 = 0)
  have h2 :
      MeasurePreserving (MeasurableEquiv.funUnique {a : ↥S // a.1 = 0} ℝ) volume volume := by
    convert volume_preserving_funUnique {a : ↥S // a.1 = 0} ℝ
  have h3 :
      MeasurePreserving
        (MeasurableEquiv.piCongrLeft (fun _ : ↥(shiftSet S) => ℝ) (equivNeZeroShift S))
        volume volume :=
    measurePreserving_piCongrLeft (fun _ : ↥(shiftSet S) => (volume : Measure ℝ))
      (equivNeZeroShift S)
  exact (h2.prod h3).comp h1

private lemma splitEquivOfMem_symm_apply {d : ℕ} (S : Finset (Fin (d + 1)))
    (h0 : (0 : Fin (d + 1)) ∈ S) (t : ℝ) (x' : Fin d → ℝ) :
    (splitEquivOfMem S h0).symm (t, fun i : ↥(shiftSet S) => x' i.1) =
      (fun a : ↥S => consR t x' a.1) := by
  apply (splitEquivOfMem S h0).injective
  rw [MeasurableEquiv.apply_symm_apply]
  apply Prod.ext
  · change t = consR t x' 0
    exact (Fin.cons_zero (α := fun _ => ℝ) t x').symm
  · ext i
    change x' i.1 =
      (Equiv.piCongrLeft (fun _ : ↥(shiftSet S) => ℝ) (equivNeZeroShift S)
        (fun a => consR t x' a.1.1)) i
    have hi : i = equivNeZeroShift S ((equivNeZeroShift S).symm i) :=
      ((equivNeZeroShift S).apply_symm_apply i).symm
    conv_rhs => rw [hi]
    rw [Equiv.piCongrLeft_apply_apply]
    change x' i.1 = Fin.cons (α := fun _ => ℝ) t x' i.1.succ
    exact (Fin.cons_succ (α := fun _ => ℝ) t x' i.1).symm

/-- General Finner inequality on `Fin d → ℝ` with Lebesgue measure. -/
private theorem finner_ineq :
    ∀ (d : ℕ) {ι : Type*} [Fintype ι] [DecidableEq ι]
      (S : ι → Finset (Fin d))
      (w : ι → ℝ), (∀ j, 0 < w j) →
      (∀ i : Fin d, ∑ j ∈ Finset.univ.filter (fun j => i ∈ S j), w j = 1) →
      ∀ (f : ∀ j : ι, (↥(S j) → ℝ) → ℝ≥0∞),
      (∀ j, Measurable (f j)) →
      ∫⁻ x : Fin d → ℝ, ∏ j : ι, (f j (fun a => x a.1)) ^ (w j) ∂volume ≤
        ∏ j : ι, (∫⁻ y : ↥(S j) → ℝ, f j y ∂volume) ^ (w j) := by
  intro d
  induction d with
  | zero =>
    intro ι _ _ S w _ _ f _
    have hvol0 : (volume : Measure (Fin 0 → ℝ)) Set.univ = 1 := by
      change (Measure.pi fun _ : Fin 0 => (volume : Measure ℝ)) Set.univ = 1
      rw [Measure.pi_univ]
      simp
    rw [lintegral_unique, hvol0, mul_one]
    refine le_of_eq (Finset.prod_congr rfl (fun j _ => ?_))
    have _ : IsEmpty ↥(S j) := ⟨fun a => Fin.elim0 a.1⟩
    have _ : Unique (↥(S j) → ℝ) := Pi.uniqueOfIsEmpty _
    have hvolj : (volume : Measure (↥(S j) → ℝ)) Set.univ = 1 := by
      change (Measure.pi fun _ : ↥(S j) => (volume : Measure ℝ)) Set.univ = 1
      rw [Measure.pi_univ]
      simp
    rw [lintegral_unique, hvolj, mul_one]
    congr 1
    exact congrArg (f j) (Subsingleton.elim _ _)
  | succ d ih =>
    intro ι _ _ S w hw_pos hw_sum f hf
    let S' : ι → Finset (Fin d) := fun j => shiftSet (S j)
    let g : ∀ j : ι, (↥(S' j) → ℝ) → ℝ≥0∞ := fun j y' =>
      if h0 : (0 : Fin (d + 1)) ∈ S j then
        ∫⁻ t : ℝ, f j ((splitEquivOfMem (S j) h0).symm (t, y')) ∂volume
      else
        f j (MeasurableEquiv.piCongrLeft (fun _ : ↥(S j) => ℝ)
          (equivShiftOfNotMem (S j) h0) y')
    have hg_meas : ∀ j : ι, Measurable (g j) := by
      intro j
      dsimp only [g]
      split_ifs with h0
      · have hcomp :
            Measurable (fun p : ℝ × (↥(S' j) → ℝ) =>
              f j ((splitEquivOfMem (S j) h0).symm p)) :=
          (hf j).comp (splitEquivOfMem (S j) h0).symm.measurable
        exact hcomp.lintegral_prod_left'
      · exact (hf j).comp
          (MeasurableEquiv.piCongrLeft (fun _ : ↥(S j) => ℝ)
            (equivShiftOfNotMem (S j) h0)).measurable
    have hg_int : ∀ j : ι,
        ∫⁻ y' : ↥(S' j) → ℝ, g j y' ∂volume = ∫⁻ y : ↥(S j) → ℝ, f j y ∂volume := by
      intro j
      dsimp only [g]
      split_ifs with h0
      · have hcomp :
            Measurable (fun p : ℝ × (↥(S' j) → ℝ) =>
              f j ((splitEquivOfMem (S j) h0).symm p)) :=
          (hf j).comp (splitEquivOfMem (S j) h0).symm.measurable
        rw [← lintegral_prod_symm _ hcomp.aemeasurable]
        have hmp := (splitEquivOfMem_measurePreserving (S j) h0).symm
        exact hmp.lintegral_comp_emb (splitEquivOfMem (S j) h0).symm.measurableEmbedding (f j)
      · have hmp :
            MeasurePreserving
              (MeasurableEquiv.piCongrLeft (fun _ : ↥(S j) => ℝ)
                (equivShiftOfNotMem (S j) h0))
              volume volume :=
          measurePreserving_piCongrLeft (fun _ : ↥(S j) => (volume : Measure ℝ))
            (equivShiftOfNotMem (S j) h0)
        exact hmp.lintegral_comp_emb
          (MeasurableEquiv.piCongrLeft (fun _ : ↥(S j) => ℝ)
            (equivShiftOfNotMem (S j) h0)).measurableEmbedding (f j)
    let e0 := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) 0
    have he0_mp : MeasurePreserving e0.symm volume volume :=
      (volume_preserving_piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) 0).symm
    have he0_symm : ∀ (t : ℝ) (x' : Fin d → ℝ), e0.symm (t, x') = consR t x' := by
      intro t x'
      ext a
      exact congrFun (Fin.insertNth_zero (α := fun _ => ℝ) t x') a
    have hprod_meas :
        Measurable (fun p : ℝ × (Fin d → ℝ) =>
          ∏ j : ι, (f j (fun a : ↥(S j) => e0.symm p a.1)) ^ (w j)) := by
      refine Finset.measurable_prod Finset.univ (fun j _ => ?_)
      refine ((hf j).comp ?_).pow_const (w j)
      exact measurable_pi_lambda _ (fun a => (measurable_pi_apply a.1).comp e0.symm.measurable)
    have hLHS_split :
        ∫⁻ x : Fin (d + 1) → ℝ, ∏ j : ι, (f j (fun a => x a.1)) ^ (w j) ∂volume =
          ∫⁻ x' : Fin d → ℝ,
            ∫⁻ t : ℝ, ∏ j : ι, (f j (fun a => consR t x' a.1)) ^ (w j) ∂volume ∂volume := by
      rw [← he0_mp.lintegral_comp_emb e0.symm.measurableEmbedding
            (fun x => ∏ j : ι, (f j (fun a => x a.1)) ^ (w j))]
      rw [Measure.volume_eq_prod, lintegral_prod_symm _ hprod_meas.aemeasurable]
      refine lintegral_congr (fun x' => lintegral_congr (fun t => ?_))
      refine Finset.prod_congr rfl (fun j _ => ?_)
      congr 1
      refine congrArg (f j) ?_
      ext a
      exact congrFun (he0_symm t x') a.1
    have hinner : ∀ x' : Fin d → ℝ,
        ∫⁻ t : ℝ, ∏ j : ι, (f j (fun a => consR t x' a.1)) ^ (w j) ∂volume ≤
          ∏ j : ι, (g j (fun i => x' i.1)) ^ (w j) := by
      intro x'
      set s0 : Finset ι := Finset.univ.filter (fun j : ι => (0 : Fin (d + 1)) ∈ S j)
      set s1 : Finset ι := Finset.univ.filter (fun j : ι => (0 : Fin (d + 1)) ∉ S j)
      have hsplit_prod : ∀ t : ℝ,
          ∏ j : ι, (f j (fun a => consR t x' a.1)) ^ (w j) =
            (∏ j ∈ s1, (g j (fun i => x' i.1)) ^ (w j)) *
              (∏ j ∈ s0, (f j (fun a => consR t x' a.1)) ^ (w j)) := by
        intro t
        rw [mul_comm, ← Finset.prod_filter_mul_prod_filter_not Finset.univ
          (fun j : ι => (0 : Fin (d + 1)) ∈ S j)]
        congr 1
        refine Finset.prod_congr rfl (fun j hj => ?_)
        have h0 : (0 : Fin (d + 1)) ∉ S j := (Finset.mem_filter.mp hj).2
        simp only [g, dif_neg h0]
        congr 1
        refine congrArg (f j) ?_
        ext a
        have ha0 : a.1 ≠ 0 := fun h => h0 (h ▸ a.2)
        have hpred : consR t x' a.1 = x' (a.1.pred ha0) := by
          change Fin.cons (α := fun _ => ℝ) t x' a.1 = x' (a.1.pred ha0)
          conv_lhs => rw [← Fin.succ_pred a.1 ha0]
          exact Fin.cons_succ (α := fun _ => ℝ) t x' (a.1.pred ha0)
        change consR t x' a.1 =
          (Equiv.piCongrLeft (fun _ : ↥(S j) => ℝ) (equivShiftOfNotMem (S j) h0)
            (fun i => x' i.1)) a
        have ha_eq :
            a = equivShiftOfNotMem (S j) h0 ((equivShiftOfNotMem (S j) h0).symm a) :=
          ((equivShiftOfNotMem (S j) h0).apply_symm_apply a).symm
        conv_rhs => rw [ha_eq]
        rw [Equiv.piCongrLeft_apply_apply]
        exact hpred
      have hcons_meas : ∀ (j : ι), Measurable (fun t : ℝ => f j (fun a : ↥(S j) => consR t x' a.1)) := by
        intro j
        refine (hf j).comp (measurable_pi_lambda _ (fun a => ?_))
        have : (fun t : ℝ => consR t x' a.1) =
            (fun p : ℝ × (Fin d → ℝ) => e0.symm p a.1) ∘ (fun t => (t, x')) := by
          ext t
          exact (congrFun (he0_symm t x') a.1).symm
        rw [this]
        exact ((measurable_pi_apply a.1).comp e0.symm.measurable).comp
          (measurable_id.prodMk measurable_const)
      simp_rw [hsplit_prod]
      rw [lintegral_const_mul _ (Finset.measurable_prod s0 (fun j _ => (hcons_meas j).pow_const (w j)))]
      have hholder :
          ∫⁻ t : ℝ, ∏ j ∈ s0, (f j (fun a => consR t x' a.1)) ^ (w j) ∂volume ≤
            ∏ j ∈ s0, (g j (fun i => x' i.1)) ^ (w j) := by
        calc
          ∫⁻ t : ℝ, ∏ j ∈ s0, (f j (fun a => consR t x' a.1)) ^ (w j) ∂volume
              ≤ ∏ j ∈ s0, (∫⁻ t : ℝ, f j (fun a => consR t x' a.1) ∂volume) ^ (w j) := by
                refine lintegral_prod_rpow_le volume s0
                  (fun j t => f j (fun a => consR t x' a.1)) (fun j _ => hcons_meas j)
                  w (fun j _ => hw_pos j) (hw_sum 0)
          _ = ∏ j ∈ s0, (g j (fun i => x' i.1)) ^ (w j) := by
                refine Finset.prod_congr rfl (fun j hj => ?_)
                have h0 : (0 : Fin (d + 1)) ∈ S j := (Finset.mem_filter.mp hj).2
                simp only [g, dif_pos h0]
                congr 1
                refine lintegral_congr (fun t => ?_)
                rw [splitEquivOfMem_symm_apply]
      calc
        (∏ j ∈ s1, (g j (fun i => x' i.1)) ^ (w j)) *
            ∫⁻ t : ℝ, ∏ j ∈ s0, (f j (fun a => consR t x' a.1)) ^ (w j) ∂volume
            ≤ (∏ j ∈ s1, (g j (fun i => x' i.1)) ^ (w j)) *
                ∏ j ∈ s0, (g j (fun i => x' i.1)) ^ (w j) :=
              mul_le_mul' le_rfl hholder
        _ = ∏ j : ι, (g j (fun i => x' i.1)) ^ (w j) := by
              rw [mul_comm]
              exact Finset.prod_filter_mul_prod_filter_not Finset.univ
                (fun j : ι => (0 : Fin (d + 1)) ∈ S j) (fun j => (g j (fun i => x' i.1)) ^ (w j))
    have hw_sum' : ∀ i : Fin d, ∑ j ∈ Finset.univ.filter (fun j => i ∈ S' j), w j = 1 := by
      intro i
      convert hw_sum i.succ using 2
      ext j
      simp [S', shiftSet]
    calc
      ∫⁻ x : Fin (d + 1) → ℝ, ∏ j : ι, (f j (fun a => x a.1)) ^ (w j) ∂volume
          = ∫⁻ x' : Fin d → ℝ,
              ∫⁻ t : ℝ, ∏ j : ι, (f j (fun a => consR t x' a.1)) ^ (w j) ∂volume ∂volume :=
            hLHS_split
      _ ≤ ∫⁻ x' : Fin d → ℝ, ∏ j : ι, (g j (fun i => x' i.1)) ^ (w j) ∂volume :=
            lintegral_mono hinner
      _ ≤ ∏ j : ι, (∫⁻ y' : ↥(S' j) → ℝ, g j y' ∂volume) ^ (w j) :=
            ih S' w hw_pos hw_sum' g hg_meas
      _ = ∏ j : ι, (∫⁻ y : ↥(S j) → ℝ, f j y ∂volume) ^ (w j) := by
            refine Finset.prod_congr rfl (fun j _ => ?_)
            rw [hg_int j]

/-- Number of `k`-element subsets of `Fin d` containing a given element `i : Fin d`. -/
private lemma card_subsets_containing (d k : ℕ) (hk1 : 1 ≤ k) (i : Fin d) :
    (Finset.univ.filter (fun I : {I : Finset (Fin d) // I.card = k} => i ∈ I.1)).card =
      Nat.choose (d - 1) (k - 1) := by
  have hbij :
      (Finset.univ.filter (fun I : {I : Finset (Fin d) // I.card = k} => i ∈ I.1)).card =
        ((Finset.univ.erase i).powersetCard (k - 1)).card := by
    refine Finset.card_bij (fun I _ => I.1.erase i) ?_ ?_ ?_
    · intro I hI
      have hi : i ∈ I.1 := (Finset.mem_filter.mp hI).2
      rw [Finset.mem_powersetCard]
      refine ⟨fun x hx => ?_, ?_⟩
      · exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hx).1, Finset.mem_univ x⟩
      · rw [Finset.card_erase_of_mem hi, I.2]
    · intro I₁ hI₁ I₂ hI₂ heq
      have hi₁ : i ∈ I₁.1 := (Finset.mem_filter.mp hI₁).2
      have hi₂ : i ∈ I₂.1 := (Finset.mem_filter.mp hI₂).2
      ext x
      by_cases hx : x = i
      · subst hx
        simp [hi₁, hi₂]
      · have hmem : x ∈ I₁.1.erase i ↔ x ∈ I₂.1.erase i := by rw [heq]
        simpa [Finset.mem_erase, hx] using hmem
    · intro J hJ
      rw [Finset.mem_powersetCard] at hJ
      have hiJ : i ∉ J := fun hi => (Finset.mem_erase.mp (hJ.1 hi)).1 rfl
      have hcard : (insert i J).card = k := by
        rw [Finset.card_insert_of_notMem hiJ, hJ.2]
        omega
      refine ⟨⟨insert i J, hcard⟩, ?_, ?_⟩
      · simp
      · exact Finset.erase_insert hiJ
  rw [hbij, Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ i),
    Finset.card_univ, Fintype.card_fin]

/-- Main proof of MathOverflow #263445 (Extension of the Gagliardo Inequality). -/
private theorem main_proof :
    ∀ (d k : ℕ), 1 ≤ k → k ≤ d - 1 →
      ∀ (f : ∀ I : {I : Finset (Fin d) // I.card = k}, (I.1 → ℝ) → ℝ≥0∞),
        (∀ I, Measurable (f I)) →
        ∫⁻ x : Fin d → ℝ, ∏ I : {I : Finset (Fin d) // I.card = k}, f I (fun i => x i.1) ∂volume ≤
          ∏ I : {I : Finset (Fin d) // I.card = k},
            (∫⁻ y : I.1 → ℝ, (f I y) ^ (Nat.choose (d - 1) (k - 1) : ℝ) ∂volume) ^
              (1 / (Nat.choose (d - 1) (k - 1) : ℝ)) := by
  intro d k hk1 hkd f hf
  set q : ℕ := Nat.choose (d - 1) (k - 1) with hq_def
  have hq_pos : 0 < q := Nat.choose_pos (by omega)
  have hq_rpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq_pos
  have hfinner :=
    finner_ineq d
      (fun I : {I : Finset (Fin d) // I.card = k} => I.1)
      (fun _ => 1 / (q : ℝ))
      (fun _ => div_pos one_pos hq_rpos)
      (fun i => by
        rw [Finset.sum_const, card_subsets_containing d k hk1 i, nsmul_eq_mul,
          mul_one_div_cancel hq_rpos.ne'])
      (fun I y => (f I y) ^ (q : ℝ))
      (fun I => (hf I).pow_const (q : ℝ))
  have hLHS :
      ∫⁻ x : Fin d → ℝ,
          ∏ I : {I : Finset (Fin d) // I.card = k},
            ((f I (fun i => x i.1)) ^ (q : ℝ)) ^ (1 / (q : ℝ)) ∂volume =
        ∫⁻ x : Fin d → ℝ,
          ∏ I : {I : Finset (Fin d) // I.card = k}, f I (fun i => x i.1) ∂volume := by
    refine lintegral_congr (fun x => Finset.prod_congr rfl (fun I _ => ?_))
    rw [← ENNReal.rpow_mul, mul_one_div_cancel hq_rpos.ne', ENNReal.rpow_one]
  rwa [hLHS] at hfinner

end OMA.MO263445

theorem OMA.solution : type_of% @OMA.S_mo_263445.main :=
  OMA.MO263445.main_proof
