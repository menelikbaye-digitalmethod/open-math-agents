import OMAReductions.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1

/-!
# Proof of `Erdos687...H2`: Shell occupation volume via scalar recurrence

We prove by induction on `n` (strengthened to arbitrary parity bit `i : Bool` and `0 < U`)
that the scalar integral recurrence `q j n i (R / U) R` equals the `n`-dimensional Lebesgue
volume of the antitone shell-occupation polytope in log-coordinates when `target n i = j ∧ 2 < U`,
and `0` otherwise. Each induction step uses Tonelli (`Measure.prod_apply` via
`volume_preserving_piFinSuccAbove`) and the 1D change of variables `t = R * exp (-y₀) - 1`
(`lintegral_image_eq_lintegral_abs_deriv_mul`), whose Jacobian `R * exp (-y₀) = t + 1` cancels
the weight `1 / (t + 1)` exactly.
-/

open Filter Finset Real MeasureTheory Set
open scoped Classical ENNReal Topology

namespace OMA.Erdos687ShellVolume

private def goodSet (a b : ℝ) (n : ℕ) (i : Bool) (R U : ℝ) : Set (Fin n → ℝ) :=
  {y | Antitone y ∧ (∀ k : Fin n, 2 ≤ exp (y k) ∧ exp (y k) ≤ U) ∧
    (∀ k : Fin n, decide (Odd k.val) = !i →
      2 * exp (y k) ≤ R - ∑ m ∈ Finset.univ.filter (· ≤ k), exp (y m)) ∧
    (R - ∑ k : Fin n, exp (y k)) ∈ Set.Icc a b}

private def target (n : ℕ) (i : Bool) : Bool :=
  if decide (Odd n) then !i else i

private lemma target_zero (i : Bool) : target 0 i = i := by
  simp [target]

private lemma target_succ (n : ℕ) (i : Bool) : target (n + 1) i = target n (!i) := by
  simp only [target]
  by_cases h : Odd n
  · have h' : ¬ Odd (n + 1) := by rwa [Nat.odd_add_one, not_not]
    simp [h, h']
  · have h' : Odd (n + 1) := by rwa [Nat.odd_add_one]
    simp [h, h']

private lemma target_false (n : ℕ) : target n false = decide (Odd n) := by
  simp only [target]
  by_cases h : Odd n <;> simp [h]

private lemma measurableSet_goodSet (a b : ℝ) (n : ℕ) (i : Bool) (R U : ℝ) :
    MeasurableSet (goodSet a b n i R U) := by
  have hAnti : MeasurableSet {y : Fin n → ℝ | Antitone y} := by
    have : {y : Fin n → ℝ | Antitone y} =
        ⋂ p : Fin n × Fin n, if p.1 ≤ p.2 then {y : Fin n → ℝ | y p.2 ≤ y p.1} else Set.univ := by
      ext y
      simp only [Set.mem_setOf_eq, Set.mem_iInter]
      constructor
      · intro hy p
        split_ifs with hle
        · exact hy hle
        · trivial
      · intro hy k l hkl
        have := hy (k, l)
        simpa [hkl] using this
    rw [this]
    refine MeasurableSet.iInter fun p => ?_
    split_ifs
    · exact isClosed_le (continuous_apply p.2) (continuous_apply p.1) |>.measurableSet
    · exact MeasurableSet.univ
  have hBnd : MeasurableSet {y : Fin n → ℝ | ∀ k : Fin n, 2 ≤ exp (y k) ∧ exp (y k) ≤ U} := by
    have : {y : Fin n → ℝ | ∀ k : Fin n, 2 ≤ exp (y k) ∧ exp (y k) ≤ U} =
        ⋂ k : Fin n, ({y : Fin n → ℝ | 2 ≤ exp (y k)} ∩ {y : Fin n → ℝ | exp (y k) ≤ U}) := by
      ext y; simp
    rw [this]
    refine MeasurableSet.iInter fun k => MeasurableSet.inter ?_ ?_
    · exact (isClosed_le continuous_const (continuous_exp.comp (continuous_apply k))).measurableSet
    · exact (isClosed_le (continuous_exp.comp (continuous_apply k)) continuous_const).measurableSet
  have hEven : MeasurableSet {y : Fin n → ℝ | ∀ k : Fin n, decide (Odd k.val) = !i →
      2 * exp (y k) ≤ R - ∑ m ∈ Finset.univ.filter (· ≤ k), exp (y m)} := by
    have : {y : Fin n → ℝ | ∀ k : Fin n, decide (Odd k.val) = !i →
        2 * exp (y k) ≤ R - ∑ m ∈ Finset.univ.filter (· ≤ k), exp (y m)} =
        ⋂ k : Fin n, if decide (Odd k.val) = !i then
          {y : Fin n → ℝ | 2 * exp (y k) ≤ R - ∑ m ∈ Finset.univ.filter (· ≤ k), exp (y m)}
        else Set.univ := by
      ext y
      simp only [Set.mem_setOf_eq, Set.mem_iInter]
      constructor
      · intro hy k; split_ifs with hk; exact hy k hk; trivial
      · intro hy k hk; have := hy k; simpa [hk] using this
    rw [this]
    refine MeasurableSet.iInter fun k => ?_
    split_ifs
    · refine (isClosed_le ?_ ?_).measurableSet
      · exact continuous_const.mul (continuous_exp.comp (continuous_apply k))
      · exact continuous_const.sub (continuous_finset_sum _ fun m _ => continuous_exp.comp (continuous_apply m))
    · exact MeasurableSet.univ
  have hIcc : MeasurableSet {y : Fin n → ℝ | (R - ∑ k : Fin n, exp (y k)) ∈ Set.Icc a b} := by
    have hcont : Continuous (fun y : Fin n → ℝ => R - ∑ k : Fin n, exp (y k)) :=
      continuous_const.sub (continuous_finset_sum _ fun k _ => continuous_exp.comp (continuous_apply k))
    exact measurableSet_Icc.preimage hcont.measurable
  exact hAnti.inter (hBnd.inter (hEven.inter hIcc))

private lemma sum_filter_le_succ {n : ℕ} (f : Fin (n + 1) → ℝ) (k : Fin n) :
    ∑ m ∈ Finset.univ.filter (· ≤ k.succ), f m =
      f 0 + ∑ m ∈ Finset.univ.filter (· ≤ k), f m.succ := by
  have h1 : ∑ m ∈ Finset.univ.filter (· ≤ k.succ), f m =
      ∑ m : Fin (n + 1), if m ≤ k.succ then f m else 0 := by
    rw [Finset.sum_filter]
  have h2 : ∑ m ∈ Finset.univ.filter (· ≤ k), f m.succ =
      ∑ m : Fin n, if m ≤ k then f m.succ else 0 := by
    rw [Finset.sum_filter]
  rw [h1, h2, Fin.sum_univ_succ]
  simp only [Fin.zero_le, ↓reduceIte, Fin.succ_le_succ_iff]

private lemma sum_filter_le_zero {n : ℕ} (f : Fin (n + 1) → ℝ) :
    ∑ m ∈ Finset.univ.filter (· ≤ (0 : Fin (n + 1))), f m = f 0 := by
  have : Finset.univ.filter (· ≤ (0 : Fin (n + 1))) = {0} := by
    ext m
    simp [Fin.le_zero_iff]
  rw [this, Finset.sum_singleton]

private lemma antitone_cons_iff {n : ℕ} (y0 : ℝ) (y' : Fin n → ℝ) :
    Antitone (Fin.cons y0 y' : Fin (n + 1) → ℝ) ↔ Antitone y' ∧ ∀ k : Fin n, y' k ≤ y0 := by
  constructor
  · intro h
    refine ⟨fun a b hab => ?_, fun k => ?_⟩
    · simpa using h (Fin.succ_le_succ_iff.mpr hab)
    · simpa using h (Fin.zero_le k.succ)
  · rintro ⟨h', htop⟩ a b
    refine Fin.cases ?_ (fun a' => ?_) a
    · refine Fin.cases ?_ (fun b' => ?_) b
      · intro _; simp
      · intro _; simpa using htop b'
    · refine Fin.cases ?_ (fun b' => ?_) b
      · intro hab; exfalso; exact (Fin.succ_ne_zero a') (Fin.le_zero_iff.mp hab)
      · intro hab; exact h' (Fin.succ_le_succ_iff.mp hab)

private lemma fiber_goodSet (a b : ℝ) (n : ℕ) (i : Bool) (R U y0 : ℝ) :
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
    {y' : Fin n → ℝ | e.symm (y0, y') ∈ goodSet a b (n + 1) i R U} =
      if 2 ≤ exp y0 ∧ exp y0 ≤ U ∧ (i = true → 2 * exp y0 ≤ R - exp y0) then
        goodSet a b n (!i) (R - exp y0) (exp y0)
      else ∅ := by
  intro e
  have he_eq : ∀ y' : Fin n → ℝ, e.symm (y0, y') = Fin.cons (α := fun _ => ℝ) y0 y' := by
    intro y'
    funext k
    change (Fin.insertNth (α := fun _ => ℝ) 0 y0 y') k = Fin.cons (α := fun _ => ℝ) y0 y' k
    rw [Fin.insertNth_zero]
    rfl
  split_ifs with hy0
  · obtain ⟨h2, hU, hcond⟩ := hy0
    ext y'
    simp only [Set.mem_setOf_eq, he_eq, goodSet]
    constructor
    · rintro ⟨hAnti, hBnd, hEven, hIcc⟩
      rw [antitone_cons_iff] at hAnti
      refine ⟨hAnti.1, ?_, ?_, ?_⟩
      · intro k
        have hk := hBnd k.succ
        simp only [Fin.cons_succ] at hk
        exact ⟨hk.1, Real.exp_le_exp.mpr (hAnti.2 k)⟩
      · intro k hk
        have hk' : decide (Odd k.succ.val) = !i := by
          simp only [Fin.val_succ, Nat.odd_add_one]
          cases hi : i <;> simp_all
        have hE := hEven k.succ hk'
        simp only [Fin.cons_succ] at hE
        rw [sum_filter_le_succ] at hE
        simp only [Fin.cons_zero, Fin.cons_succ] at hE
        linarith
      · rw [Fin.sum_univ_succ] at hIcc
        simp only [Fin.cons_zero, Fin.cons_succ] at hIcc
        simpa [sub_sub] using hIcc
    · rintro ⟨hAnti', hBnd', hEven', hIcc'⟩
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [antitone_cons_iff]
        exact ⟨hAnti', fun k => Real.exp_le_exp.mp (hBnd' k).2⟩
      · intro k
        refine Fin.cases ?_ (fun k' => ?_) k
        · simpa using ⟨h2, hU⟩
        · simp only [Fin.cons_succ]
          exact ⟨(hBnd' k').1, (hBnd' k').2.trans hU⟩
      · intro k
        refine Fin.cases ?_ (fun k' => ?_) k
        · intro hk
          have hi : i = true := by
            cases i
            · exfalso; simp at hk
            · rfl
          rw [sum_filter_le_zero]
          simpa using hcond hi
        · intro hk
          simp only [Fin.cons_succ]
          rw [sum_filter_le_succ]
          simp only [Fin.cons_zero, Fin.cons_succ]
          have hk' : decide (Odd k'.val) = !(!i) := by
            simp only [Fin.val_succ, Nat.odd_add_one] at hk
            cases hi : i <;> simp_all
          have hE := hEven' k' hk'
          linarith
      · rw [Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ]
        simpa [sub_sub] using hIcc'
  · ext y'
    simp only [Set.mem_setOf_eq, he_eq, Set.mem_empty_iff_false, iff_false, goodSet]
    rintro ⟨_, hBnd, hEven, _⟩
    apply hy0
    refine ⟨?_, ?_, ?_⟩
    · exact (hBnd 0).1
    · exact (hBnd 0).2
    · intro hi
      have hk : decide (Odd (0 : Fin (n + 1)).val) = !i := by simp [hi]
      have hE := hEven 0 hk
      rw [sum_filter_le_zero] at hE
      simpa using hE

private lemma volume_goodSet_succ (a b : ℝ) (n : ℕ) (i : Bool) (R U : ℝ) :
    volume (goodSet a b (n + 1) i R U) =
      ∫⁻ y0 in {y0 : ℝ | 2 ≤ exp y0 ∧ exp y0 ≤ U ∧ (i = true → 2 * exp y0 ≤ R - exp y0)},
        volume (goodSet a b n (!i) (R - exp y0) (exp y0)) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
  have hmp : MeasurePreserving e volume (volume.prod volume) :=
    volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
  have hE : MeasurableSet (goodSet a b (n + 1) i R U) :=
    measurableSet_goodSet a b (n + 1) i R U
  have hpre : MeasurableSet (e.symm ⁻¹' goodSet a b (n + 1) i R U) :=
    hE.preimage e.symm.measurable
  have hvol : volume (goodSet a b (n + 1) i R U) =
      (volume.prod volume) (e.symm ⁻¹' goodSet a b (n + 1) i R U) := by
    rw [← hmp.symm.measure_preimage hE.nullMeasurableSet]
  rw [hvol, Measure.prod_apply hpre]
  let S : Set ℝ := {y0 : ℝ | 2 ≤ exp y0 ∧ exp y0 ≤ U ∧ (i = true → 2 * exp y0 ≤ R - exp y0)}
  have hS : MeasurableSet S := by
    have h1 : MeasurableSet {y0 : ℝ | 2 ≤ exp y0} :=
      (isClosed_le continuous_const continuous_exp).measurableSet
    have h2 : MeasurableSet {y0 : ℝ | exp y0 ≤ U} :=
      (isClosed_le continuous_exp continuous_const).measurableSet
    have h3 : MeasurableSet {y0 : ℝ | i = true → 2 * exp y0 ≤ R - exp y0} := by
      cases i
      · simp [MeasurableSet.univ]
      · simp only [true_implies]
        exact (isClosed_le (continuous_const.mul continuous_exp)
          (continuous_const.sub continuous_exp)).measurableSet
    exact h1.inter (h2.inter h3)
  rw [← lintegral_indicator hS]
  congr 1
  funext y0
  change volume {y' : Fin n → ℝ | e.symm (y0, y') ∈ goodSet a b (n + 1) i R U} = _
  rw [fiber_goodSet]
  by_cases hy0 : y0 ∈ S
  · rw [Set.indicator_of_mem hy0,
      if_pos (show 2 ≤ exp y0 ∧ exp y0 ≤ U ∧ (i = true → 2 * exp y0 ≤ R - exp y0) from hy0)]
  · rw [Set.indicator_of_notMem hy0,
      if_neg (show ¬ (2 ≤ exp y0 ∧ exp y0 ≤ U ∧ (i = true → 2 * exp y0 ≤ R - exp y0)) from hy0),
      measure_empty]

private lemma main_ind (q : Bool → ℕ → Bool → ℝ → ℝ → ℝ≥0∞) (a b : ℝ)
    (hrec : ∀ j n i s R, (if i = true then (95 : ℝ) / 100 else 198 / 100) ≤ s → 0 < R →
      q j 0 i s R = (if i = j ∧ R ∈ Set.Icc a b ∧ 2 * s < R then 1 else 0) ∧
      q j (n + 1) i s R =
        ∫⁻ t in Set.Ici (if i then max 2 (s - 1) else s - 1), ENNReal.ofReal (1 / (t + 1)) *
          q j n (!i) t (R * t / (t + 1)))
    (j : Bool) :
    ∀ n : ℕ, ∀ (i : Bool) (R U : ℝ),
      0 < U → 0 < R → (if i = true then (95 : ℝ) / 100 else 198 / 100) ≤ R / U →
      q j n i (R / U) R =
        if target n i = j ∧ 2 < U then volume (goodSet a b n i R U) else 0 := by
  intro n
  induction n with
  | zero =>
    intro i R U hU hR hs
    rw [(hrec j 0 i (R / U) R hs hR).1, target_zero]
    have h2 : (2 * (R / U) < R) ↔ (2 < U) := by
      rw [mul_div_assoc', div_lt_iff₀ hU]
      constructor <;> intro h <;> nlinarith
    simp only [h2]
    by_cases hcond : i = j ∧ 2 < U
    · rcases hcond with ⟨rfl, h2U⟩
      simp only [h2U, and_true, true_and, ↓reduceIte]
      by_cases hIcc : R ∈ Set.Icc a b
      · simp only [hIcc, ↓reduceIte]
        have hgs : goodSet a b 0 i R U = Set.univ := by
          ext y
          simp only [goodSet, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
          refine ⟨fun x _ _ => Fin.elim0 x, fun k => Fin.elim0 k, fun k => Fin.elim0 k, ?_⟩
          simpa using hIcc
        rw [hgs]
        change (1 : ℝ≥0∞) = (Measure.pi fun _ : Fin 0 => (volume : Measure ℝ)) Set.univ
        simp [Measure.pi_univ]
      · simp only [hIcc, ↓reduceIte]
        have hgs : goodSet a b 0 i R U = ∅ := by
          ext y
          simp [goodSet, hIcc]
        rw [hgs, measure_empty]
    · have hcond' : ¬ (i = j ∧ R ∈ Set.Icc a b ∧ 2 < U) := fun h => hcond ⟨h.1, h.2.2⟩
      rw [if_neg hcond', if_neg hcond]
  | succ n ih =>
    intro i R U hU hR hs
    rw [(hrec j n i (R / U) R hs hR).2]
    let L : ℝ := if i then max 2 (R / U - 1) else R / U - 1
    have ht_dom : ∀ t ∈ Set.Ici L,
        (if (!i) = true then (95 : ℝ) / 100 else 198 / 100) ≤ t ∧ 0 < t ∧ 0 < t + 1 := by
      intro t ht
      simp only [Set.mem_Ici, L] at ht
      cases i
      · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false] at hs ht ⊢
        exact ⟨by linarith, by linarith, by linarith⟩
      · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true] at hs ht ⊢
        have h2 : (2 : ℝ) ≤ t := (le_max_left 2 _).trans ht
        exact ⟨by linarith, by linarith, by linarith⟩
    have hstep : ∫⁻ t in Set.Ici L, ENNReal.ofReal (1 / (t + 1)) *
        q j n (!i) t (R * t / (t + 1)) =
      ∫⁻ t in Set.Ici L, ENNReal.ofReal (1 / (t + 1)) *
        (if target n (!i) = j ∧ 2 < R / (t + 1) then
          volume (goodSet a b n (!i) (R * t / (t + 1)) (R / (t + 1))) else 0) := by
      refine setLIntegral_congr_fun measurableSet_Ici fun t ht => ?_
      obtain ⟨ht_lo, ht_pos, ht1_pos⟩ := ht_dom t ht
      have hU' : 0 < R / (t + 1) := div_pos hR ht1_pos
      have hR' : 0 < R * t / (t + 1) := div_pos (mul_pos hR ht_pos) ht1_pos
      have hratio : (R * t / (t + 1)) / (R / (t + 1)) = t := by
        field_simp [hR.ne', ht1_pos.ne']
      have hih := ih (!i) (R * t / (t + 1)) (R / (t + 1)) hU' hR' (by rwa [hratio])
      rw [hratio] at hih
      rw [hih]
    rw [hstep, target_succ]
    by_cases htj : target n (!i) = j
    · by_cases h2U : 2 < U
      · simp only [htj, h2U, and_self, true_and, ↓reduceIte]
        have hT_eq : {t : ℝ | t ∈ Set.Ici L ∧ 2 < R / (t + 1)} = Set.Ico L (R / 2 - 1) := by
          ext t
          simp only [Set.mem_setOf_eq, Set.mem_Ici, Set.mem_Ico]
          constructor
          · rintro ⟨htL, h2t⟩
            have ht1 : 0 < t + 1 := (ht_dom t htL).2.2
            rw [lt_div_iff₀ ht1] at h2t
            exact ⟨htL, by linarith⟩
          · rintro ⟨htL, htR⟩
            have ht1 : 0 < t + 1 := (ht_dom t htL).2.2
            refine ⟨htL, ?_⟩
            rw [lt_div_iff₀ ht1]
            linarith
        have hcut : ∫⁻ t in Set.Ici L, ENNReal.ofReal (1 / (t + 1)) *
            (if 2 < R / (t + 1) then volume (goodSet a b n (!i) (R * t / (t + 1)) (R / (t + 1))) else 0) =
          ∫⁻ t in Set.Ico L (R / 2 - 1), ENNReal.ofReal (1 / (t + 1)) *
            volume (goodSet a b n (!i) (R * t / (t + 1)) (R / (t + 1))) := by
          rw [← lintegral_indicator measurableSet_Ici, ← lintegral_indicator measurableSet_Ico]
          congr 1
          funext t
          by_cases htL : t ∈ Set.Ici L
          · by_cases h2t : 2 < R / (t + 1)
            · have htmem : t ∈ Set.Ico L (R / 2 - 1) := by
                rw [← hT_eq]; exact ⟨htL, h2t⟩
              simp [Set.indicator_of_mem htL, Set.indicator_of_mem htmem, h2t]
            · have htmem : t ∉ Set.Ico L (R / 2 - 1) := by
                rw [← hT_eq]; intro h; exact h2t h.2
              simp [Set.indicator_of_mem htL, Set.indicator_of_notMem htmem, h2t]
          · have htmem : t ∉ Set.Ico L (R / 2 - 1) := fun h => htL h.1
            simp [Set.indicator_of_notMem htL, Set.indicator_of_notMem htmem]
        rw [hcut]
        -- Change of variables: φ(y0) = R * exp (-y0) - 1
        let φ : ℝ → ℝ := fun y0 => R * exp (-y0) - 1
        let S₀ : Set ℝ := {y0 : ℝ | 2 < exp y0 ∧ exp y0 ≤ U ∧ (i = true → 2 * exp y0 ≤ R - exp y0)}
        let S : Set ℝ := {y0 : ℝ | 2 ≤ exp y0 ∧ exp y0 ≤ U ∧ (i = true → 2 * exp y0 ≤ R - exp y0)}
        have hS₀_meas : MeasurableSet S₀ := by
          have h1 : MeasurableSet {y0 : ℝ | 2 < exp y0} :=
            (isOpen_lt continuous_const continuous_exp).measurableSet
          have h2 : MeasurableSet {y0 : ℝ | exp y0 ≤ U} :=
            (isClosed_le continuous_exp continuous_const).measurableSet
          have h3 : MeasurableSet {y0 : ℝ | i = true → 2 * exp y0 ≤ R - exp y0} := by
            cases i
            · simp [MeasurableSet.univ]
            · simp only [true_implies]
              exact (isClosed_le (continuous_const.mul continuous_exp)
                (continuous_const.sub continuous_exp)).measurableSet
          exact h1.inter (h2.inter h3)
        have himg : φ '' S₀ = Set.Ico L (R / 2 - 1) := by
          ext t
          simp only [Set.mem_image, Set.mem_Ico, S₀, Set.mem_setOf_eq, φ]
          constructor
          · rintro ⟨y0, ⟨h2y, hyU, hyi⟩, rfl⟩
            have hexp : 0 < exp y0 := exp_pos y0
            have hinv : R * exp (-y0) = R / exp y0 := by rw [exp_neg, div_eq_mul_inv]
            refine ⟨?_, ?_⟩
            · simp only [L]
              cases i
              · simp only [Bool.false_eq_true, ↓reduceIte]
                have : R / U ≤ R / exp y0 := div_le_div_of_nonneg_left hR.le hexp hyU
                linarith
              · simp only [↓reduceIte]
                have h1 : R / U ≤ R / exp y0 := div_le_div_of_nonneg_left hR.le hexp hyU
                have h2 : (3 : ℝ) ≤ R / exp y0 := by
                  rw [le_div_iff₀ hexp]; linarith [hyi rfl]
                exact max_le (by linarith) (by linarith)
            · have : R / exp y0 < R / 2 := div_lt_div_of_pos_left hR (by norm_num) h2y
              linarith
          · rintro ⟨htL, htR⟩
            have ht1 : 0 < t + 1 := (ht_dom t htL).2.2
            have hxpos : 0 < R / (t + 1) := div_pos hR ht1
            refine ⟨Real.log (R / (t + 1)), ?_, ?_⟩
            · rw [Real.exp_log hxpos]
              refine ⟨?_, ?_, ?_⟩
              · rw [lt_div_iff₀ ht1]; linarith
              · rw [div_le_iff₀ ht1]
                have hRU : R / U - 1 ≤ t := by
                  simp only [L] at htL
                  cases i
                  · simpa using htL
                  · exact (le_max_right 2 _).trans htL
                have hRU' : R / U ≤ t + 1 := by linarith
                have := (div_le_iff₀ hU).mp hRU'
                linarith
              · intro hi
                subst hi
                simp only [L, ↓reduceIte] at htL
                have h2t : (2 : ℝ) ≤ t := (le_max_left 2 _).trans htL
                have : 3 * (R / (t + 1)) ≤ R := by
                  rw [mul_div_assoc', div_le_iff₀ ht1]
                  nlinarith
                linarith
            · rw [Real.exp_neg, Real.exp_log hxpos]
              field_simp [hR.ne', ht1.ne']
              ring
        have hderiv : ∀ y0 ∈ S₀, HasDerivWithinAt φ (-(R * exp (-y0))) S₀ y0 := by
          intro y0 _
          have h1 : HasDerivAt (fun x : ℝ => -x) (-1) y0 := (hasDerivAt_id y0).neg
          have h2 : HasDerivAt (fun x : ℝ => exp (-x)) (exp (-y0) * (-1)) y0 :=
            (hasDerivAt_exp (-y0)).comp y0 h1
          have h3 : HasDerivAt (fun x : ℝ => R * exp (-x) - 1) (R * (exp (-y0) * (-1))) y0 :=
            (h2.const_mul R).sub_const 1
          have h4 : R * (exp (-y0) * (-1)) = -(R * exp (-y0)) := by ring
          rw [h4] at h3
          exact h3.hasDerivWithinAt
        have hinj : Set.InjOn φ S₀ := by
          intro x _ y _ hxy
          dsimp [φ] at hxy
          have h1 : R * exp (-x) = R * exp (-y) := by linarith
          have h2 : exp (-x) = exp (-y) := mul_left_cancel₀ hR.ne' h1
          have h3 : -x = -y := Real.exp_injective h2
          linarith
        rw [← himg, lintegral_image_eq_lintegral_abs_deriv_mul hS₀_meas hderiv hinj]
        have hsimp : ∫⁻ y0 in S₀, ENNReal.ofReal |-(R * exp (-y0))| *
            (ENNReal.ofReal (1 / (φ y0 + 1)) *
              volume (goodSet a b n (!i) (R * φ y0 / (φ y0 + 1)) (R / (φ y0 + 1)))) =
          ∫⁻ y0 in S₀, volume (goodSet a b n (!i) (R - exp y0) (exp y0)) := by
          refine setLIntegral_congr_fun hS₀_meas fun y0 _ => ?_
          have hpos : 0 < R * exp (-y0) := mul_pos hR (exp_pos (-y0))
          have hφ1 : φ y0 + 1 = R * exp (-y0) := by dsimp [φ]; ring
          have hR' : R * φ y0 / (φ y0 + 1) = R - exp y0 := by
            rw [hφ1]
            dsimp [φ]
            have hexp : exp (-y0) * exp y0 = 1 := by rw [← exp_add, neg_add_cancel, exp_zero]
            field_simp [hR.ne', (exp_pos (-y0)).ne']
            nlinarith [hexp]
          have hU' : R / (φ y0 + 1) = exp y0 := by
            rw [hφ1, exp_neg]
            field_simp [hR.ne', (exp_pos y0).ne']
          rw [hR', hU', abs_neg, abs_of_pos hpos, hφ1, ← mul_assoc,
            ← ENNReal.ofReal_mul hpos.le, mul_one_div_cancel hpos.ne',
            ENNReal.ofReal_one, one_mul]
        rw [hsimp, volume_goodSet_succ]
        -- S and S₀ differ only at {Real.log 2}, which has measure 0!
        have hdiff : S =ᵐ[volume] S₀ := by
          refine Filter.eventually_of_mem (compl_mem_ae_iff.mpr (measure_singleton (Real.log 2))) ?_
          intro y0 hy0
          simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hy0
          have hne : exp y0 ≠ 2 := by
            intro heq
            apply hy0
            rw [← Real.log_exp y0, heq]
          change (y0 ∈ S) = (y0 ∈ S₀)
          apply propext
          simp only [S, S₀, Set.mem_setOf_eq]
          constructor
          · rintro ⟨h1, h2, h3⟩; exact ⟨lt_of_le_of_ne h1 hne.symm, h2, h3⟩
          · rintro ⟨h1, h2, h3⟩; exact ⟨h1.le, h2, h3⟩
        exact setLIntegral_congr hdiff.symm
      · simp only [htj, h2U, true_and, and_false, ↓reduceIte]
        have hzero : ∀ t ∈ Set.Ici L, ENNReal.ofReal (1 / (t + 1)) *
            (if 2 < R / (t + 1) then
              volume (goodSet a b n (!i) (R * t / (t + 1)) (R / (t + 1))) else 0) = 0 := by
          intro t ht
          have ht1 : 0 < t + 1 := (ht_dom t ht).2.2
          have hRU : R / U - 1 ≤ t := by
            simp only [Set.mem_Ici, L] at ht
            cases i
            · simpa using ht
            · exact (le_max_right 2 _).trans ht
          have hle : R / (t + 1) ≤ U := by
            rw [div_le_iff₀ ht1]
            have := (div_le_iff₀ hU).mp (show R / U ≤ t + 1 by linarith)
            linarith
          have hnot : ¬ (2 < R / (t + 1)) := by linarith
          simp [hnot]
        rw [setLIntegral_congr_fun measurableSet_Ici hzero, lintegral_zero]
    · simp only [htj, false_and, ↓reduceIte, mul_zero, lintegral_zero]

end OMA.Erdos687ShellVolume

theorem OMA.solution :
    OMA.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro q a b hrec j n R U h2U hR hs
  have hU : 0 < U := by linarith
  have h := OMA.Erdos687ShellVolume.main_ind q a b hrec j n false R U hU hR (by simpa using hs)
  rw [OMA.Erdos687ShellVolume.target_false] at h
  rw [h]
  simp only [h2U, and_true]
  congr 2
  ext y
  simp only [OMA.Erdos687ShellVolume.goodSet, Set.mem_setOf_eq, Bool.not_false]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨h1, h2, fun k hk => h3 k ?_, h4⟩
    have : Odd k.val := by rwa [Nat.even_add_one, Nat.not_even_iff_odd] at hk
    simp [this]
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨h1, h2, fun k hk => h3 k ?_, h4⟩
    have : Odd k.val := by simpa using hk
    rwa [Nat.even_add_one, Nat.not_even_iff_odd]
