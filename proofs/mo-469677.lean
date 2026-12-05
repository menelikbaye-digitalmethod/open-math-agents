import OMAStatements.S_mo_469677

open MeasureTheory Set OMA.S_mo_469677
open scoped ENNReal NNReal

namespace MaximalExample

private noncomputable def coin : Measure Bool :=
  (2 : ℝ≥0∞)⁻¹ • (Measure.dirac true + Measure.dirac false)

private instance : IsProbabilityMeasure coin := ⟨by
  norm_num [coin, Measure.smul_apply, Measure.add_apply, smul_eq_mul,
    ENNReal.inv_mul_cancel, ENNReal.inv_two_add_inv_two]⟩

private lemma average (f : Bool → ℝ≥0∞) :
    ∫⁻ w, f w ∂coin = (2 : ℝ≥0∞)⁻¹ * (f true + f false) := by
  simp [coin, lintegral_smul_measure, lintegral_add_measure, lintegral_dirac, smul_eq_mul, mul_add]

private noncomputable def F : Filtration ℝ (inferInstance : MeasurableSpace Bool) where
  seq r := if 1 / 2 ≤ r then ⊤ else ⊥
  mono' := by
    intro a b hab
    dsimp
    split_ifs <;> first | exact le_rfl | exact bot_le | linarith
  le' := by intro r; split_ifs <;> first | exact le_rfl | exact bot_le

private noncomputable def first (w : Bool) : ℝ≥0∞ := if w then 8 else 4
private noncomputable def second (w : Bool) : ℝ≥0∞ := if w then 0 else 4

private noncomputable def X : ℕ → ℝ → Bool → ℝ≥0∞
  | 1, t => if t ∈ Ioc 1 2 then first else 0
  | 2, t => if t ∈ Ioc 2 4 then second else 0
  | _, _ => 0

private lemma block (a b : ℝ) (ha : 1 ≤ a) (c : ℝ≥0∞) :
    (∫⁻ t in Ici (1 : ℝ), if t ∈ Ioc a b then c else 0) = c * ENNReal.ofReal (b-a) := by
  have h := lintegral_indicator_const (μ := volume.restrict (Ici (1 : ℝ)))
    (s := Ioc a b) measurableSet_Ioc c
  have hs : Ioc a b ⊆ Ici (1:ℝ) := fun _ ht => ha.trans ht.1.le
  rw [Measure.restrict_apply measurableSet_Ioc,
      inter_eq_left.mpr hs, Real.volume_Ioc] at h
  simpa only [Set.indicator_apply] using h

private lemma total1 (w : Bool) : total X 1 w = first w := by
  simp only [total, X, ite_apply, Pi.zero_apply]
  rw [block 1 2 (by norm_num)]
  norm_num

private lemma total2 (w : Bool) : total X 2 w = second w * 2 := by
  simp only [total, X, ite_apply, Pi.zero_apply]
  rw [block 2 4 (by norm_num)]
  norm_num

private lemma cond1 (t : ℝ) (w : Bool) :
    (coin⁻[X 2 t | F ((1 : ℝ) / t)]) w = if t ∈ Ioc 2 4 then 2 else 0 := by
  by_cases ht : t ∈ Ioc (2 : ℝ) 4
  · have h : ¬ 1 / 2 ≤ (1 : ℝ) / t := by
      apply not_le.mpr
      exact (div_lt_iff₀ (by linarith [ht.1] : 0 < t)).2 (by linarith [ht.1])
    change (coin⁻[X 2 t | if 1 / 2 ≤ 1 / t then ⊤ else ⊥]) w = _
    rw [if_neg h, condLExp_bot, average]
    norm_num [X, ht, second]
    rw [show (4:ℝ≥0∞) = 2 * 2 by norm_num, ← mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]
  · simp [X, ht]

private lemma condLater (n : ℕ) (hn : 2 ≤ n) (t : ℝ) (w : Bool) :
    (coin⁻[X (n+1) t | F ((n : ℝ) / t)]) w = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  have h : X (2 + k + 1) t = 0 := by rw [show 2+k+1 = k+3 by omega]; rfl
  simp [h]

private lemma finiteX : ∀ (n : ℕ) (_ : 1 ≤ n), ∀ t ≥ (1 : ℝ), ∀ w, X n t w ≠ ⊤ := by
  intro n hn t _ w
  rcases n with _ | _ | _ | n
  · omega
  all_goals cases w <;> simp [X, first, second] <;> split_ifs <;> norm_num [first, second]

private lemma adapted : ∀ (n : ℕ) (_ : 1 ≤ n), ∀ t ≥ (1 : ℝ), Measurable[F ((n : ℝ) / t)] (X n t) := by
  intro n hn t ht
  rcases n with _ | _ | _ | n
  · omega
  · change Measurable[F (((1:ℕ):ℝ) / t)] (X 1 t)
    rw [Nat.cast_one]
    simp only [X]
    by_cases h : t ∈ Ioc (1 : ℝ) 2
    · have h' : (1:ℝ)/2 ≤ 1/t := (le_div_iff₀ (by linarith)).2 (by linarith [h.2])
      rw [if_pos h]
      change Measurable[if (1:ℝ)/2 ≤ 1/t then ⊤ else ⊥] first
      rw [if_pos h']
      exact fun _ _ => trivial
    · rw [if_neg h]
      exact @measurable_const ℝ≥0∞ Bool _ (F (1/t)) 0
  · change Measurable[F (((2:ℕ):ℝ) / t)] (X 2 t)
    rw [Nat.cast_ofNat]
    simp only [X]
    by_cases h : t ∈ Ioc (2 : ℝ) 4
    · have h' : (1:ℝ)/2 ≤ 2/t := (le_div_iff₀ (by linarith)).2 (by linarith [h.2])
      rw [if_pos h]
      change Measurable[if (1:ℝ)/2 ≤ 2/t then ⊤ else ⊥] second
      rw [if_pos h']
      exact fun _ _ => trivial
    · rw [if_neg h]
      exact @measurable_const ℝ≥0∞ Bool _ (F (2/t)) 0
  · exact @measurable_const ℝ≥0∞ Bool _ (F (_ / t)) 0

private lemma timeX : ∀ (n : ℕ) (_ : 1 ≤ n), ∀ w, AEMeasurable (fun t => X n t w) (volume.restrict (Ici 1)) := by
  intro n hn w
  rcases n with _ | _ | _ | n
  · omega
  · simp only [X, ite_apply, Pi.zero_apply]
    exact (Measurable.ite measurableSet_Ioc measurable_const measurable_const).aemeasurable
  · simp only [X, ite_apply, Pi.zero_apply]
    exact (Measurable.ite measurableSet_Ioc measurable_const measurable_const).aemeasurable
  · exact measurable_const.aemeasurable

private lemma timeC : ∀ (n : ℕ) (_ : 1 ≤ n), ∀ w, AEMeasurable
    (fun t : ℝ => (coin⁻[X (n+1) t | F ((n : ℝ) / t)]) w) (volume.restrict (Ici 1)) := by
  intro n hn w
  rcases eq_or_lt_of_le hn with he|hl
  · subst n
    change AEMeasurable (fun t : ℝ => (coin⁻[X 2 t | F (((1:ℕ):ℝ)/t)]) w) _
    rw [Nat.cast_one]
    simp_rw [cond1]
    exact (Measurable.ite (measurableSet_Ioc (a := (2:ℝ)) (b := 4)) measurable_const measurable_const).aemeasurable
  · simp only [condLater n hl]
    exact measurable_const.aemeasurable

end MaximalExample

open MaximalExample

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_469677.main) := by
  intro claim
  specialize claim Bool coin F X
  specialize claim finiteX adapted timeX timeC
  have bound := claim (by
    intro n hn
    apply Filter.Eventually.of_forall
    intro w
    rcases eq_or_lt_of_le hn with he|hl
    · subst n
      simp only [Nat.reduceAdd, Nat.cast_one, cond1, total1]
      rw [block 2 4 (by norm_num)]
      cases w <;> norm_num [first]
    · simp [condLater n hl]) 7 (by norm_num) 2 (by decide)
  have allHit : {w : Bool | ∃ n ∈ Icc 1 2, ((7 : ℝ≥0) : ℝ≥0∞) < total X n w} = univ := by
    apply eq_univ_of_forall
    intro w
    cases w
    · exact ⟨2, by constructor <;> decide, by norm_num [total2, second]⟩
    · exact ⟨1, by constructor <;> decide, by norm_num [total1, first]⟩
  rw [allHit, measure_univ, mul_one, average] at bound
  norm_num [total1, first] at bound
  rw [show (12:ℝ≥0∞) = 2 * 6 by norm_num, ← mul_assoc,
    ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul] at bound
  norm_num at bound
