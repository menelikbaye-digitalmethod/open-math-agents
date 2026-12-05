import OMAStatements.S_mo_314348
import Mathlib

namespace OMA.S_mo_314348

open MeasureTheory

abbrev Dsq : Set (ℝ × ℝ) := Set.Icc 0 1

lemma mem_Dsq (x : ℝ × ℝ) : x ∈ Dsq ↔ 0 ≤ x.1 ∧ x.1 ≤ 1 ∧ 0 ≤ x.2 ∧ x.2 ≤ 1 := by
  simp only [Dsq, Set.mem_Icc, Prod.le_def, Prod.fst_zero, Prod.snd_zero, Prod.fst_one,
    Prod.snd_one]
  tauto

lemma int_two (a b : ℝ × ℝ) (f : ℝ × ℝ → ℝ) :
    ∫ x, f x ∂(Measure.dirac a + Measure.dirac b) = f a + f b := by
  rw [integral_add_measure (integrable_dirac (by simp)) (integrable_dirac (by simp)),
    integral_dirac, integral_dirac]

lemma int_two' (a b : ℝ × ℝ) (c d : ENNReal) (hc : c ≠ ⊤) (hd : d ≠ ⊤) (f : ℝ × ℝ → ℝ) :
    ∫ x, f x ∂(c • Measure.dirac a + d • Measure.dirac b) = c.toReal * f a + d.toReal * f b := by
  rw [integral_add_measure ((integrable_dirac (by simp)).smul_measure hc)
    ((integrable_dirac (by simp)).smul_measure hd),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
  simp

lemma maxTwo (a b : ℝ × ℝ) (ha : a ∈ Dsq) (hb : b ∈ Dsq) (hab : a ≠ b) (g : ℝ × ℝ → ℝ)
    (gc : Continuous g) (gconv : ConvexOn ℝ Dsq g) (hg1 : ∀ x ∈ Dsq, g x ≤ 1)
    (hga : g a = 1) (hgb : g b = 1) (hgeq : ∀ x ∈ Dsq, g x = 1 → x = a ∨ x = b)
    (ha1 : a.1 = 0) (hb1 : b.1 = 1) :
    OMA.S_mo_314348.Maximal Dsq (Measure.dirac a + Measure.dirac b) := by
  have hDm : MeasurableSet Dsq := measurableSet_Icc
  refine ⟨?_, ?_⟩
  · rw [ae_add_measure_iff]
    constructor
    · exact (ae_dirac_iff (p := fun x => x ∈ Dsq) hDm).mpr ha
    · exact (ae_dirac_iff (p := fun x => x ∈ Dsq) hDm).mpr hb
  · intro ν hfin hνD hineq
    have hrestr : ν.restrict Dsq = ν := Measure.restrict_eq_self_of_ae_mem hνD
    have hint : ∀ f : ℝ × ℝ → ℝ, Continuous f → Integrable f ν := fun f hf => by
      have := hf.continuousOn.integrableOn_compact (μ := ν) (isCompact_Icc (a := (0 : ℝ × ℝ)) (b := 1))
      rwa [IntegrableOn, hrestr] at this
    have hconst : ∀ k : ℝ, ConvexOn ℝ Dsq (fun _ => k) := fun k => convexOn_const k (convex_Icc 0 1)
    have h1 := hineq (fun _ => 1) continuousOn_const (hconst 1)
    have h2 := hineq (fun _ => -1) continuousOn_const (hconst (-1))
    rw [int_two] at h1 h2
    simp only [integral_const, smul_eq_mul] at h1 h2
    have hmass : ν.real Set.univ = 2 := by linarith
    have h3 := hineq g gc.continuousOn gconv
    rw [int_two, hga, hgb] at h3
    have hnn : 0 ≤ᵐ[ν] fun x => 1 - g x := hνD.mono (fun x hx => by
      simp only [Pi.zero_apply, sub_nonneg]; exact hg1 x hx)
    have hz : ∫ x, (1 - g x) ∂ν = 0 := by
      rw [integral_sub (integrable_const 1) (hint g gc), integral_const, smul_eq_mul, hmass]
      have := integral_nonneg_of_ae hnn
      rw [integral_sub (integrable_const 1) (hint g gc), integral_const, smul_eq_mul, hmass] at this
      linarith
    have hae0 := (integral_eq_zero_iff_of_nonneg_ae hnn ((integrable_const 1).sub (hint g gc))).mp hz
    have hab2 : ∀ᵐ x ∂ν, x = a ∨ x = b := by
      filter_upwards [hνD, hae0] with x hx h0
      simp only [Pi.zero_apply] at h0
      exact hgeq x hx (by linarith)
    obtain ⟨c, hc⟩ : ∃ c, ν {a} = c := ⟨_, rfl⟩
    obtain ⟨d, hd⟩ : ∃ d, ν {b} = d := ⟨_, rfl⟩
    have hct : c ≠ ⊤ := hc ▸ measure_ne_top ν _
    have hdt : d ≠ ⊤ := hd ▸ measure_ne_top ν _
    have hν : ν = c • Measure.dirac a + d • Measure.dirac b := by
      ext s hs
      have hnull : ν {x | x = a ∨ x = b}ᶜ = 0 := by
        rw [Set.compl_ofPred]; exact ae_iff.mp hab2
      rw [← measure_inter_conull (s := s) hnull]
      simp only [Measure.add_apply, Measure.smul_apply, Measure.dirac_apply' _ hs, smul_eq_mul]
      have hba : b ≠ a := Ne.symm hab
      by_cases ha' : a ∈ s <;> by_cases hb' : b ∈ s
      · have : s ∩ {x | x = a ∨ x = b} = {a} ∪ {b} := by
          ext x; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_union,
            Set.mem_singleton_iff]
          constructor
          · rintro ⟨_, h⟩; exact h
          · rintro (h | h) <;> subst h <;> simp_all
        rw [this, measure_union (Set.disjoint_singleton.mpr hab) (measurableSet_singleton b),
          hc, hd]
        simp [ha', hb']
      · have : s ∩ {x | x = a ∨ x = b} = {a} := by
          ext x; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_singleton_iff]
          constructor
          · rintro ⟨hx1, h | h⟩
            · exact h
            · subst h; exact absurd hx1 hb'
          · rintro rfl; exact ⟨ha', Or.inl rfl⟩
        rw [this, hc]; simp [ha', hb']
      · have : s ∩ {x | x = a ∨ x = b} = {b} := by
          ext x; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_singleton_iff]
          constructor
          · rintro ⟨hx1, h | h⟩
            · subst h; exact absurd hx1 ha'
            · exact h
          · rintro rfl; exact ⟨hb', Or.inr rfl⟩
        rw [this, hd]; simp [ha', hb']
      · have : s ∩ {x | x = a ∨ x = b} = ∅ := by
          ext x; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
            iff_false, not_and]
          rintro h1 (h | h) <;> subst h <;> contradiction
        rw [this]; simp [ha', hb']
    have hfst : ConvexOn ℝ Dsq (fun x : ℝ × ℝ => x.1) :=
      ⟨convex_Icc 0 1, fun x _ y _ s t _ _ _ => by simp⟩
    have hnfst : ConvexOn ℝ Dsq (fun x : ℝ × ℝ => -x.1) :=
      ⟨convex_Icc 0 1, fun x _ y _ s t _ _ _ => by simp⟩
    have h4 := hineq (fun x : ℝ × ℝ => x.1) continuous_fst.continuousOn hfst
    have h5 := hineq (fun x : ℝ × ℝ => -x.1) continuous_fst.neg.continuousOn hnfst
    rw [int_two] at h4 h5
    rw [hν, int_two' a b c d hct hdt] at h4 h5
    have hmass' := hmass
    rw [hν] at hmass'
    simp only [measureReal_def, Measure.add_apply, Measure.smul_apply, Measure.dirac_apply,
      Set.indicator_univ, Pi.one_apply, smul_eq_mul, mul_one] at hmass'
    rw [ENNReal.toReal_add hct hdt] at hmass'
    rw [ha1, hb1] at h4 h5
    have hd1 : d.toReal = 1 := by linarith
    have hc1 : c.toReal = 1 := by linarith
    have hc1' : c = 1 := (ENNReal.toReal_eq_one_iff c).mp hc1
    have hd1' : d = 1 := (ENNReal.toReal_eq_one_iff d).mp hd1
    rw [hν, hc1', hd1', one_smul, one_smul]

lemma convAbs (u v w : ℝ) : ConvexOn ℝ Dsq (fun x : ℝ × ℝ => |u * x.1 + v * x.2 + w|) := by
  refine ⟨convex_Icc 0 1, fun x _ y _ s t hs ht hst => ?_⟩
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  have : u * (s * x.1 + t * y.1) + v * (s * x.2 + t * y.2) + w =
      s * (u * x.1 + v * x.2 + w) + t * (u * y.1 + v * y.2 + w) := by
    have : w = (s + t) * w := by rw [hst, one_mul]
    nth_rewrite 1 [this]; ring
  rw [this]
  calc |s * (u * x.1 + v * x.2 + w) + t * (u * y.1 + v * y.2 + w)|
      ≤ |s * (u * x.1 + v * x.2 + w)| + |t * (u * y.1 + v * y.2 + w)| := abs_add_le _ _
    _ = s * |u * x.1 + v * x.2 + w| + t * |u * y.1 + v * y.2 + w| := by
      rw [abs_mul, abs_mul, abs_of_nonneg hs, abs_of_nonneg ht]

lemma contAbs (u v w : ℝ) : Continuous (fun x : ℝ × ℝ => |u * x.1 + v * x.2 + w|) := by
  fun_prop

lemma max1 : OMA.S_mo_314348.Maximal Dsq
    (Measure.dirac ((0 : ℝ), (0 : ℝ)) + Measure.dirac ((1 : ℝ), (1 : ℝ))) := by
  refine maxTwo _ _ (by rw [mem_Dsq]; norm_num) (by rw [mem_Dsq]; norm_num)
    (by simp [Prod.ext_iff]) _ (contAbs 1 1 (-1)) (convAbs 1 1 (-1)) ?_ (by norm_num)
    (by norm_num) ?_ rfl rfl
  · intro x hx
    rw [mem_Dsq] at hx
    rw [abs_le]; constructor <;> linarith
  · intro x hx h
    rw [mem_Dsq] at hx
    rcases abs_eq (zero_le_one) |>.mp h with h | h
    · right; ext <;> simp <;> linarith
    · left; ext <;> simp <;> linarith

lemma max2 : OMA.S_mo_314348.Maximal Dsq
    (Measure.dirac ((0 : ℝ), (1 : ℝ)) + Measure.dirac ((1 : ℝ), (0 : ℝ))) := by
  refine maxTwo _ _ (by rw [mem_Dsq]; norm_num) (by rw [mem_Dsq]; norm_num)
    (by simp [Prod.ext_iff]) _ (contAbs (-1) 1 0) (convAbs (-1) 1 0) ?_ (by norm_num)
    (by norm_num) ?_ rfl rfl
  · intro x hx
    rw [mem_Dsq] at hx
    rw [abs_le]; constructor <;> linarith
  · intro x hx h
    rw [mem_Dsq] at hx
    rcases abs_eq (zero_le_one) |>.mp h with h | h
    · left; ext <;> simp <;> linarith
    · right; ext <;> simp <;> linarith

end OMA.S_mo_314348

open MeasureTheory OMA.S_mo_314348 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_314348.main) := by
  intro h
  let μ1 : Measure (ℝ × ℝ) := Measure.dirac ((0 : ℝ), (0 : ℝ)) + Measure.dirac ((1 : ℝ), (1 : ℝ))
  let μ2 : Measure (ℝ × ℝ) := Measure.dirac ((0 : ℝ), (1 : ℝ)) + Measure.dirac ((1 : ℝ), (0 : ℝ))
  let j1 : JordanDecomposition (ℝ × ℝ) :=
    { posPart := μ1, negPart := 0, mutuallySingular := Measure.MutuallySingular.zero_right }
  let j2 : JordanDecomposition (ℝ × ℝ) :=
    { posPart := μ2, negPart := 0, mutuallySingular := Measure.MutuallySingular.zero_right }
  have hj1 : j1.toSignedMeasure.toJordanDecomposition = j1 :=
    JordanDecomposition.toJordanDecomposition_toSignedMeasure j1
  have hj2 : j2.toSignedMeasure.toJordanDecomposition = j2 :=
    JordanDecomposition.toJordanDecomposition_toSignedMeasure j2
  have hB1 : Boundary Dsq j1.toSignedMeasure := by
    unfold Boundary; rw [hj1]; show OMA.S_mo_314348.Maximal Dsq (μ1 + 0); rw [add_zero]
    exact max1
  have hB2 : Boundary Dsq j2.toSignedMeasure := by
    unfold Boundary; rw [hj2]; show OMA.S_mo_314348.Maximal Dsq (μ2 + 0); rw [add_zero]
    exact max2
  have hEq := h (ℝ × ℝ) Dsq isCompact_Icc (convex_Icc 0 1) j1.toSignedMeasure j2.toSignedMeasure
    hB1 hB2 (by
      intro f _ haff
      unfold Evaluation
      rw [hj1, hj2]
      show ∫ x, f x ∂μ1 - ∫ x, f x ∂(0 : Measure (ℝ × ℝ)) =
        ∫ x, f x ∂μ2 - ∫ x, f x ∂(0 : Measure (ℝ × ℝ))
      simp only [μ1, μ2, int_two, integral_zero_measure, sub_zero]
      have e1 := haff ((0 : ℝ), (0 : ℝ)) (by rw [mem_Dsq]; norm_num) ((1 : ℝ), (1 : ℝ))
        (by rw [mem_Dsq]; norm_num) (1/2) (1/2) (by norm_num) (by norm_num) (by norm_num)
      have e2 := haff ((0 : ℝ), (1 : ℝ)) (by rw [mem_Dsq]; norm_num) ((1 : ℝ), (0 : ℝ))
        (by rw [mem_Dsq]; norm_num) (1/2) (1/2) (by norm_num) (by norm_num) (by norm_num)
      have hp : ((1/2 : ℝ) • ((0 : ℝ), (0 : ℝ)) + (1/2 : ℝ) • ((1 : ℝ), (1 : ℝ))) =
          ((1/2 : ℝ) • ((0 : ℝ), (1 : ℝ)) + (1/2 : ℝ) • ((1 : ℝ), (0 : ℝ))) := by
        ext <;> simp
      rw [hp, e2] at e1
      linarith)
  have hjj : j1 = j2 := by rw [← hj1, ← hj2, hEq]
  have hμ : μ1 = μ2 := congrArg JordanDecomposition.posPart hjj
  have := congrArg (fun m : Measure (ℝ × ℝ) => m {((0 : ℝ), (0 : ℝ))}) hμ
  simp [μ1, μ2, Set.indicator, Prod.ext_iff] at this
