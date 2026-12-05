import OMAStatements.S_mo_142880
import Mathlib

/-!
The two maximizing locations have upper and lower signed tails of order
exp(-d²x/2)/(1+x)^(3/2). We first prove the Gaussian walk estimates,
then use reflection and independent increments for the continuous path.
The tail comparison gives an additive shift with multiplier one.
-/

namespace N0

open Real Finset

lemma Q187 (n : ℕ) :
    (Real.sqrt ((n : ℝ) + 1))⁻¹ ≤ 2 * (Real.sqrt ((n : ℝ) + 1) - Real.sqrt (n : ℝ)) := by
  have h₁ : 0 < Real.sqrt ((n : ℝ) + 1) := Real.sqrt_pos.2 (by positivity)
  rw [← one_div, div_le_iff₀ h₁]
  have h₂ := Real.sq_sqrt (show (0 : ℝ) ≤ n by positivity)
  have h₃ := Real.sq_sqrt (show (0 : ℝ) ≤ (n : ℝ) + 1 by positivity)
  nlinarith [sq_nonneg (Real.sqrt ((n : ℝ) + 1) - Real.sqrt (n : ℝ))]

lemma Q178 (n : ℕ) :
    (∑ k ∈ range n, (Real.sqrt ((k : ℝ) + 1))⁻¹) ≤ 2 * Real.sqrt (n : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, Nat.cast_succ]
    linarith [Q187 n]

lemma Q145 {a : ℕ → ℝ}
    (hpos : ∀ n, 0 ≤ a n) (hmono : Antitone a)
    (hconv : ∀ n, (∑ k ∈ range (n + 1), a k * a (n - k)) = 1) (n : ℕ) :
    a n ≤ (Real.sqrt ((n : ℝ) + 1))⁻¹ := by
  have hsum : ((n : ℝ) + 1) * a n ^ 2 ≤ 1 := calc
    _ = ∑ _k ∈ range (n + 1), a n ^ 2 := by simp
    _ ≤ ∑ k ∈ range (n + 1), a k * a (n - k) := by
      refine sum_le_sum fun k hk => ?_
      rw [sq]
      exact mul_le_mul (hmono (by simpa using mem_range.mp hk))
        (hmono (Nat.sub_le ..)) (hpos n) (hpos k)
    _ = _ := hconv n
  have hroot : 0 < Real.sqrt ((n : ℝ) + 1) := Real.sqrt_pos.2 (by positivity)
  have hsquare : (a n * Real.sqrt ((n : ℝ) + 1)) ^ 2 ≤ 1 := by
    rw [mul_pow, Real.sq_sqrt (by positivity), mul_comm]
    exact hsum
  rw [← one_div, le_div_iff₀ hroot]
  nlinarith [sq_nonneg (a n * Real.sqrt ((n : ℝ) + 1) - 1)]

lemma Q185 {a : ℕ → ℝ}
    (hpos : ∀ n, 0 ≤ a n) (hmono : Antitone a)
    (hconv : ∀ n, (∑ k ∈ range (n + 1), a k * a (n - k)) = 1) (n : ℕ) :
    (6 * Real.sqrt ((n : ℝ) + 1))⁻¹ ≤ a n := by
  have hbound (k : ℕ) : a k * a (2 * n - k) ≤ a n * (a k + a (2 * n - k)) := by
    rcases le_or_gt n k with h | h
    · exact (mul_le_mul_of_nonneg_right (hmono h) (hpos _)).trans
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (hpos _)) (hpos _))
    · rw [mul_comm (a k)]
      exact (mul_le_mul_of_nonneg_right (hmono (by omega)) (hpos _)).trans
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (hpos _)) (hpos _))
  have hsum : 1 ≤ 2 * a n * (∑ k ∈ range (2 * n + 1), a k) := calc
    1 = ∑ k ∈ range (2 * n + 1), a k * a (2 * n - k) := (hconv _).symm
    _ ≤ ∑ k ∈ range (2 * n + 1), a n * (a k + a (2 * n - k)) :=
      sum_le_sum fun k _ => hbound k
    _ = _ := by
      have hreflect := sum_range_reflect a (2 * n + 1)
      simp at hreflect
      rw [← mul_sum, sum_add_distrib, hreflect]
      ring
  have hsum' : (∑ k ∈ range (2 * n + 1), a k) ≤ 2 * Real.sqrt ((2 * n + 1 : ℕ) : ℝ) :=
    (sum_le_sum fun k _ => Q145 hpos hmono hconv k).trans (Q178 _)
  have hroot : Real.sqrt ((2 * n + 1 : ℕ) : ℝ) ≤ (3 / 2) * Real.sqrt ((n : ℝ) + 1) := by
    rw [Real.sqrt_le_iff]
    · constructor
      · positivity
      · rw [mul_pow, Real.sq_sqrt (by positivity)]
        push_cast
        linarith
  have hh : 1 ≤ 2 * a n * (2 * ((3 / 2) * Real.sqrt ((n : ℝ) + 1))) :=
    hsum.trans (mul_le_mul_of_nonneg_left
      (hsum'.trans (mul_le_mul_of_nonneg_left hroot (by norm_num))) (by nlinarith [hpos n]))
  rw [← one_div, div_le_iff₀ (by positivity : 0 < 6 * Real.sqrt ((n : ℝ) + 1))]
  nlinarith only [hh]

end N0


namespace N0

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ}

/-- Reverse the increments up to a fixed time and retain the subsequent increments. -/
noncomputable def Q12 (B : ℝ≥0 → Ω → ℝ) (k t : ℝ≥0) (ω : Ω) : ℝ :=
  B (max k t) ω - B (k - t) ω

lemma Q22 (hB : IsPreBrownianReal B P) (k : ℝ≥0) :
    IsPreBrownianReal (Q12 B k) P := by
  refine IsGaussianProcess.isPreBrownianReal_of_covariance ?_ ?_ ?_
  · apply hB.isGaussianProcess.of_isGaussianProcess
    intro t
    exact ⟨{max k t, k - t},
      { toFun v := v ⟨max k t, by simp⟩ - v ⟨k - t, by simp⟩
        map_add' x y := by simp; abel
        map_smul' c x := by simp; ring }, fun _ => rfl⟩
  · intro t
    unfold Q12
    rw [integral_sub, hB.integral_eval, hB.integral_eval, sub_zero]
    all_goals exact hB.integrable_eval _
  · intro s t hst
    unfold Q12
    rw [covariance_fun_sub_fun_sub]
    · simp_rw [hB.covariance_fun_eval]
      have hms : max k s ≤ max k t := max_le_max_left _ hst
      have hsubT : k - t ≤ max k s := (tsub_le_self).trans (le_max_left _ _)
      have hsubS : k - s ≤ max k t := (tsub_le_self).trans (le_max_left _ _)
      have hsub : k - t ≤ k - s := tsub_le_tsub_left hst _
      rw [min_eq_left hms, min_eq_right hsubT, min_eq_left hsubS, min_eq_right hsub]
      rcases le_or_gt s k with hsk | hsk
      · rw [max_eq_left hsk, NNReal.coe_sub hsk]
        ring
      · rw [max_eq_right hsk.le, tsub_eq_zero_of_le hsk.le]
        simp
    all_goals exact (hB.isGaussianProcess.hasGaussianLaw_eval _).memLp_two

def survives (B : ℝ≥0 → Ω → ℝ) (n : ℕ) (barrier : ℝ) : Set Ω :=
  {ω | ∀ j : Fin (n + 1), -barrier ≤ B (j.val : ℝ≥0) ω}

lemma Q68 {C : ℝ≥0 → Ω → ℝ}
    (hB : IsPreBrownianReal B P) (hC : IsPreBrownianReal C P) (n : ℕ) (barrier : ℝ) :
    P (survives B n barrier) = P (survives C n barrier) := by
  let I : Finset ℝ≥0 := (Finset.range (n + 1)).image (fun j : ℕ => (j : ℝ≥0))
  have hI (j : Fin (n + 1)) : (j.val : ℝ≥0) ∈ I :=
    Finset.mem_image.mpr ⟨j.val, Finset.mem_range.mpr j.isLt, rfl⟩
  let A : Set (I → ℝ) := {x | ∀ j : Fin (n + 1), -barrier ≤ x ⟨j.val, hI j⟩}
  have hA : MeasurableSet A := by
    have hset : A = ⋂ j : Fin (n + 1), {x : I → ℝ | -barrier ≤ x ⟨j.val, hI j⟩} := by
      ext x
      simp [A]
    rw [hset]
    exact MeasurableSet.iInter fun j => measurableSet_le measurable_const (measurable_pi_apply _)
  calc
    P (survives B n barrier) = BrownianReal.projectiveFamily I A := (hB.hasLaw I).measure_eq hA
    _ = P (survives C n barrier) := ((hC.hasLaw I).measure_eq hA).symm

end N0
namespace N0

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ}

noncomputable def Q1 (B : ℝ≥0 → Ω → ℝ) (P : Measure Ω) (n : ℕ) (y : ℝ) : ℝ :=
  P.real (survives B n y)

lemma Q15 (n : ℕ) (y : ℝ) :
    0 ≤ Q1 B P n y := ENNReal.toReal_nonneg

lemma Q58 (y : ℝ) : Antitone (fun n => Q1 B P n y) := by
  intro m n h
  apply measureReal_mono _ (measure_ne_top P _)
  intro ω hω j
  exact hω ⟨j.val, by omega⟩

def Q69 (B : ℝ≥0 → Ω → ℝ) {n : ℕ} (k : Fin (n + 1)) : Set Ω :=
  {ω | ∀ j : Fin (n + 1), B (j.val : ℝ≥0) ω ≤ B (k.val : ℝ≥0) ω}

lemma Q128 (hB : IsPreBrownianReal B P) {n : ℕ} (k : Fin (n + 1)) :
    NullMeasurableSet (Q69 B k) P := by
  rw [show Q69 B k =
    ⋂ j : Fin (n + 1), {ω | B (j.val : ℝ≥0) ω ≤ B (k.val : ℝ≥0) ω} by ext ω; simp [Q69]]
  exact NullMeasurableSet.iInter fun j => nullMeasurableSet_le (hB.aemeasurable _) (hB.aemeasurable _)

lemma Q146 (hB : IsPreBrownianReal B P) {s t : ℝ≥0} (hst : s ≠ t) :
    P {ω | B s ω = B t ω} = 0 := by
  have hv : nndist (s : ℝ) (t : ℝ) ≠ 0 := by
    intro h
    exact hst (NNReal.eq (nndist_eq_zero.mp h))
  letI : NullSingletonClass (gaussianReal 0 (nndist (s : ℝ) (t : ℝ))) :=
    nullSingletonClass_gaussianReal hv
  have hz : gaussianReal 0 (nndist (s : ℝ) (t : ℝ)) {0} = 0 := measure_singleton 0
  have hm := (hB.hasLaw_sub s t).measure_eq (p := fun x : ℝ => x = 0) (measurableSet_singleton 0)
  have hset : {ω | B s ω = B t ω} = {ω | (B s - B t) ω = 0} := by
    ext ω
    simp [Pi.sub_apply, sub_eq_zero]
  rw [hset, hm]
  exact hz

def Q11 (B : ℝ≥0 → Ω → ℝ) (k t : ℝ≥0) (ω : Ω) : ℝ :=
  B (k + t) ω - B k ω

def Q3 (B : ℝ≥0 → Ω → ℝ) (k : ℝ≥0) (ω : Ω) (t : Set.Iic k) : ℝ :=
  B t.val ω

def Q167 (k : ℕ) : Set (Set.Iic (k : ℝ≥0) → ℝ) :=
  {f | ∀ j : Fin (k + 1),
    f ⟨(k : ℝ≥0) - (j.val : ℝ≥0), mem_Iic.mpr tsub_le_self⟩ ≤ f ⟨k, mem_Iic.mpr le_rfl⟩}

def Q136 (m : ℕ) : Set (ℝ≥0 → ℝ) :=
  {f | ∀ j : Fin (m + 1), f (j.val : ℝ≥0) ≤ 0}

lemma Q190 (k : ℕ) : MeasurableSet (Q167 k) := by
  rw [show Q167 k = ⋂ j : Fin (k + 1), {f : Set.Iic (k : ℝ≥0) → ℝ |
      f ⟨(k : ℝ≥0) - (j.val : ℝ≥0), mem_Iic.mpr tsub_le_self⟩ ≤ f ⟨k, mem_Iic.mpr le_rfl⟩} by
      ext f; simp [Q167]]
  exact MeasurableSet.iInter fun j => measurableSet_le (measurable_pi_apply _) (measurable_pi_apply _)

lemma Q186 (m : ℕ) : MeasurableSet (Q136 m) := by
  rw [show Q136 m = ⋂ j : Fin (m + 1), {f : ℝ≥0 → ℝ | f (j.val : ℝ≥0) ≤ 0} by
      ext f; simp [Q136]]
  exact MeasurableSet.iInter fun j => measurableSet_le (measurable_pi_apply _) measurable_const

lemma Q173 (B : ℝ≥0 → Ω → ℝ) (k : ℕ) :
    Q3 B k ⁻¹' Q167 k = survives (Q12 B k) k 0 := by
  ext ω
  change (∀ j : Fin (k + 1), B ((k : ℝ≥0) - (j.val : ℝ≥0)) ω ≤ B k ω) ↔ _
  simp only [survives, mem_ofPred_eq, neg_zero, Q12, sub_nonneg]
  apply forall_congr'
  intro j
  have hj : (j.val : ℝ≥0) ≤ (k : ℝ≥0) := by exact_mod_cast (show j.val ≤ k by omega)
  rw [max_eq_left hj]

lemma Q162 (B : ℝ≥0 → Ω → ℝ) (k m : ℕ) :
    (fun ω t => Q11 B k t ω) ⁻¹' Q136 m = survives (-(Q11 B k)) m 0 := by
  ext ω
  change (∀ j : Fin (m + 1), Q11 B (k : ℝ≥0) (j.val : ℝ≥0) ω ≤ 0) ↔ _
  simp [survives]

lemma Q147 {i k : ℕ} (h : i ≤ k) :
    (k : ℝ≥0) - ((k - i : ℕ) : ℝ≥0) = (i : ℝ≥0) := by
  have hs : (i : ℝ≥0) + ((k - i : ℕ) : ℝ≥0) = k := by
    exact_mod_cast (Nat.add_sub_of_le h)
  rw [← hs, add_tsub_cancel_right]

lemma Q156 (B : ℝ≥0 → Ω → ℝ) {n : ℕ} (k : Fin (n + 1)) :
    Q69 B k =
      (Q3 B k.val ⁻¹' Q167 k.val) ∩
      ((fun ω t => Q11 B k.val t ω) ⁻¹' Q136 (n - k.val)) := by
  ext ω
  change (∀ j : Fin (n + 1), B (j.val : ℝ≥0) ω ≤ B (k.val : ℝ≥0) ω) ↔
    (∀ j : Fin (k.val + 1), B ((k.val : ℝ≥0) - (j.val : ℝ≥0)) ω ≤ B (k.val : ℝ≥0) ω) ∧
      (∀ j : Fin (n - k.val + 1), B ((k.val : ℝ≥0) + (j.val : ℝ≥0)) ω - B (k.val : ℝ≥0) ω ≤ 0)
  constructor
  · intro h
    constructor
    · intro j
      let i : Fin (n + 1) := ⟨k.val - j.val, by omega⟩
      have hcast : ((i.val : ℕ) : ℝ≥0) = (k.val : ℝ≥0) - (j.val : ℝ≥0) := by
        apply NNReal.eq
        push_cast [NNReal.coe_sub (show (j.val : ℝ≥0) ≤ (k.val : ℝ≥0) by exact_mod_cast (show j.val ≤ k.val by omega))]
        exact Nat.cast_sub (by omega)
      simpa only [hcast] using h i
    · intro j
      let i : Fin (n + 1) := ⟨k.val + j.val, by omega⟩
      exact sub_nonpos.mpr (by simpa only [i, Nat.cast_add] using h i)
  · rintro ⟨hp, hf⟩ j
    rcases le_or_gt j.val k.val with hj | hj
    · let i : Fin (k.val + 1) := ⟨k.val - j.val, by omega⟩
      simpa only [i, Q147 hj] using hp i
    · let i : Fin (n - k.val + 1) := ⟨j.val - k.val, by omega⟩
      have hi : (k.val : ℝ≥0) + (i.val : ℝ≥0) = (j.val : ℝ≥0) := by
        exact_mod_cast (Nat.add_sub_of_le hj.le)
      simpa only [hi] using sub_nonpos.mp (hf i)

lemma Q168 (hB : IsPreBrownianReal B P) {n : ℕ} (k : Fin (n + 1)) :
    P (Q69 B k) = P (survives B k.val 0) * P (survives B (n - k.val) 0) := by
  have hi : IndepFun (Q3 B (k.val : ℝ≥0)) (fun ω t => Q11 B k.val t ω) P :=
    (hB.indepFun_shift (k.val : ℝ≥0)).symm
  have hC : IsPreBrownianReal (-(Q11 B (k.val : ℝ≥0))) P :=
    IsPreBrownianReal.neg (hB.shift (k.val : ℝ≥0))
  rw [Q156, hi.measure_inter_preimage_eq_mul _ _ (Q190 _) (Q186 _)]
  rw [Q173, Q162,
    Q68 (Q22 hB (k.val : ℝ≥0)) hB,
    Q68 hC hB]

lemma Q47 (hB : IsPreBrownianReal B P) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
      Q1 B P k 0 * Q1 B P (n - k) 0 = 1 := by
  classical
  have hdisj : Pairwise (fun i j : Fin (n + 1) => AEDisjoint P (Q69 B i) (Q69 B j)) := by
    intro i j hij
    apply measure_mono_null ?_ (Q146 hB (s := (i.val : ℝ≥0)) (t := (j.val : ℝ≥0))
      (by
        intro h
        apply hij
        apply Fin.ext
        exact_mod_cast h))
    intro ω hω
    exact le_antisymm (hω.2 i) (hω.1 j)
  have hunion : ⋃ k : Fin (n + 1), Q69 B k = univ := by
    ext ω
    obtain ⟨k, _, hk⟩ := Finset.exists_max_image Finset.univ
      (fun k : Fin (n + 1) => B (k.val : ℝ≥0) ω) Finset.univ_nonempty
    simp only [mem_iUnion, mem_univ, iff_true]
    exact ⟨k, fun j => hk j (Finset.mem_univ _)⟩
  have hsum : ∑ k : Fin (n + 1), P (Q69 B k) = 1 := by
    simpa only [tsum_fintype, hunion, measure_univ] using
      (measure_iUnion₀ hdisj (Q128 hB)).symm
  have hsumR := congrArg ENNReal.toReal hsum
  rw [ENNReal.toReal_sum (fun k _ => measure_ne_top P _), ENNReal.toReal_one] at hsumR
  rw [← Fin.sum_univ_eq_sum_range]
  simpa only [Q168 hB, ENNReal.toReal_mul, Q1, measureReal_def] using hsumR

end N0
namespace N0

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

lemma Q142 {U : Type*} [MeasurableSpace U]
    (μ : Measure U) [IsProbabilityMeasure μ] (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (A : Set (U × ℝ)) (hA : MeasurableSet A)
    (hmono : ∀ u, IsUpperSet (Prod.mk u ⁻¹' A)) (y : ℝ) :
    (μ.prod ν) A * ν (Ici y) ≤ (μ.prod ν) (A ∩ (univ ×ˢ Ici y)) := by
  rw [Measure.prod_apply hA, Measure.prod_apply (hA.inter (MeasurableSet.univ.prod measurableSet_Ici)),
    ← lintegral_mul_const' _ _ (measure_ne_top ν (Ici y))]
  apply lintegral_mono
  intro u
  have hfib : Prod.mk u ⁻¹' (A ∩ (univ ×ˢ Ici y)) = (Prod.mk u ⁻¹' A) ∩ Ici y := by
    ext z
    simp
  change ν (Prod.mk u ⁻¹' A) * ν (Ici y) ≤ ν (Prod.mk u ⁻¹' (A ∩ (univ ×ˢ Ici y)))
  rw [hfib]
  by_cases h : Prod.mk u ⁻¹' A ⊆ Ici y
  · rw [inter_eq_left.mpr h]
    calc
      _ ≤ ν (Prod.mk u ⁻¹' A) * 1 := by gcongr; exact prob_le_one
      _ = _ := mul_one _
  · have hsub : Ici y ⊆ Prod.mk u ⁻¹' A := by
      obtain ⟨z, hz, hzy⟩ := Set.not_subset.mp h
      exact fun t ht => hmono u (le_trans (lt_of_not_ge hzy).le ht) hz
    rw [inter_eq_right.mpr hsub]
    calc
      _ ≤ 1 * ν (Ici y) := by gcongr; exact prob_le_one
      _ = _ := one_mul _

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ}

noncomputable def Q20 {m : ℕ} (j : Fin (m + 1)) : ℝ := (j.val : ℝ) / m

noncomputable def Q64 (B : ℝ≥0 → Ω → ℝ) {m : ℕ} (j : Fin (m + 1)) (ω : Ω) : ℝ :=
  B (j.val : ℝ≥0) ω - Q20 j * B (m : ℝ≥0) ω

lemma Q50 (hB : IsPreBrownianReal B P) {m : ℕ} (j : Fin (m + 1)) :
    AEMeasurable (Q64 B j) P :=
  (hB.aemeasurable _).sub (aemeasurable_const.mul (hB.aemeasurable _))

lemma Q59 (hB : IsPreBrownianReal B P) {m : ℕ} (hm : 0 < m) :
    IndepFun (fun ω (j : Fin (m + 1)) => Q64 B j ω) (B (m : ℝ≥0)) P := by
  let Y : Unit → Ω → ℝ := fun _ => B (m : ℝ≥0)
  have hJoint : IsGaussianProcess (Sum.elim (Q64 B (m := m)) Y) P := by
    apply hB.isGaussianProcess.of_isGaussianProcess
    intro i
    cases i with
    | inl j =>
      refine ⟨{(j.val : ℝ≥0), (m : ℝ≥0)},
        { toFun v := v ⟨j.val, by simp⟩ - Q20 j * v ⟨m, by simp⟩
          map_add' x y := by simp; ring
          map_smul' c x := by simp; ring }, fun _ => rfl⟩
    | inr t =>
      exact ⟨{(m : ℝ≥0)},
        { toFun v := v ⟨m, by simp⟩
          map_add' _ _ := rfl
          map_smul' _ _ := rfl }, fun _ => rfl⟩
  have hIndep := hJoint.indepFun_of_covariance_eq_zero (Q50 hB)
    (fun _ => hB.aemeasurable _) (fun j _ => by
      have hj : (j.val : ℝ≥0) ≤ (m : ℝ≥0) := by exact_mod_cast (show j.val ≤ m by omega)
      have hpos : (0 : ℝ) < m := by exact_mod_cast hm
      change cov[fun ω => B (j.val : ℝ≥0) ω - Q20 j * B (m : ℝ≥0) ω,
        B (m : ℝ≥0); P] = 0
      rw [covariance_fun_sub_left, covariance_const_mul_left, hB.covariance_eval,
        hB.covariance_eval, min_eq_left hj, min_self]
      · simp only [NNReal.coe_natCast, Q20]
        field_simp
        <;> ring
      all_goals
        first
        | exact (hB.isGaussianProcess.hasGaussianLaw_eval _).memLp_two
        | exact (hB.isGaussianProcess.hasGaussianLaw_eval _).memLp_two.const_mul _)
  exact hIndep.comp measurable_id (measurable_pi_apply ())

lemma Q98 (hB : IsPreBrownianReal B P) {m : ℕ} (hm : 0 < m) (y : ℝ) :
    P (survives B m 0) * P {ω | y ≤ B (m : ℝ≥0) ω} ≤
      P (survives B m 0 ∩ {ω | y ≤ B (m : ℝ≥0) ω}) := by
  let V (ω : Ω) (j : Fin (m + 1)) := Q64 B j ω
  let X := B (m : ℝ≥0)
  let A : Set ((Fin (m + 1) → ℝ) × ℝ) :=
    {z | ∀ j : Fin (m + 1), 0 ≤ z.1 j + Q20 j * z.2}
  have hV : AEMeasurable V P := aemeasurable_pi_lambda _ (Q50 hB)
  have hX : AEMeasurable X P := hB.aemeasurable _
  letI : IsProbabilityMeasure (P.map V) := Measure.isProbabilityMeasure_map hV
  letI : IsProbabilityMeasure (P.map X) := Measure.isProbabilityMeasure_map hX
  have hMeas : MeasurableSet A := by
    rw [show A = ⋂ j : Fin (m + 1), {z : (Fin (m + 1) → ℝ) × ℝ |
      0 ≤ z.1 j + Q20 j * z.2} by ext z; simp [A]]
    exact MeasurableSet.iInter fun j => measurableSet_le measurable_const
      (((measurable_pi_apply j).comp measurable_fst).add (measurable_const.mul measurable_snd))
  have hMono (v : Fin (m + 1) → ℝ) : IsUpperSet (Prod.mk v ⁻¹' A) := by
    intro x t hxt hx j
    have hnonneg : 0 ≤ Q20 j := by unfold Q20; positivity
    exact le_trans (hx j) (add_le_add_right (mul_le_mul_of_nonneg_left hxt hnonneg) _)
  have hMap : P.map (fun ω => (V ω, X ω)) = (P.map V).prod (P.map X) :=
    (Q59 hB hm).map_prod_eq_prod_map_map hV hX
  have hPre : (fun ω => (V ω, X ω)) ⁻¹' A = survives B m 0 := by
    ext ω
    simp [A, V, X, survives, Q64]
  have hA : ((P.map V).prod (P.map X)) A = P (survives B m 0) := by
    rw [← hMap, Measure.map_apply_of_aemeasurable (hV.prodMk hX) hMeas, hPre]
  have hI : ((P.map V).prod (P.map X)) (A ∩ (univ ×ˢ Ici y)) =
      P (survives B m 0 ∩ {ω | y ≤ B (m : ℝ≥0) ω}) := by
    rw [← hMap, Measure.map_apply_of_aemeasurable (hV.prodMk hX)
      (hMeas.inter (MeasurableSet.univ.prod measurableSet_Ici)), preimage_inter, hPre]
    congr 1
    ext ω
    simp [X]
  have hTail : P.map X (Ici y) = P {ω | y ≤ B (m : ℝ≥0) ω} :=
    Measure.map_apply_of_aemeasurable hX measurableSet_Ici
  simpa only [hA, hI, hTail] using Q142 (P.map V) (P.map X) A hMeas hMono y

end N0
namespace N0

open MeasureTheory ProbabilityTheory Set Real
open scoped NNReal ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ}

def Q97 {n : ℕ} (i : Fin (n + 1)) : Set.Iic (n : ℝ≥0) :=
  ⟨(i.val : ℝ≥0), mem_Iic.mpr (by exact_mod_cast (show i.val ≤ n by omega))⟩

def Q139 (m : ℕ) (y : ℝ) : Set (Set.Iic (m : ℝ≥0) → ℝ) :=
  {f | (∀ j : Fin (m + 1), 0 ≤ f (Q97 j)) ∧ y ≤ f ⟨m, mem_Iic.mpr le_rfl⟩}

def Q76 (n : ℕ) (y : ℝ) : Set (ℝ≥0 → ℝ) :=
  {f | ∀ j : Fin (n + 1), -y ≤ f (j.val : ℝ≥0)}

lemma Q191 (m : ℕ) (y : ℝ) : MeasurableSet (Q139 m y) := by
  rw [show Q139 m y =
    (⋂ j : Fin (m + 1), {f : Set.Iic (m : ℝ≥0) → ℝ | 0 ≤ f (Q97 j)}) ∩
      {f : Set.Iic (m : ℝ≥0) → ℝ | y ≤ f ⟨m, mem_Iic.mpr le_rfl⟩} by ext f; simp [Q139]]
  exact (MeasurableSet.iInter fun j => measurableSet_le measurable_const (measurable_pi_apply _)).inter
    (measurableSet_le measurable_const (measurable_pi_apply _))

lemma Q179 (n : ℕ) (y : ℝ) : MeasurableSet (Q76 n y) := by
  rw [show Q76 n y = ⋂ j : Fin (n + 1), {f : ℝ≥0 → ℝ | -y ≤ f (j.val : ℝ≥0)} by
    ext f; simp [Q76]]
  exact MeasurableSet.iInter fun j => measurableSet_le measurable_const (measurable_pi_apply _)

lemma Q148 (hB : IsPreBrownianReal B P) {m : ℕ} (hm : 0 < m) (n : ℕ) (y : ℝ) :
    P (survives B m 0) * P {ω | y ≤ B (m : ℝ≥0) ω} * P (survives B n y) ≤
      P (survives B (m + n) 0) := by
  let F := Q3 B (m : ℝ≥0)
  let G (ω : Ω) (t : ℝ≥0) := Q11 B (m : ℝ≥0) t ω
  have hi : IndepFun F G P := (hB.indepFun_shift (m : ℝ≥0)).symm
  have hP : F ⁻¹' Q139 m y = survives B m 0 ∩ {ω | y ≤ B (m : ℝ≥0) ω} := by
    ext ω
    simp [F, Q3, Q139, survives, Q97]
  have hG : G ⁻¹' Q76 n y = survives (Q11 B (m : ℝ≥0)) n y := rfl
  have hC : IsPreBrownianReal (Q11 B (m : ℝ≥0)) P := hB.shift (m : ℝ≥0)
  have hlen : P (G ⁻¹' Q76 n y) = P (survives B n y) := by
    rw [hG, Q68 hC hB]
  calc
    _ ≤ P (F ⁻¹' Q139 m y) * P (G ⁻¹' Q76 n y) := by
      rw [hP, hlen]
      gcongr
      exact Q98 hB hm y
    _ = P (F ⁻¹' Q139 m y ∩ G ⁻¹' Q76 n y) :=
      (hi.measure_inter_preimage_eq_mul _ _ (Q191 m y) (Q179 n y)).symm
    _ ≤ _ := by
      apply measure_mono
      rw [hP, hG]
      intro ω hω j
      change -(0 : ℝ) ≤ B (j.val : ℝ≥0) ω
      simp only [neg_zero]
      rcases le_or_gt j.val m with hj | hj
      · simpa only [neg_zero] using hω.1.1 ⟨j.val, by omega⟩
      · let i : Fin (n + 1) := ⟨j.val - m, by omega⟩
        have hcast : (m : ℝ≥0) + (i.val : ℝ≥0) = (j.val : ℝ≥0) := by
          exact_mod_cast (Nat.add_sub_of_le hj.le)
        have h := hω.2 i
        change -y ≤ B ((m : ℝ≥0) + (i.val : ℝ≥0)) ω - B (m : ℝ≥0) ω at h
        rw [hcast] at h
        have he : y ≤ B (m : ℝ≥0) ω := hω.1.2
        linarith

noncomputable def Q4 : ℝ := (gaussianReal 0 1).real (Ici 1)

lemma Q27 : 0 < Q4 := by
  have hne : (gaussianReal 0 1) (Ici 1) ≠ 0 := by
    intro h
    have hvol := (gaussianReal_absolutelyContinuous' 0 (one_ne_zero : (1 : ℝ≥0) ≠ 0)) h
    rw [Real.volume_Ici] at hvol
    exact ENNReal.top_ne_zero hvol
  exact ENNReal.toReal_pos hne (measure_ne_top _ _)

lemma Q99 (hB : IsPreBrownianReal B P) {r : ℕ} (hr : 0 < r)
    {y : ℝ} (hy : y ≤ r) :
    Q4 ≤ P.real {ω | y ≤ B ((r ^ 2 : ℕ) : ℝ≥0) ω} := by
  let m : ℝ≥0 := ((r ^ 2 : ℕ) : ℝ≥0)
  have hm : m ≠ 0 := by push_cast [m]; positivity
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr
  have hsqrt : Real.sqrt (m : ℝ) = (r : ℝ) := by
    push_cast [m]
    exact Real.sqrt_sq hrR.le
  have hScale := ((hB.smul hm).hasLaw_eval 1).measureReal_eq
    (p := fun x : ℝ => (1 : ℝ) ≤ x) measurableSet_Ici
  calc
    Q4 =
        P.real {ω | (1 : ℝ) ≤ (Real.sqrt (m : ℝ))⁻¹ * B (m * 1) ω} := hScale.symm
    _ ≤ _ := by
      apply measureReal_mono _ (measure_ne_top P _)
      intro ω hω
      change (1 : ℝ) ≤ (Real.sqrt (m : ℝ))⁻¹ * B (m * 1) ω at hω
      rw [mul_one, hsqrt, inv_mul_eq_div, le_div_iff₀ hrR, one_mul] at hω
      exact hy.trans hω

lemma Q94 (hB : IsPreBrownianReal B P) (n : ℕ) :
    Q1 B P n 0 ≤ (Real.sqrt ((n : ℝ) + 1))⁻¹ :=
  Q145 (fun m => Q15 m 0) (Q58 0)
    (Q47 hB) n

lemma Q95 (hB : IsPreBrownianReal B P) (n : ℕ) :
    (6 * Real.sqrt ((n : ℝ) + 1))⁻¹ ≤ Q1 B P n 0 :=
  Q185 (fun m => Q15 m 0) (Q58 0)
    (Q47 hB) n

lemma Q37 (hB : IsPreBrownianReal B P) (n : ℕ)
    {y : ℝ} (hy : 0 ≤ y) :
    Q1 B P n y ≤ (18 / Q4) * (1 + y) / Real.sqrt ((n : ℝ) + 1) := by
  let r := ⌈y⌉₊ + 1
  let m := r ^ 2
  have hr : 0 < r := by omega
  have hm : 0 < m := by unfold m; positivity
  have hyr : y ≤ r := by
    have h := Nat.le_ceil y
    push_cast [r]
    linarith
  have hry : (r : ℝ) ≤ y + 2 := by
    have h := Nat.ceil_lt_add_one hy
    push_cast [r]
    linarith
  let u := Real.sqrt ((n : ℝ) + 1)
  let v := Real.sqrt ((m : ℝ) + 1)
  have hu : 0 < u := Real.sqrt_pos.2 (by positivity)
  have hv : 0 < v := Real.sqrt_pos.2 (by positivity)
  have hvs : v ≤ 3 * (1 + y) := by
    have hvr : v ≤ (r : ℝ) + 1 := by
      change Real.sqrt ((m : ℝ) + 1) ≤ (r : ℝ) + 1
      rw [Real.sqrt_le_iff]
      constructor
      · positivity
      · push_cast [m]
        nlinarith [Nat.cast_nonneg (α := ℝ) r]
    linarith
  have hsqrt : u ≤ Real.sqrt (((m + n : ℕ) : ℝ) + 1) := by
    refine Real.sqrt_le_sqrt ?_
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hs : Q1 B P m 0 *
      (P.real {ω | y ≤ B (m : ℝ≥0) ω}) * Q1 B P n y ≤
      Q1 B P (m + n) 0 := by
    simpa only [Q1, measureReal_def, ENNReal.toReal_mul] using
      ENNReal.toReal_mono (measure_ne_top P _) (Q148 hB hm n y)
  have hlow := mul_le_mul (Q95 hB m)
    (Q99 hB hr hyr) Q27.le
    (Q15 (P := P) (B := B) m 0)
  have hnlo : 0 ≤ Q1 B P n y := Q15 n y
  have hupper : Q1 B P (m + n) 0 ≤ u⁻¹ :=
    (Q94 hB _).trans (inv_anti₀ hu hsqrt)
  have hfrac : ((6 * v)⁻¹ * Q4) * Q1 B P n y ≤ u⁻¹ :=
    ((mul_le_mul_of_nonneg_right hlow hnlo).trans hs).trans hupper
  have hc := Q27
  have hmul := mul_le_mul_of_nonneg_right hfrac (by positivity : 0 ≤ 6 * v * u)
  have hSimpl :
      ((6 * v)⁻¹ * Q4 * Q1 B P n y) * (6 * v * u) =
      Q1 B P n y * (Q4 * u) := by
    field_simp
    <;> ring
  have hSimpl' : u⁻¹ * (6 * v * u) = 6 * v := by field_simp
  rw [hSimpl, hSimpl'] at hmul
  change Q1 B P n y ≤ (18 / Q4) * (1 + y) / u
  apply (le_div_iff₀ hu).2
  apply (mul_le_mul_iff_left₀ hc).1
  have hfinal : (18 / Q4 * (1 + y)) * Q4 = 18 * (1 + y) := by
    field_simp
  rw [hfinal]
  calc
    _ ≤ 6 * v := by linarith only [hmul]
    _ ≤ _ := by linarith only [hvs]

end N0

namespace N0

open MeasureTheory ProbabilityTheory Set Real
open scoped NNReal ENNReal

lemma Q180 {v : ℝ≥0} (hv : v ≠ 0) (x : ℝ) :
    gaussianPDFReal 0 v x ≤ (Real.sqrt (v : ℝ))⁻¹ := by
  have hvR : (0 : ℝ) < v := by exact_mod_cast (pos_iff_ne_zero.mpr hv)
  have hπ : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
  have harg : (v : ℝ) ≤ 2 * Real.pi * v := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hπ hvR.le
  have hroot := Real.sqrt_le_sqrt harg
  have hrootPos := Real.sqrt_pos.2 hvR
  have hExp : Real.exp (-((x - 0) ^ 2) / (2 * (v : ℝ))) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)
  unfold gaussianPDFReal
  calc
    _ ≤ (Real.sqrt (2 * Real.pi * v))⁻¹ * 1 :=
      mul_le_mul_of_nonneg_left hExp (by positivity)
    _ ≤ _ := by
      rw [mul_one]
      exact inv_anti₀ hrootPos hroot

/-- No interval of length one contains more Gaussian mass than its maximal density bound. -/
lemma Q77 {v : ℝ≥0} (hv : v ≠ 0) (c : ℝ) :
    (gaussianReal 0 v).real (Icc c (c + 1)) ≤ (Real.sqrt (v : ℝ))⁻¹ := by
  let I := Icc c (c + 1)
  letI : IsFiniteMeasure (volume.restrict I) := ⟨by
    simpa [I] using (isCompact_Icc.measure_lt_top (μ := (volume : Measure ℝ)))⟩
  have hInt : Integrable (gaussianPDFReal 0 v) (volume.restrict I) :=
    (integrable_gaussianPDFReal _ _).restrict
  have hNonneg : 0 ≤ ∫ x in I, gaussianPDFReal 0 v x :=
    integral_nonneg fun x => gaussianPDFReal_nonneg 0 v x
  change ((gaussianReal 0 v) I).toReal ≤ _
  rw [gaussianReal_apply_eq_integral _ hv I, ENNReal.toReal_ofReal hNonneg]
  calc
    _ ≤ ∫ x in I, (Real.sqrt (v : ℝ))⁻¹ :=
      integral_mono hInt (integrable_const _) (Q180 hv)
    _ = _ := by
      rw [setIntegral_const]
      change (volume (Icc c (c + 1))).toReal • (Real.sqrt (v : ℝ))⁻¹ = _
      rw [Real.volume_Icc, show c + 1 - c = 1 by ring]
      simp

lemma Q55 {v : ℝ≥0} (hv : v ≠ 0) (c : ℝ) :
    gaussianReal 0 v (Icc c (c + 1)) ≤ ENNReal.ofReal (Real.sqrt (v : ℝ))⁻¹ := by
  apply (ENNReal.toReal_le_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).1
  rw [ENNReal.toReal_ofReal (by positivity)]
  exact Q77 hv c

end N0
namespace N0

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

variable {U V : Type*} [MeasurableSpace U] [MeasurableSpace V]

lemma Q86 (μ : Measure U) (ν : Measure V) [SFinite ν]
    {A : Set U} (hA : MeasurableSet A) {S : Set (U × V)} (hS : MeasurableSet S) (c : ℝ≥0∞)
    (h : ∀ u, ν (Prod.mk u ⁻¹' S) ≤ A.indicator (fun _ => c) u) :
    (μ.prod ν) S ≤ c * μ A := by
  rw [Measure.prod_apply hS]
  refine (lintegral_mono h).trans_eq ?_
  rw [lintegral_indicator hA, lintegral_const, Measure.restrict_apply_univ]

def Q41 (A : Set U) (C : Set V) (f : U → ℝ) (g : V → ℝ) (y : ℝ) :
    Set (V × (U × ℝ)) :=
  {z | z.1 ∈ C ∧ z.2.1 ∈ A ∧ z.2.2 ∈ Icc (y - f z.2.1 - g z.1) (y - f z.2.1 - g z.1 + 1)}

lemma Q124 {A : Set U} {C : Set V} (hA : MeasurableSet A) (hC : MeasurableSet C)
    {f : U → ℝ} {g : V → ℝ} (hf : Measurable f) (hg : Measurable g) (y : ℝ) :
    MeasurableSet (Q41 A C f g y) := by
  have hμ : Measurable (fun z : V × (U × ℝ) => y - f z.2.1 - g z.1) :=
    (measurable_const.sub (hf.comp (measurable_fst.comp measurable_snd))).sub
      (hg.comp measurable_fst)
  exact (measurable_fst hC).inter (((measurable_fst.comp measurable_snd) hA).inter
    ((measurableSet_le hμ (measurable_snd.comp measurable_snd)).inter
      (measurableSet_le (measurable_snd.comp measurable_snd) (hμ.add measurable_const))))

lemma Q181 (μ : Measure U) [IsProbabilityMeasure μ] (ν : Measure V)
    (v : ℝ≥0) (hv : v ≠ 0) {A : Set U} {C : Set V} (hA : MeasurableSet A) (hC : MeasurableSet C)
    {f : U → ℝ} {g : V → ℝ} (hf : Measurable f) (hg : Measurable g) (y : ℝ) :
    (ν.prod (μ.prod (gaussianReal 0 v))) (Q41 A C f g y) ≤
      ENNReal.ofReal (Real.sqrt (v : ℝ))⁻¹ * μ A * ν C := by
  let δ := ENNReal.ofReal (Real.sqrt (v : ℝ))⁻¹
  apply Q86 _ _ hC (Q124 hA hC hf hg y) (δ * μ A)
  intro z
  by_cases hz : z ∈ C
  · simp only [indicator_of_mem hz]
    have hsection : Prod.mk z ⁻¹' Q41 A C f g y =
        {p : U × ℝ | p.1 ∈ A ∧ p.2 ∈ Icc (y - f p.1 - g z) (y - f p.1 - g z + 1)} := by
      ext p
      simp [Q41, hz]
    rw [hsection]
    have hwindow : MeasurableSet {p : U × ℝ | p.1 ∈ A ∧
        p.2 ∈ Icc (y - f p.1 - g z) (y - f p.1 - g z + 1)} := by
      have hleft : Measurable (fun p : U × ℝ => y - f p.1 - g z) :=
        (measurable_const.sub (hf.comp measurable_fst)).sub measurable_const
      exact (measurable_fst hA).inter ((measurableSet_le hleft measurable_snd).inter
        (measurableSet_le measurable_snd (hleft.add measurable_const)))
    apply Q86 _ _ hA hwindow δ
    intro u
    by_cases hu : u ∈ A
    · have hslice : Prod.mk u ⁻¹' {p : U × ℝ | p.1 ∈ A ∧ p.2 ∈
            Icc (y - f p.1 - g z) (y - f p.1 - g z + 1)} =
          Icc (y - f u - g z) (y - f u - g z + 1) := by ext x; simp [hu]
      rw [indicator_of_mem hu, hslice]
      exact Q55 hv _
    · simp [hu]
  · simp [Q41, hz]

end N0
namespace N0

open MeasureTheory ProbabilityTheory Set Real
open scoped NNReal ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ}

def Q8 (B : ℝ≥0 → Ω → ℝ) (n : ℕ) (barrier y : ℝ) : Set Ω :=
  survives B n barrier ∩ {ω | B (n : ℝ≥0) ω ∈ Icc (y - barrier) (y - barrier + 1)}

lemma Q78 {i n : ℕ} (hi : i ≤ n) :
    ((n - i : ℕ) : ℝ≥0) = (n : ℝ≥0) - i := by
  apply NNReal.eq
  rw [NNReal.coe_sub (by exact_mod_cast hi)]
  simpa only [NNReal.coe_natCast] using (Nat.cast_sub (R := ℝ) hi)

lemma Q100 (hB : IsPreBrownianReal B P) (r m : ℕ) (hm : 0 < m)
    (barrier y : ℝ) :
    P.real (Q8 B (r + m + r) barrier y) ≤
      (Real.sqrt (m : ℝ))⁻¹ * Q1 B P r barrier * Q1 B P r (y + 1) := by
  let t₀ : ℝ≥0 := r
  let t₁ : ℝ≥0 := t₀ + (m : ℝ≥0)
  let t₂ : ℝ≥0 := t₁ + t₀
  have ht₁ : t₀ ≤ t₁ := by simp [t₁]
  have ht₂ : (↑(r + m + r) : ℝ≥0) = t₂ := by simp [t₂, t₁, t₀, Nat.cast_add]
  let U (ω : Ω) (j : Fin (r + 1)) := B (j.val : ℝ≥0) ω
  let X (ω : Ω) := B t₁ ω - B t₀ ω
  let Cstep := Q11 B t₁
  let Vproc := Q12 Cstep t₀
  let V (ω : Ω) (j : Fin (r + 1)) := Vproc (j.val : ℝ≥0) ω
  have hVproc : IsPreBrownianReal Vproc P := Q22 (hB.shift t₁) t₀
  have hU : AEMeasurable U P := aemeasurable_pi_lambda _ (fun _ => hB.aemeasurable _)
  have hX : AEMeasurable X P := (hB.aemeasurable t₁).sub (hB.aemeasurable t₀)
  have hV : AEMeasurable V P := aemeasurable_pi_lambda _ (fun _ => hVproc.aemeasurable _)
  let Ufirst (f : Set.Iic t₀ → ℝ) (j : Fin (r + 1)) := f (Q97 j)
  have hUfirst : Measurable Ufirst := measurable_pi_lambda _ (fun _ => measurable_pi_apply _)
  have hUX : IndepFun U X P :=
    (hB.indepFun_shift t₀).symm.comp hUfirst (measurable_pi_apply (m : ℝ≥0))
  let i₀ : Set.Iic t₁ := ⟨t₀, mem_Iic.mpr ht₁⟩
  let i₁ : Set.Iic t₁ := ⟨t₁, mem_Iic.mpr le_rfl⟩
  let before (j : Fin (r + 1)) : Set.Iic t₁ :=
    ⟨(j.val : ℝ≥0), mem_Iic.mpr (le_trans (by
      change (j.val : ℝ≥0) ≤ (r : ℝ≥0)
      exact_mod_cast (show j.val ≤ r by omega)) ht₁)⟩
  let beforePair (f : Set.Iic t₁ → ℝ) := ((fun j => f (before j)), f i₁ - f i₀)
  have hbefore : Measurable beforePair :=
    (measurable_pi_lambda _ (fun _ => measurable_pi_apply _)).prodMk
      ((measurable_pi_apply i₁).sub (measurable_pi_apply i₀))
  let endReversal (f : ℝ≥0 → ℝ) (j : Fin (r + 1)) :=
    f (max t₀ (j.val : ℝ≥0)) - f (t₀ - (j.val : ℝ≥0))
  have hend : Measurable endReversal :=
    measurable_pi_lambda _ (fun _ => (measurable_pi_apply _).sub (measurable_pi_apply _))
  have hVUX : IndepFun V (fun ω => (U ω, X ω)) P :=
    (hB.indepFun_shift t₁).comp hend hbefore
  have hvar : nndist (t₁ : ℝ) (t₀ : ℝ) = (m : ℝ≥0) := by
    apply NNReal.eq
    change dist (t₁ : ℝ) (t₀ : ℝ) = (m : ℝ)
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast ht₁))]
    simp [t₁]
  have hXlaw : HasLaw X (gaussianReal 0 (m : ℝ≥0)) P := by
    rw [← hvar]
    exact hB.hasLaw_sub t₁ t₀
  let A : Set (Fin (r + 1) → ℝ) := {u | ∀ j, -barrier ≤ u j}
  let C : Set (Fin (r + 1) → ℝ) := {v | ∀ j, v j ≤ y + 1}
  have hA : MeasurableSet A := by
    rw [show A = ⋂ j : Fin (r + 1), {u : Fin (r + 1) → ℝ | -barrier ≤ u j} by ext u; simp [A]]
    exact MeasurableSet.iInter fun j => measurableSet_le measurable_const (measurable_pi_apply j)
  have hC : MeasurableSet C := by
    rw [show C = ⋂ j : Fin (r + 1), {v : Fin (r + 1) → ℝ | v j ≤ y + 1} by ext v; simp [C]]
    exact MeasurableSet.iInter fun j => measurableSet_le (measurable_pi_apply j) measurable_const
  let f (u : Fin (r + 1) → ℝ) := u (Fin.last r)
  let g (v : Fin (r + 1) → ℝ) := v (Fin.last r)
  have hf : Measurable f := measurable_pi_apply _
  have hg : Measurable g := measurable_pi_apply _
  have hApre : U ⁻¹' A = survives B r barrier := by rfl
  have hCpre : V ⁻¹' C = survives (-Vproc) r (y + 1) := by ext ω; simp [V, C, survives]
  have hCprob : (P.map V) C = P (survives B r (y + 1)) := by
    rw [Measure.map_apply_of_aemeasurable hV hC, hCpre, Q68 hVproc.neg hB]
  have hAprob : (P.map U) A = P (survives B r barrier) := by
    rw [Measure.map_apply_of_aemeasurable hU hA, hApre]
  have hJoin : P.map (fun ω => (V ω, (U ω, X ω))) = (P.map V).prod ((P.map U).prod (gaussianReal 0 (m : ℝ≥0))) := by
    rw [hVUX.map_prod_eq_prod_map_map hV (hU.prodMk hX),
      hUX.map_prod_eq_prod_map_map hU hX, hXlaw.map_eq]
  have hEndpoint (ω : Ω) : f (U ω) + X ω + g (V ω) = B t₂ ω := by
    simp [f, U, X, g, V, Vproc, Q12, Cstep, Q11, t₂, t₀]
  have hSubset : Q8 B (r + m + r) barrier y ⊆
      (fun ω => (V ω, (U ω, X ω))) ⁻¹' Q41 A C f g (y - barrier) := by
    intro ω hω
    have hS := hω.1
    have hI : B t₂ ω ∈ Icc (y - barrier) (y - barrier + 1) := by rw [← ht₂]; exact hω.2
    change (∀ j : Fin (r + 1), V ω j ≤ y + 1) ∧
      (∀ j : Fin (r + 1), -barrier ≤ U ω j) ∧
      X ω ∈ Icc (y - barrier - f (U ω) - g (V ω)) (y - barrier - f (U ω) - g (V ω) + 1)
    refine ⟨?_, ?_, ⟨?_, ?_⟩⟩
    · intro j
      have hj : (j.val : ℝ≥0) ≤ t₀ := by
        change (j.val : ℝ≥0) ≤ (r : ℝ≥0)
        exact_mod_cast (show j.val ≤ r by omega)
      let k : Fin (r + m + r + 1) := ⟨r + m + r - j.val, by omega⟩
      have hk : (k.val : ℝ≥0) = t₁ + (t₀ - (j.val : ℝ≥0)) := by
        change ((r + m + r - j.val : ℕ) : ℝ≥0) = _
        rw [Q78 (by omega), ht₂]
        dsimp [t₂]
        rw [add_tsub_assoc_of_le hj]
      have hv : V ω j = B t₂ ω - B (k.val : ℝ≥0) ω := by
        unfold V Vproc Q12 Cstep Q11
        rw [max_eq_left hj, ← hk]
        dsimp [t₂]
        ring
      have hpos : -barrier ≤ B (k.val : ℝ≥0) ω := hS k
      rw [hv]
      linarith [hI.2]
    · intro j
      exact hS ⟨j.val, by omega⟩
    · have h := hEndpoint ω
      change y - barrier - f (U ω) - g (V ω) ≤ X ω
      linarith [hI.1]
    · have h := hEndpoint ω
      change X ω ≤ y - barrier - f (U ω) - g (V ω) + 1
      linarith [hI.2]
  have hBound : P (Q8 B (r + m + r) barrier y) ≤
      ENNReal.ofReal (Real.sqrt (m : ℝ))⁻¹ * P (survives B r barrier) * P (survives B r (y + 1)) := by
    have hMeas := Q124 hA hC hf hg (y - barrier)
    letI : IsProbabilityMeasure (P.map U) := Measure.isProbabilityMeasure_map hU
    calc
      _ ≤ P ((fun ω => (V ω, (U ω, X ω))) ⁻¹' Q41 A C f g (y - barrier)) := measure_mono hSubset
      _ = ((P.map V).prod ((P.map U).prod (gaussianReal 0 (m : ℝ≥0)))) (Q41 A C f g (y - barrier)) := by
        rw [← Measure.map_apply_of_aemeasurable (hV.prodMk (hU.prodMk hX)) hMeas, hJoin]
      _ ≤ _ := by
        have h := Q181 (P.map U) (P.map V) (m : ℝ≥0) (by exact_mod_cast hm.ne')
          hA hC hf hg (y - barrier)
        simpa only [hAprob, hCprob, NNReal.coe_natCast] using h
  have htop : ENNReal.ofReal (Real.sqrt (m : ℝ))⁻¹ *
      P (survives B r barrier) * P (survives B r (y + 1)) ≠ ∞ := by
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top P _))
      (measure_ne_top P _)
  simpa only [measureReal_def, Q1, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity : 0 ≤ (Real.sqrt (m : ℝ))⁻¹)] using
      ENNReal.toReal_mono htop hBound

lemma Q114 {v u : ℝ} (hv : 0 < v) (hu : 0 < u) (h : u ≤ 2 * v) :
    v⁻¹ ≤ 2 / u := by
  rw [← one_div, div_le_div_iff₀ hv hu, one_mul]
  exact h

lemma Q83 (hB : IsPreBrownianReal B P) {n : ℕ} (hn : 1 ≤ n)
    {barrier y : ℝ} (hb : 0 ≤ barrier) (hy : 0 ≤ y) :
    P.real (Q8 B n barrier y) ≤
      (5184 / Q4 ^ 2) * (1 + barrier) * (1 + y) /
      (Real.sqrt ((n : ℝ) + 1)) ^ 3 := by
  let r := n / 3
  let m := n - r - r
  have hm : 0 < m := by unfold m r; omega
  have hdecomp : r + m + r = n := by unfold m r; omega
  have hrr : n + 1 ≤ 4 * (r + 1) := by unfold r; omega
  have hmm : n + 1 ≤ 4 * m := by unfold m r; omega
  let u := Real.sqrt ((n : ℝ) + 1)
  let v := Real.sqrt ((r : ℝ) + 1)
  let w := Real.sqrt (m : ℝ)
  let c := Q4
  have hc : 0 < c := Q27
  have hu : 0 < u := by unfold u; positivity
  have hv : 0 < v := by unfold v; positivity
  have hw : 0 < w := by unfold w; exact Real.sqrt_pos.2 (by exact_mod_cast hm)
  have huv : u ≤ 2 * v := by
    dsimp [u, v]
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt (by positivity), show (2 : ℝ) ^ 2 = 4 by norm_num]
    exact_mod_cast hrr
  have huw : u ≤ 2 * w := by
    dsimp [u, w]
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt (by positivity), show (2 : ℝ) ^ 2 = 4 by norm_num]
    exact_mod_cast hmm
  have hinvV := Q114 hv hu huv
  have hinvW := Q114 hw hu huw
  have hA : Q1 B P r barrier ≤ (18 / c) * (1 + barrier) * (2 / u) := by
    calc
      _ ≤ (18 / c) * (1 + barrier) / v := Q37 hB r hb
      _ ≤ _ := by
        rw [div_eq_mul_inv ((18 / c) * (1 + barrier)) v]
        exact mul_le_mul_of_nonneg_left hinvV (by positivity)
  have hB' : Q1 B P r (y + 1) ≤ (36 / c) * (1 + y) * (2 / u) := by
    have h := Q37 hB r (show 0 ≤ y + 1 by linarith)
    change Q1 B P r (y + 1) ≤ _ at h
    calc
      _ ≤ (18 / c) * (1 + (y + 1)) / v := h
      _ ≤ (36 / c) * (1 + y) * (2 / u) := by
        rw [div_eq_mul_inv ((18 / c) * (1 + (y + 1))) v]
        have hy' : (18 / c) * (1 + (y + 1)) ≤ (36 / c) * (1 + y) := by
          apply (mul_le_mul_iff_left₀ hc).1
          have e₁ : 18 / c * (1 + (y + 1)) * c = 18 * (1 + (y + 1)) := by field_simp
          have e₂ : 36 / c * (1 + y) * c = 36 * (1 + y) := by field_simp
          rw [e₁, e₂]
          linarith
        exact mul_le_mul hy' hinvV (by positivity) (by positivity)
  have hAA : 0 ≤ Q1 B P r barrier := Q15 r barrier
  have hBB : 0 ≤ Q1 B P r (y + 1) := Q15 r (y + 1)
  calc
    P.real (Q8 B n barrier y) ≤ w⁻¹ * Q1 B P r barrier *
        Q1 B P r (y + 1) := by
      rw [← hdecomp]
      exact Q100 hB r m hm barrier y
    _ ≤ (2 / u) * ((18 / c) * (1 + barrier) * (2 / u)) * ((36 / c) * (1 + y) * (2 / u)) :=
      mul_le_mul (mul_le_mul hinvW hA hAA (by positivity)) hB' hBB (by positivity)
    _ = _ := by
      change (2 / u) * ((18 / c) * (1 + barrier) * (2 / u)) *
        ((36 / c) * (1 + y) * (2 / u)) = (5184 / c ^ 2) * (1 + barrier) * (1 + y) / u ^ 3
      field_simp
      <;> ring

end N0

namespace N0

open MeasureTheory ProbabilityTheory Set Real
open scoped NNReal ENNReal

noncomputable def Q9 (δ : ℝ) (v : ℝ≥0) (x : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (δ * x - δ ^ 2 * (v : ℝ) / 2))

lemma Q32 (δ : ℝ) (v : ℝ≥0) : Measurable (Q9 δ v) := by
  unfold Q9
  fun_prop

lemma Q163 (δ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (x : ℝ) :
    gaussianPDF (δ * (v : ℝ)) v x = gaussianPDF 0 v x * Q9 δ v x := by
  have hvR : (v : ℝ) ≠ 0 := by exact_mod_cast hv
  simp only [gaussianPDF, Q9]
  rw [← ENNReal.ofReal_mul (gaussianPDFReal_nonneg 0 v x)]
  congr 1
  unfold gaussianPDFReal
  have h : -(x - δ * (v : ℝ)) ^ 2 / (2 * (v : ℝ)) =
      -(x - 0) ^ 2 / (2 * (v : ℝ)) + (δ * x - δ ^ 2 * (v : ℝ) / 2) := by
    field_simp
    <;> ring
  rw [h, Real.exp_add]
  ring

/-- Shifting a Gaussian of variance v by δv multiplies its likelihood by exp(δx−δ²v/2). -/
lemma Q29 (δ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    gaussianReal (δ * (v : ℝ)) v = (gaussianReal 0 v).withDensity (Q9 δ v) := by
  ext s hs
  rw [gaussianReal_apply _ hv s, withDensity_apply _ hs, gaussianReal_of_var_ne_zero 0 hv,
    setLIntegral_withDensity_eq_setLIntegral_mul volume (measurable_gaussianPDF _ _)
      (Q32 δ v) hs]
  exact lintegral_congr (Q163 δ hv)

lemma Q56 {d a : ℝ} (hd : 0 ≤ d)
    {v : ℝ≥0} (hv : v ≠ 0) {s : Set ℝ} (hs : MeasurableSet s) (ha : s ⊆ Ici a) :
    gaussianReal (-d * (v : ℝ)) v s ≤ Q9 (-d) v a * gaussianReal 0 v s := by
  rw [Q29 (-d) hv, withDensity_apply _ hs,
    ← Measure.restrict_apply_univ (s := s), ← lintegral_const]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem hs] with x hx
  have hax : a ≤ x := ha hx
  unfold Q9
  apply ENNReal.ofReal_le_ofReal
  apply Real.exp_le_exp.mpr
  linarith [mul_le_mul_of_nonneg_left hax hd]

lemma Q57 {d b : ℝ} (hd : 0 ≤ d)
    {v : ℝ≥0} (hv : v ≠ 0) {s : Set ℝ} (hs : MeasurableSet s) (hb : s ⊆ Iic b) :
    Q9 (-d) v b * gaussianReal 0 v s ≤ gaussianReal (-d * (v : ℝ)) v s := by
  rw [Q29 (-d) hv, withDensity_apply _ hs,
    ← Measure.restrict_apply_univ (s := s), ← lintegral_const]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem hs] with x hx
  have hxb : x ≤ b := hb hx
  unfold Q9
  apply ENNReal.ofReal_le_ofReal
  apply Real.exp_le_exp.mpr
  linarith [mul_le_mul_of_nonneg_left hxb hd]

end N0
namespace N0

open MeasureTheory ProbabilityTheory Set Real
open scoped NNReal ENNReal

lemma Q65 {U : Type*} [MeasurableSpace U]
    (μ : Measure U) {A : Set (U × ℝ)} (hA : MeasurableSet A)
    {d a b : ℝ} (hd : 0 ≤ d) (hab : ∀ z ∈ A, z.2 ∈ Icc a b)
    {v : ℝ≥0} (hv : v ≠ 0) :
    Q9 (-d) v b * (μ.prod (gaussianReal 0 v)) A ≤ (μ.prod (gaussianReal (-d * (v : ℝ)) v)) A ∧
    (μ.prod (gaussianReal (-d * (v : ℝ)) v)) A ≤ Q9 (-d) v a * (μ.prod (gaussianReal 0 v)) A := by
  have hfiber (u : U) : MeasurableSet (Prod.mk u ⁻¹' A) := (measurable_const.prodMk measurable_id) hA
  have hfiberA (u : U) : Prod.mk u ⁻¹' A ⊆ Ici a := fun x hx => (hab (u, x) hx).1
  have hfiberB (u : U) : Prod.mk u ⁻¹' A ⊆ Iic b := fun x hx => (hab (u, x) hx).2
  rw [Measure.prod_apply hA, Measure.prod_apply hA, ← lintegral_const_mul' _ _ (by simp [Q9]),
    ← lintegral_const_mul' _ _ (by simp [Q9])]
  exact ⟨lintegral_mono fun u => Q57 hd hv (hfiber u) (hfiberB u),
    lintegral_mono fun u => Q56 hd hv (hfiber u) (hfiberA u)⟩

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ}

def Q0 (B : ℝ≥0 → Ω → ℝ) (d : ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  B t ω - d * (t : ℝ)

lemma Q101 (hB : IsPreBrownianReal B P) {n : ℕ} (hn : 0 < n)
    {d : ℝ} (hd : 0 ≤ d) (barrier y : ℝ) :
    Q9 (-d) n (y - barrier + 1) * P (Q8 B n barrier y) ≤
      P (Q8 (Q0 B d) n barrier y) ∧
    P (Q8 (Q0 B d) n barrier y) ≤
      Q9 (-d) n (y - barrier) * P (Q8 B n barrier y) := by
  let V (ω : Ω) (j : Fin (n + 1)) := Q64 B j ω
  let X := B (n : ℝ≥0)
  let Xd (ω : Ω) := X ω - d * (n : ℝ)
  let A : Set ((Fin (n + 1) → ℝ) × ℝ) :=
    {z | (∀ j : Fin (n + 1), -barrier ≤ z.1 j + Q20 j * z.2) ∧
      z.2 ∈ Icc (y - barrier) (y - barrier + 1)}
  have hV : AEMeasurable V P := aemeasurable_pi_lambda _ (Q50 hB)
  have hX : AEMeasurable X P := hB.aemeasurable _
  have hXd : AEMeasurable Xd P := hX.sub aemeasurable_const
  have hMeas : MeasurableSet A := by
    rw [show A = (⋂ j : Fin (n + 1), {z : (Fin (n + 1) → ℝ) × ℝ |
        -barrier ≤ z.1 j + Q20 j * z.2}) ∩
        {z : (Fin (n + 1) → ℝ) × ℝ | z.2 ∈ Icc (y - barrier) (y - barrier + 1)} by ext z; simp [A]]
    refine (MeasurableSet.iInter fun j => measurableSet_le measurable_const
      (((measurable_pi_apply j).comp measurable_fst).add (measurable_const.mul measurable_snd))).inter ?_
    exact measurable_snd measurableSet_Icc
  have hIndep := Q59 hB hn
  change IndepFun V X P at hIndep
  have hIndepD : IndepFun V Xd P :=
    hIndep.comp measurable_id (measurable_id.sub_const (d * (n : ℝ)))
  have hXlaw : HasLaw X (gaussianReal 0 n) P := hB.hasLaw_eval _
  have hXdlaw : HasLaw Xd (gaussianReal (-d * (n : ℝ)) n) P := by
    convert gaussianReal_add_const hXlaw (-(d * (n : ℝ))) using 1 <;> simp [Xd, sub_eq_add_neg]
  have hMap : (P.map (fun ω => (V ω, X ω))) = (P.map V).prod (gaussianReal 0 n) := by
    rw [hIndep.map_prod_eq_prod_map_map hV hX, hXlaw.map_eq]
  have hMapD : (P.map (fun ω => (V ω, Xd ω))) = (P.map V).prod (gaussianReal (-d * (n : ℝ)) n) := by
    rw [hIndepD.map_prod_eq_prod_map_map hV hXd, hXdlaw.map_eq]
  have hPre : (fun ω => (V ω, X ω)) ⁻¹' A = Q8 B n barrier y := by
    ext ω
    simp [A, V, X, Q64, Q8, survives]
  have hCancel (j : Fin (n + 1)) (ω : Ω) :
      V ω j + Q20 j * Xd ω = Q0 B d (j.val : ℝ≥0) ω := by
    have hne : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    simp only [V, Q64, Q20, Xd, X, Q0, NNReal.coe_natCast]
    field_simp
    <;> ring
  have hPreD : (fun ω => (V ω, Xd ω)) ⁻¹' A = Q8 (Q0 B d) n barrier y := by
    ext ω
    change ((∀ j : Fin (n + 1), -barrier ≤ V ω j + Q20 j * Xd ω) ∧
      Xd ω ∈ Icc (y - barrier) (y - barrier + 1)) ↔ _
    simp_rw [hCancel]
    rfl
  have hMain : (P.map V).prod (gaussianReal 0 n) A = P (Q8 B n barrier y) := by
    rw [← hMap, Measure.map_apply_of_aemeasurable (hV.prodMk hX) hMeas, hPre]
  have hDrift : (P.map V).prod (gaussianReal (-d * (n : ℝ)) n) A =
      P (Q8 (Q0 B d) n barrier y) := by
    rw [← hMapD, Measure.map_apply_of_aemeasurable (hV.prodMk hXd) hMeas, hPreD]
  have hWindow (z : (Fin (n + 1) → ℝ) × ℝ) (hz : z ∈ A) :
      z.2 ∈ Icc (y - barrier) (y - barrier + 1) := hz.2
  have hcoe : ((n : ℝ≥0) : ℝ) = (n : ℝ) := NNReal.coe_natCast n
  have hb := Q65 (P.map V) hMeas hd hWindow
    (v := (n : ℝ≥0)) (by exact_mod_cast hn.ne')
  simpa only [hcoe, hMain, hDrift] using hb

end N0
namespace N0

open MeasureTheory ProbabilityTheory Set Real
open scoped NNReal ENNReal

noncomputable def Q5 (d : ℝ) (k : ℕ) : ℝ :=
  (1 + (k : ℝ)) * Real.exp (-d * (k : ℝ))

lemma Q25 (d : ℝ) (k : ℕ) : 0 ≤ Q5 d k := by
  unfold Q5
  positivity

lemma Q19 {d : ℝ} (hd : 0 < d) : Summable (Q5 d) := by
  let r := Real.exp (-d)
  have hr : ‖r‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _), Real.exp_lt_one_iff]
    linarith
  have hs := (summable_geometric_of_norm_lt_one hr).add
    (summable_pow_mul_geometric_of_norm_lt_one 1 hr)
  apply hs.congr
  intro k
  have h : Real.exp (-d * (k : ℝ)) = r ^ k := by
    rw [mul_comm, Real.exp_nat_mul]
  simp only [Q5, h, pow_one, add_mul, one_mul]

noncomputable def Q6 (d : ℝ) : ℝ :=
  (5184 / Q4 ^ 2) * (∑' k, Q5 d k)

lemma Q23 {d : ℝ} (hd : 0 < d) : 0 < Q6 d := by
  have htsum : 0 < ∑' k, Q5 d k := by
    have h := (Q19 hd).le_tsum 0 (fun k _ => Q25 d k)
    simpa [Q5] using (show 0 < Q5 d 0 by simp [Q5]).trans_le h
  have hc := Q27
  unfold Q6
  positivity

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ}

lemma Q87 (hB : IsPreBrownianReal B P) {n : ℕ} (hn : 1 ≤ n) {d : ℝ}
    (hd : 0 < d) {barrier : ℝ} (hb : 0 ≤ barrier) :
    Q1 (Q0 B d) P n barrier ≤
      Q6 d * (1 + barrier) * Real.exp (d * barrier - d ^ 2 * (n : ℝ) / 2) /
        (Real.sqrt ((n : ℝ) + 1)) ^ 3 := by
  let U := (5184 / Q4 ^ 2) * (1 + barrier) *
    Real.exp (d * barrier - d ^ 2 * (n : ℝ) / 2) / (Real.sqrt ((n : ℝ) + 1)) ^ 3
  let E (k : ℕ) := Q8 (Q0 B d) n barrier k
  have hU : 0 ≤ U := by unfold U; positivity
  have hCover : survives (Q0 B d) n barrier ⊆ ⋃ k : ℕ, E k := by
    intro ω hω
    let z := Q0 B d (n : ℝ≥0) ω + barrier
    have ha : -barrier ≤ Q0 B d (n : ℝ≥0) ω := hω (Fin.last n)
    have hz : 0 ≤ z := by unfold z; linarith
    let k := ⌊z⌋₊
    refine mem_iUnion.mpr ⟨k, hω, ?_⟩
    have hlo : (k : ℝ) ≤ z := Nat.floor_le hz
    have hhi : z < (k : ℝ) + 1 := Nat.lt_floor_add_one z
    exact ⟨by dsimp [z] at hlo; linarith, by dsimp [z] at hhi; linarith⟩
  have hEach (k : ℕ) : P (E k) ≤ ENNReal.ofReal (U * Q5 d k) := by
    have hcenter := Q83 hB hn hb (Nat.cast_nonneg (α := ℝ) k)
    let L := (5184 / Q4 ^ 2) * (1 + barrier) * (1 + (k : ℝ)) /
      (Real.sqrt ((n : ℝ) + 1)) ^ 3
    have hL : 0 ≤ L := by unfold L; positivity
    have hM : P (Q8 B n barrier k) ≤ ENNReal.ofReal L := by
      apply (ENNReal.toReal_le_toReal (measure_ne_top P _) ENNReal.ofReal_ne_top).1
      rw [ENNReal.toReal_ofReal hL]
      exact hcenter
    calc
      P (E k) ≤ Q9 (-d) n ((k : ℝ) - barrier) * P (Q8 B n barrier k) :=
        (Q101 hB (by omega) hd.le barrier k).2
      _ ≤ Q9 (-d) n ((k : ℝ) - barrier) * ENNReal.ofReal L := by gcongr
      _ = ENNReal.ofReal (U * Q5 d k) := by
        unfold Q9 U L Q5
        rw [← ENNReal.ofReal_mul (Real.exp_nonneg _)]
        congr 1
        rw [show -d * ((k : ℝ) - barrier) - (-d) ^ 2 * ((n : ℝ≥0) : ℝ) / 2 =
          (d * barrier - d ^ 2 * (n : ℝ) / 2) + -d * (k : ℝ) by
            simp only [NNReal.coe_natCast]; ring,
          Real.exp_add]
        ring
  have hs : Summable (fun k => U * Q5 d k) := (Q19 hd).mul_left U
  have hSum :
      P (survives (Q0 B d) n barrier) ≤ ENNReal.ofReal (U * (∑' k, Q5 d k)) := by
    calc
      _ ≤ P (⋃ k : ℕ, E k) := measure_mono hCover
      _ ≤ ∑' k, P (E k) := measure_iUnion_le _
      _ ≤ ∑' k, ENNReal.ofReal (U * Q5 d k) := ENNReal.tsum_le_tsum hEach
      _ = _ := by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => mul_nonneg hU (Q25 d k)) hs,
          (Q19 hd).tsum_mul_left]
  have hf : 0 ≤ U * (∑' k, Q5 d k) :=
    mul_nonneg hU (tsum_nonneg (Q25 d))
  have hReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hSum
  rw [ENNReal.toReal_ofReal hf] at hReal
  refine hReal.trans_eq ?_
  unfold U Q6
  ring

def Q45 (B : ℝ≥0 → Ω → ℝ) (d : ℝ) (n : ℕ) : Set Ω :=
  {ω | ∀ j : Fin (n + 1),
    Q0 B d (j.val : ℝ≥0) ω ≤ Q0 B d (n : ℝ≥0) ω}

lemma Q17 (B : ℝ≥0 → Ω → ℝ) (d : ℝ)
    {t n : ℝ≥0} (ht : t ≤ n) (ω : Ω) :
    Q0 (Q12 B n) d t ω =
      Q0 B d n ω - Q0 B d (n - t) ω := by
  simp only [Q0, Q12, max_eq_left ht, NNReal.coe_sub ht]
  ring

lemma Q84 (B : ℝ≥0 → Ω → ℝ) (d : ℝ) (n : ℕ) :
    Q45 B d n = survives (Q0 (Q12 B (n : ℝ≥0)) d) n 0 := by
  ext ω
  change (∀ j : Fin (n + 1),
    Q0 B d (j.val : ℝ≥0) ω ≤ Q0 B d (n : ℝ≥0) ω) ↔
    (∀ j : Fin (n + 1), -(0 : ℝ) ≤ Q0 (Q12 B (n : ℝ≥0)) d (j.val : ℝ≥0) ω)
  rw [neg_zero]
  constructor
  · intro h j
    have hj : j.val ≤ n := by omega
    have hj' : (j.val : ℝ≥0) ≤ (n : ℝ≥0) := by exact_mod_cast hj
    rw [Q17 B d hj' ω, sub_nonneg, ← Q78 hj]
    exact h ⟨n - j.val, by omega⟩
  · intro h j
    have hj : j.val ≤ n := by omega
    let i : Fin (n + 1) := ⟨n - j.val, by omega⟩
    have hi' : (i.val : ℝ≥0) ≤ (n : ℝ≥0) := by exact_mod_cast (show i.val ≤ n by omega)
    have hle := h i
    rw [Q17 B d hi' ω, sub_nonneg] at hle
    simpa only [i, Q147 hj] using hle

lemma Q157 (hB : IsPreBrownianReal B P) {n : ℕ} (hn : 1 ≤ n)
    {d : ℝ} (hd : 0 < d) :
    P.real (Q45 B d n) ≤ Q6 d * Real.exp (-(d ^ 2 * (n : ℝ) / 2)) /
      (Real.sqrt ((n : ℝ) + 1)) ^ 3 := by
  have h := Q87 (Q22 hB (n : ℝ≥0)) hn hd (barrier := 0) le_rfl
  rw [Q84]
  simpa [Q1] using h

end N0
namespace N0

open MeasureTheory ProbabilityTheory Set Real
open scoped NNReal ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ}

lemma Q51 {X : Ω → ℝ} {v : ℝ≥0}
    (hX : HasLaw X (gaussianReal 0 v) P) (δ : ℝ) :
    (∫⁻ ω, Q9 δ v (X ω) ∂P) = 1 := by
  rw [hX.lintegral_comp (Q32 δ v).aemeasurable]
  by_cases hv : v = 0
  · subst v
    rw [gaussianReal_zero_var, lintegral_dirac' _ (Q32 δ 0)]
    simp [Q9]
  · have h := congrArg (fun μ : Measure ℝ => μ univ) (Q29 δ hv)
    rwa [measure_univ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, eq_comm] at h

noncomputable def Q10 (B : ℝ≥0 → Ω → ℝ) (d : ℝ) (t : ℝ≥0) (ω : Ω) : ℝ≥0∞ :=
  Q9 (2 * d) t (B t ω)

lemma Q125 (B : ℝ≥0 → Ω → ℝ) (d : ℝ) (t : ℝ≥0) (ω : Ω) :
    Q10 B d t ω = ENNReal.ofReal (Real.exp (2 * d * Q0 B d t ω)) := by
  unfold Q10 Q9 Q0
  congr 2
  ring

lemma Q63 (hB : IsPreBrownianReal B P) (d : ℝ) (t : ℝ≥0) :
    AEMeasurable (Q10 B d t) P :=
  (Q32 (2 * d) t).comp_aemeasurable (hB.aemeasurable t)

lemma Q129 (B : ℝ≥0 → Ω → ℝ) (d : ℝ) (s r : ℝ≥0) (ω : Ω) :
    Q10 B d (s + r) ω =
      Q10 B d s ω * Q10 (Q11 B s) d r ω := by
  simp only [Q125]
  rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
  congr 2
  simp only [Q0, Q11, NNReal.coe_add]
  ring

lemma Q85 (hB : IsPreBrownianReal B P)
    (d : ℝ) (s r : ℝ≥0) {A : Set (Set.Iic s → ℝ)} (hA : MeasurableSet A)
    (hnull : NullMeasurableSet (Q3 B s ⁻¹' A) P) :
    (∫⁻ ω in (Q3 B s ⁻¹' A), Q10 B d (s + r) ω ∂P) =
      ∫⁻ ω in (Q3 B s ⁻¹' A), Q10 B d s ω ∂P := by
  let E := Q3 B s ⁻¹' A
  let f := E.indicator (Q10 B d s)
  let g := Q10 (Q11 B s) d r
  let indexS : Set.Iic s := ⟨s, mem_Iic.mpr le_rfl⟩
  let F (x : Set.Iic s → ℝ) := A.indicator (fun z => Q9 (2 * d) s (z indexS)) x
  let G (x : ℝ≥0 → ℝ) := Q9 (2 * d) r (x r)
  have hF : Measurable F := ((Q32 _ _).comp (measurable_pi_apply _)).indicator hA
  have hG : Measurable G := (Q32 _ _).comp (measurable_pi_apply _)
  have hf : f = F ∘ Q3 B s := by
    funext ω
    change E.indicator (Q10 B d s) ω =
      A.indicator (fun z => Q9 (2 * d) s (z indexS)) (Q3 B s ω)
    by_cases h : ω ∈ E
    · have h' : Q3 B s ω ∈ A := h
      rw [Set.indicator_of_mem h, Set.indicator_of_mem h']
      rfl
    · have h' : Q3 B s ω ∉ A := h
      rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h']
  have hIndep : IndepFun f g P := by
    rw [hf]
    exact (hB.indepFun_shift s).symm.comp hF hG
  have hfm : AEMeasurable f P := (Q63 hB d s).indicator₀ hnull
  have hShift : IsPreBrownianReal (Q11 B s) P := hB.shift s
  have hgm : AEMeasurable g P := Q63 hShift d r
  have hg : (∫⁻ ω, g ω ∂P) = 1 := Q51 (hShift.hasLaw_eval r) (2 * d)
  calc
    _ = ∫⁻ ω, f ω * g ω ∂P := by
      rw [← lintegral_indicator₀ hnull]
      apply lintegral_congr
      intro ω
      change E.indicator (Q10 B d (s + r)) ω = f ω * g ω
      by_cases h : ω ∈ E
      · simp only [f, Set.indicator_of_mem h, g, Q129]
      · simp only [f, Set.indicator_of_notMem h, zero_mul]
    _ = (∫⁻ ω, f ω ∂P) * ∫⁻ ω, g ω ∂P :=
      lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun'' hfm hgm hIndep
    _ = _ := by rw [hg, mul_one, (lintegral_indicator₀ hnull (Q10 B d s))]

def Q70 (I : Finset ℝ≥0) (d y : ℝ) (s : ℝ≥0) : Set (Set.Iic s → ℝ) :=
  {x | y < x ⟨s, mem_Iic.mpr le_rfl⟩ - d * (s : ℝ) ∧
    ∀ j : (I.filter (· < s)), x ⟨j.val, mem_Iic.mpr (Finset.mem_filter.mp j.property).2.le⟩ -
      d * (j.val : ℝ) ≤ y}

def Q60 (B : ℝ≥0 → Ω → ℝ) (I : Finset ℝ≥0) (d y : ℝ) (s : ℝ≥0) : Set Ω :=
  Q3 B s ⁻¹' Q70 I d y s

lemma Q46 {I : Finset ℝ≥0} {d y : ℝ} {s : ℝ≥0} {ω : Ω} :
    ω ∈ Q60 B I d y s ↔
      y < Q0 B d s ω ∧ ∀ t ∈ I, t < s → Q0 B d t ω ≤ y := by
  unfold Q60 Q70 Q3 Q0
  change (_ ∧ (∀ j : (I.filter (· < s)), _)) ↔ _
  constructor
  · rintro ⟨h, hj⟩
    exact ⟨h, fun t ht hts => hj ⟨t, Finset.mem_filter.mpr ⟨ht, hts⟩⟩⟩
  · rintro ⟨h, hj⟩
    exact ⟨h, fun t => hj t.val (Finset.mem_filter.mp t.property).1 (Finset.mem_filter.mp t.property).2⟩

lemma Q126 (I : Finset ℝ≥0) (d y : ℝ) (s : ℝ≥0) :
    MeasurableSet (Q70 I d y s) := by
  rw [show Q70 I d y s =
    {x : Set.Iic s → ℝ | y < x ⟨s, mem_Iic.mpr le_rfl⟩ - d * (s : ℝ)} ∩
      ⋂ j : (I.filter (· < s)), {x : Set.Iic s → ℝ |
        x ⟨j.val, mem_Iic.mpr (Finset.mem_filter.mp j.property).2.le⟩ - d * (j.val : ℝ) ≤ y} by
      ext x
      simp [Q70]]
  exact (measurableSet_lt measurable_const ((measurable_pi_apply _).sub_const _)).inter
    (MeasurableSet.iInter fun _ => measurableSet_le ((measurable_pi_apply _).sub_const _) measurable_const)

lemma Q149 (hB : IsPreBrownianReal B P) (I : Finset ℝ≥0) (d y : ℝ) (s : ℝ≥0) :
    NullMeasurableSet (Q60 B I d y s) P := by
  rw [show Q60 B I d y s = {ω | y < Q0 B d s ω} ∩
      ⋂ j : (I.filter (· < s)), {ω | Q0 B d j.val ω ≤ y} by
    ext ω
    simp [Q46, SetCoe.forall', Finset.mem_filter, and_imp]]
  exact (nullMeasurableSet_lt aemeasurable_const ((hB.aemeasurable s).sub aemeasurable_const)).inter
    (NullMeasurableSet.iInter fun j =>
      nullMeasurableSet_le ((hB.aemeasurable j.val).sub aemeasurable_const) aemeasurable_const)

lemma Q115 (I : Finset ℝ≥0) (d y : ℝ) :
    Pairwise (fun s t : I => Disjoint (Q60 B I d y s.val) (Q60 B I d y t.val)) := by
  intro s t hst
  rw [Set.disjoint_left]
  intro ω hs ht
  obtain ⟨hs, hsp⟩ := Q46.mp hs
  obtain ⟨ht, htp⟩ := Q46.mp ht
  rcases lt_or_gt_of_ne (fun h : s.val = t.val => hst (Subtype.ext h)) with h | h
  · exact (not_lt_of_ge (htp s.val s.property h)) hs
  · exact (not_lt_of_ge (hsp t.val t.property h)) ht

lemma Q174 (I : Finset ℝ≥0) (d y : ℝ) :
    (⋃ s : I, Q60 B I d y s.val) = {ω | ∃ t ∈ I, y < Q0 B d t ω} := by
  ext ω
  constructor
  · intro h
    obtain ⟨s, hs⟩ := mem_iUnion.mp h
    exact ⟨s.val, s.property, (Q46.mp hs).1⟩
  · intro h
    obtain ⟨t, ht, hty⟩ := h
    let J := I.filter (fun j => y < Q0 B d j ω)
    have hJ : J.Nonempty := ⟨t, Finset.mem_filter.mpr ⟨ht, hty⟩⟩
    let s := J.min' hJ
    have hmem : s ∈ J := Finset.min'_mem _ _
    obtain ⟨hs, hsy⟩ := Finset.mem_filter.mp hmem
    apply mem_iUnion.mpr
    refine ⟨⟨s, hs⟩, Q46.mpr ⟨hsy, ?_⟩⟩
    intro u hu hus
    by_contra! hn
    exact (not_lt_of_ge (J.min'_le u (Finset.mem_filter.mpr ⟨hu, hn⟩))) hus

lemma Q169 (hB : IsPreBrownianReal B P) {d : ℝ} (hd : 0 < d)
    (I : Finset ℝ≥0) (y : ℝ) :
    P {ω | ∃ t ∈ I, y < Q0 B d t ω} ≤ ENNReal.ofReal (Real.exp (-(2 * d * y))) := by
  classical
  let c := ENNReal.ofReal (Real.exp (2 * d * y))
  have hc : c ≠ 0 := by unfold c; simp [Real.exp_pos]
  have hctop : c ≠ ∞ := ENNReal.ofReal_ne_top
  let T := I.sup id
  let E (s : I) := Q60 B I d y s.val
  have hEs (s : I) : NullMeasurableSet (E s) P := Q149 hB I d y s.val
  have hEd : Pairwise (fun s t : I => AEDisjoint P (E s) (E t)) :=
    fun _ _ h => (Q115 I d y h).aedisjoint
  have hL (s : I) : ∫⁻ _ in E s, c ∂P ≤ ∫⁻ ω in E s, Q10 B d s.val ω ∂P := by
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem₀ (hEs s)] with ω hω
    have hr := (Q46.mp hω).1
    rw [Q125]
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left hr.le (by positivity)))
  have hShift (s : I) : (∫⁻ ω in E s, Q10 B d s.val ω ∂P) =
      ∫⁻ ω in E s, Q10 B d T ω ∂P := by
    have hs : s.val ≤ T := Finset.le_sup (f := id) s.property
    have heq : s.val + (T - s.val) = T := by rw [add_comm, tsub_add_cancel_of_le hs]
    have h := Q85 hB d s.val (T - s.val)
      (Q126 I d y s.val) (hEs s)
    rw [heq] at h
    exact h.symm
  have hSum : c * P (⋃ s : I, E s) ≤ 1 := calc
    _ = ∑' s : I, ∫⁻ _ in E s, c ∂P := by
      rw [← setLIntegral_const, lintegral_iUnion₀ hEs hEd]
    _ ≤ ∑' s : I, ∫⁻ ω in E s, Q10 B d s.val ω ∂P := ENNReal.tsum_le_tsum hL
    _ = ∫⁻ ω in (⋃ s : I, E s), Q10 B d T ω ∂P := by
      simp_rw [hShift, lintegral_iUnion₀ hEs hEd]
    _ ≤ ∫⁻ ω, Q10 B d T ω ∂P := by
      simpa only [Measure.restrict_univ] using lintegral_mono_set (μ := P)
        (f := Q10 B d T) (subset_univ (⋃ s : I, E s))
    _ = 1 := Q51 (hB.hasLaw_eval T) (2 * d)
  rw [Q174 I d y] at hSum
  apply (ENNReal.mul_le_mul_iff_right hc hctop).mp
  have hOne : c * ENNReal.ofReal (Real.exp (-(2 * d * y))) = 1 := by
    unfold c
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add, add_neg_cancel, Real.exp_zero, ENNReal.ofReal_one]
  rwa [hOne]

def Q33 (B : ℝ≥0 → Ω → ℝ) (d y : ℝ) : Set Ω :=
  {ω | ∃ t, y < Q0 B d t ω}

def Q127 (S : Set ℝ≥0) (d y : ℝ) : Set (ℝ≥0 → ℝ) :=
  {x | ∃ t ∈ S, y < x t - d * (t : ℝ)}

lemma Q170 {S : Set ℝ≥0} (hS : S.Countable) (d y : ℝ) :
    MeasurableSet (Q127 S d y) := by
  letI := hS.to_subtype
  rw [show Q127 S d y = ⋃ t : S, {x : ℝ≥0 → ℝ | y < x t.val - d * (t.val : ℝ)} by
    ext x
    simp [Q127]]
  exact MeasurableSet.iUnion fun _ =>
    measurableSet_lt measurable_const ((measurable_pi_apply _).sub_const _)

lemma Q61 (hB : IsBrownianReal B P) {S : Set ℝ≥0} (hS : Dense S) (d y : ℝ) :
    Q33 B d y =ᵐ[P] (fun ω t => B t ω) ⁻¹' Q127 S d y := by
  filter_upwards [hB.cont] with ω hω
  apply propext
  change (∃ t, y < Q0 B d t ω) ↔ ∃ t ∈ S, y < Q0 B d t ω
  constructor
  · rintro ⟨t, ht⟩
    let U := {s : ℝ≥0 | y < Q0 B d s ω}
    have hU : IsOpen U :=
      isOpen_lt continuous_const (hω.sub (continuous_const.mul NNReal.continuous_coe))
    obtain ⟨r, hr, hrS⟩ := hS.inter_open_nonempty U hU ⟨t, ht⟩
    exact ⟨r, hrS, hr⟩
  · rintro ⟨t, _, ht⟩
    exact ⟨t, ht⟩

/-- The drifted Brownian path exceeds a level with probability at most exp(-2 d y). -/
lemma Q92 (hB : IsBrownianReal B P) {d : ℝ} (hd : 0 < d) (y : ℝ) :
    P (Q33 B d y) ≤ ENNReal.ofReal (Real.exp (-(2 * d * y))) := by
  classical
  obtain ⟨S, hSc, hSd⟩ := TopologicalSpace.exists_countable_dense ℝ≥0
  obtain ⟨f, hf⟩ := hSc.exists_eq_range hSd.nonempty
  let I (n : ℕ) := (Finset.range (n + 1)).image f
  let E (n : ℕ) : Set Ω := {ω | ∃ t ∈ I n, y < Q0 B d t ω}
  have hmono : Monotone E := by
    intro m n hmn ω hω
    obtain ⟨t, ht, hy⟩ := hω
    obtain ⟨k, hk, hkt⟩ := Finset.mem_image.mp ht
    exact ⟨t, Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr
      ((Finset.mem_range.mp hk).trans_le (Nat.succ_le_succ hmn)), hkt⟩, hy⟩
  have heq : (fun ω t => B t ω) ⁻¹' Q127 S d y = ⋃ n, E n := by
    ext ω
    change (∃ t ∈ S, y < Q0 B d t ω) ↔ _
    rw [hf]
    constructor
    · rintro ⟨t, ⟨n, rfl⟩, ht⟩
      exact mem_iUnion.mpr ⟨n, f n, Finset.mem_image.mpr ⟨n, Finset.mem_range.mpr (by omega), rfl⟩, ht⟩
    · intro h
      obtain ⟨n, t, ht, hy⟩ := mem_iUnion.mp h
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp ht
      exact ⟨f k, ⟨k, rfl⟩, hy⟩
  rw [measure_congr (Q61 hB hSd d y), heq, hmono.measure_iUnion]
  exact iSup_le fun n => Q169 hB.toIsPreBrownianReal hd (I n) y

end N0

namespace N0

open MeasureTheory ProbabilityTheory Set Real
open scoped NNReal ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ}

def Q2 (B : ℝ≥0 → Ω → ℝ) (h : ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  h + B t ω

lemma Q16 (hB : IsPreBrownianReal B P) (h : ℝ) (t : ℝ≥0) :
    AEMeasurable (Q2 B h t) P :=
  aemeasurable_const.add (hB.aemeasurable t)

/-- At a deterministic time, the independent Gaussian increment can be reflected in every past event. -/
lemma Q130 (hB : IsPreBrownianReal B P) {s T : ℝ≥0} (hs : s ≤ T)
    (h : ℝ) {A : Set (Set.Iic s → ℝ)} (hA : MeasurableSet A)
    (hnull : NullMeasurableSet (Q3 B s ⁻¹' A) P) {W : Set ℝ} (hW : MeasurableSet W) :
    P ((Q3 B s ⁻¹' A) ∩ {ω | Q2 B h T ω ∈ W}) =
      P ((Q3 B s ⁻¹' A) ∩
        {ω | 2 * Q2 B h s ω - Q2 B h T ω ∈ W}) := by
  let E := Q3 B s ⁻¹' A
  let J := fun ω => B T ω - B s ω
  let X (ω : Ω) := (Q2 B h s ω, E.indicator (fun _ => (1 : ℝ)) ω)
  let i : Set.Iic s := ⟨s, mem_Iic.mpr le_rfl⟩
  let F (v : Set.Iic s → ℝ) := (h + v i, A.indicator (fun _ => (1 : ℝ)) v)
  have hF : Measurable F := (measurable_const.add (measurable_pi_apply i)).prodMk
    (measurable_const.indicator hA)
  have hXF : X = F ∘ Q3 B s := by
    funext ω
    change (h + B s ω, E.indicator (fun _ => (1 : ℝ)) ω) =
        (h + B s ω, A.indicator (fun _ => (1 : ℝ)) (Q3 B s ω))
    congr 1
  have hmX : AEMeasurable X P := (Q16 hB h s).prodMk
    (aemeasurable_const.indicator₀ hnull)
  have hmJ : AEMeasurable J P := (hB.aemeasurable T).sub (hB.aemeasurable s)
  have hAdd : s + (T - s) = T := by rw [add_comm, tsub_add_cancel_of_le hs]
  have hJ : HasLaw J (gaussianReal 0 (T - s)) P := by
    have hJ' := (hB.shift s).hasLaw_eval (T - s)
    rw [hAdd] at hJ'
    exact hJ'
  have hJN : HasLaw (-J) (gaussianReal 0 (T - s)) P := by
    simpa only [neg_zero] using gaussianReal_neg hJ
  have hI : IndepFun X J P := by
    rw [hXF]
    have h' := (hB.indepFun_shift s).symm.comp hF (measurable_pi_apply (T - s))
    change IndepFun (F ∘ Q3 B s) (fun ω => B (s + (T - s)) ω - B s ω) P at h'
    rw [hAdd] at h'
    exact h'
  have hIN : IndepFun X (-J) P := hI.comp measurable_id measurable_neg
  have hMaps : P.map (fun ω => (X ω, J ω)) = P.map (fun ω => (X ω, (-J) ω)) := by
    rw [hI.map_prod_eq_prod_map_map hmX hmJ, hIN.map_prod_eq_prod_map_map hmX hmJ.neg,
      hJ.map_eq, hJN.map_eq]
  let L : Set ((ℝ × ℝ) × ℝ) := {p | p.1.2 = 1 ∧ p.1.1 + p.2 ∈ W}
  have hL : MeasurableSet L := by
    exact (measurableSet_eq_fun (measurable_snd.comp measurable_fst) measurable_const).inter
      (((measurable_fst.comp measurable_fst).add measurable_snd) hW)
  have hLpos : (fun ω => (X ω, J ω)) ⁻¹' L = E ∩ {ω | Q2 B h T ω ∈ W} := by
    ext ω
    change (E.indicator (fun _ => (1 : ℝ)) ω = 1 ∧ Q2 B h s ω + J ω ∈ W) ↔ _
    have hsum : Q2 B h s ω + J ω = Q2 B h T ω := by
      unfold Q2 J
      ring
    by_cases he : ω ∈ E <;> simp [he, hsum]
  have hLneg : (fun ω => (X ω, (-J) ω)) ⁻¹' L =
      E ∩ {ω | 2 * Q2 B h s ω - Q2 B h T ω ∈ W} := by
    ext ω
    change (E.indicator (fun _ => (1 : ℝ)) ω = 1 ∧ Q2 B h s ω + -J ω ∈ W) ↔ _
    have hsum : Q2 B h s ω + -J ω = 2 * Q2 B h s ω - Q2 B h T ω := by
      unfold Q2 J
      ring
    by_cases he : ω ∈ E <;> simp [he, hsum]
  calc
    _ = (P.map (fun ω => (X ω, J ω))) L := by
      rw [Measure.map_apply_of_aemeasurable (hmX.prodMk hmJ) hL, hLpos]
    _ = (P.map (fun ω => (X ω, (-J) ω))) L := by rw [hMaps]
    _ = _ := by rw [Measure.map_apply_of_aemeasurable (hmX.prodMk hmJ.neg) hL, hLneg]

def Q42 (B : ℝ≥0 → Ω → ℝ) (I : Finset ℝ≥0) (h a ε : ℝ) (s : ℝ≥0) : Set Ω :=
  Q60 (-B) I 0 (h - a) s ∩ {ω | a - ε ≤ Q2 B h s ω}

lemma Q137 {I : Finset ℝ≥0} {h a ε : ℝ} {s : ℝ≥0} {ω : Ω} :
    ω ∈ Q42 B I h a ε s ↔
      Q2 B h s ω < a ∧ (∀ t ∈ I, t < s → a ≤ Q2 B h t ω) ∧
        a - ε ≤ Q2 B h s ω := by
  change (ω ∈ Q60 (-B) I 0 (h - a) s ∧ _) ↔ _
  rw [Q46]
  simp only [Q2, Q0, Pi.neg_apply, zero_mul, sub_zero]
  constructor
  · rintro ⟨⟨h₁, h₂⟩, h₃⟩
    exact ⟨by linarith, fun t ht hts => by linarith [h₂ t ht hts], h₃⟩
  · rintro ⟨h₁, h₂, h₃⟩
    exact ⟨⟨by linarith, fun t ht hts => by linarith [h₂ t ht hts]⟩, h₃⟩

lemma Q88 (hB : IsPreBrownianReal B P) (I : Finset ℝ≥0)
    (h a ε : ℝ) (s : ℝ≥0) :
    NullMeasurableSet (Q42 B I h a ε s) P :=
  (Q149 hB.neg I 0 (h - a) s).inter
    (nullMeasurableSet_le aemeasurable_const (Q16 hB h s))

lemma Q150 (B : ℝ≥0 → Ω → ℝ) (I : Finset ℝ≥0) (h a ε : ℝ) (s : ℝ≥0) :
    ∃ A : Set (Set.Iic s → ℝ), MeasurableSet A ∧ Q42 B I h a ε s = Q3 B s ⁻¹' A := by
  let i : Set.Iic s := ⟨s, mem_Iic.mpr le_rfl⟩
  let F := fun (v : Set.Iic s → ℝ) t => -v t
  let D : Set (Set.Iic s → ℝ) := {v | a - ε ≤ h + v i}
  have hF : Measurable F := measurable_pi_lambda _ (fun t => (measurable_pi_apply t).neg)
  have hD : MeasurableSet D := measurableSet_le measurable_const (measurable_const.add (measurable_pi_apply i))
  refine ⟨(F ⁻¹' Q70 I 0 (h - a) s) ∩ D,
    (hF (Q126 I 0 (h - a) s)).inter hD, ?_⟩
  rfl

def Q35 (B : ℝ≥0 → Ω → ℝ) (I : Finset ℝ≥0)
    (h a ε l u : ℝ) (T : ℝ≥0) : Set Ω :=
  ⋃ s : I, Q42 B I h a ε s.val ∩ {ω | Q2 B h T ω ∈ Icc l u}

/-- Reflect the endpoint after the first sampled crossing whose overshoot is at most ε. -/
lemma Q138 (hB : IsPreBrownianReal B P) (I : Finset ℝ≥0)
    (h a ε l u : ℝ) (T : ℝ≥0) (hI : ∀ s ∈ I, s ≤ T) :
    P (Q35 B I h a ε l u T) ≤
      P {ω | Q2 B h T ω ∈ Icc (2 * (a - ε) - u) (2 * a - l)} := by
  let L (s : I) := Q42 B I h a ε s.val ∩ {ω | Q2 B h T ω ∈ Icc l u}
  let R (s : I) := Q42 B I h a ε s.val ∩
    {ω | 2 * Q2 B h s.val ω - Q2 B h T ω ∈ Icc l u}
  have hLeft (s : I) : NullMeasurableSet (L s) P :=
    (Q88 hB I h a ε s.val).inter
      ((Q16 hB h T).nullMeasurableSet_preimage measurableSet_Icc)
  have hRight (s : I) : NullMeasurableSet (R s) P :=
    (Q88 hB I h a ε s.val).inter
      (((aemeasurable_const.mul (Q16 hB h s.val)).sub
        (Q16 hB h T)).nullMeasurableSet_preimage measurableSet_Icc)
  have hdisj : Pairwise (fun s t : I => Disjoint
      (Q42 B I h a ε s.val) (Q42 B I h a ε t.val)) := by
    intro s t hst
    exact (Q115 (B := -B) I 0 (h - a) hst).mono inter_subset_left inter_subset_left
  have hl : Pairwise (fun s t => AEDisjoint P (L s) (L t)) :=
    fun _ _ hst => ((hdisj hst).mono inter_subset_left inter_subset_left).aedisjoint
  have hr : Pairwise (fun s t => AEDisjoint P (R s) (R t)) :=
    fun _ _ hst => ((hdisj hst).mono inter_subset_left inter_subset_left).aedisjoint
  have hsame (s : I) : P (L s) = P (R s) := by
    obtain ⟨A, hA, hAe⟩ := Q150 B I h a ε s.val
    have hnull : NullMeasurableSet (Q3 B s.val ⁻¹' A) P := by
      rw [← hAe]
      exact Q88 hB I h a ε s.val
    unfold L R
    rw [hAe]
    exact Q130 hB (hI s.val s.property) h hA hnull measurableSet_Icc
  calc
    _ = ∑' s : I, P (L s) := measure_iUnion₀ hl hLeft
    _ = ∑' s : I, P (R s) := tsum_congr hsame
    _ = P (⋃ s : I, R s) := (measure_iUnion₀ hr hRight).symm
    _ ≤ _ := by
      apply measure_mono
      intro ω hω
      obtain ⟨s, hb, hval⟩ := mem_iUnion.mp hω
      obtain ⟨hbelow, _, hover⟩ := Q137.mp hb
      change 2 * Q2 B h s.val ω - Q2 B h T ω ∈ Icc l u at hval
      exact ⟨by linarith [hval.2], by linarith [hval.1]⟩

end N0

namespace N0

open MeasureTheory ProbabilityTheory Set Real
open scoped NNReal ENNReal

lemma Q151 {T : ℝ≥0} (times : ℕ → Set.Icc (0 : ℝ≥0) T)
    (hdense : DenseRange times) {f : ℝ≥0 → ℝ} (hf : Continuous f) {a ε : ℝ}
    (h0 : a ≤ f 0) (hε : 0 < ε) (hcross : ∃ t ≤ T, f t < a) :
    ∃ k, f (times k).val < a ∧ ∀ r ≤ (times k).val, a - ε ≤ f r := by
  let J : Set ℝ≥0 := Icc 0 T ∩ {s | f s ≤ a - ε}
  by_cases hJ : J.Nonempty
  · have hJc : IsCompact J := isCompact_Icc.inter_right (isClosed_le hf continuous_const)
    obtain ⟨r, hr, hrmin⟩ := hJc.exists_isMinOn hJ continuous_id.continuousOn
    have hrt : r ≤ T := hr.1.2
    have hrf : f r ≤ a - ε := hr.2
    have hv : a - ε / 2 ∈ Icc (f r) (f 0) := ⟨by linarith, by linarith⟩
    obtain ⟨v, hvI, hfv⟩ := intermediate_value_Icc' (zero_le : 0 ≤ r) hf.continuousOn hv
    have hvr : v < r := by
      apply lt_of_le_of_ne hvI.2
      intro heq
      rw [heq] at hfv
      linarith
    let U : Set (Icc (0 : ℝ≥0) T) := {s | f s.val < a ∧ s.val < r}
    have hU : IsOpen U := by
      exact (isOpen_lt (hf.comp continuous_subtype_val) continuous_const).inter
        (isOpen_lt (f := fun s : Icc (0 : ℝ≥0) T => s.val) (g := fun _ => r)
          continuous_subtype_val continuous_const)
    have hUN : U.Nonempty := ⟨⟨v, hvI.1, hvr.le.trans hrt⟩, by
      change f v < a ∧ v < r
      exact ⟨by linarith, hvr⟩⟩
    obtain ⟨k, hk⟩ := hdense.exists_mem_open hU hUN
    refine ⟨k, hk.1, ?_⟩
    intro s hs
    have hsr : s < r := hs.trans_lt hk.2
    by_contra! hfs
    have hsJ : s ∈ J := ⟨⟨zero_le, hsr.le.trans hrt⟩, hfs.le⟩
    exact (not_lt_of_ge (hrmin hsJ)) hsr
  · let U : Set (Icc (0 : ℝ≥0) T) := {s | f s.val < a}
    have hU : IsOpen U := isOpen_lt (hf.comp continuous_subtype_val) continuous_const
    obtain ⟨t, ht, htf⟩ := hcross
    have hUN : U.Nonempty := ⟨⟨t, zero_le, ht⟩, htf⟩
    obtain ⟨k, hk⟩ := hdense.exists_mem_open hU hUN
    refine ⟨k, hk, ?_⟩
    intro r hr
    by_contra! hfr
    exact hJ ⟨r, ⟨⟨zero_le, hr.trans (times k).property.2⟩, hfr.le⟩⟩

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ}

def Q74 (B : ℝ≥0 → Ω → ℝ) (h a l u : ℝ) (T : ℝ≥0) : Set Ω :=
  {ω | (∃ t ≤ T, Q2 B h t ω < a) ∧ Q2 B h T ω ∈ Icc l u}

lemma Q72 (B : ℝ≥0 → Ω → ℝ) (I : Finset ℝ≥0)
    (h a ε l u : ℝ) (T : ℝ≥0) {ω : Ω} {t : ℝ≥0}
    (ht : t ∈ I) (hbelow : Q2 B h t ω < a)
    (hpre : ∀ r ≤ t, a - ε ≤ Q2 B h r ω)
    (hend : Q2 B h T ω ∈ Icc l u) :
    ω ∈ Q35 B I h a ε l u T := by
  classical
  let J := I.filter (fun s => Q2 B h s ω < a)
  have hJ : J.Nonempty := ⟨t, Finset.mem_filter.mpr ⟨ht, hbelow⟩⟩
  let s := J.min' hJ
  have hsJ : s ∈ J := Finset.min'_mem _ _
  obtain ⟨hs, hsb⟩ := Finset.mem_filter.mp hsJ
  have hst : s ≤ t := J.min'_le _ (Finset.mem_filter.mpr ⟨ht, hbelow⟩)
  apply mem_iUnion.mpr
  refine ⟨⟨s, hs⟩, Q137.mpr ⟨hsb, ?_, hpre s hst⟩, hend⟩
  intro r hr hrs
  by_contra! h
  exact (not_lt_of_ge (J.min'_le _ (Finset.mem_filter.mpr ⟨hr, h⟩))) hrs

lemma Q108 (hB : IsBrownianReal B P) {h a : ℝ} (hha : a ≤ h)
    {ε : ℝ} (hε : 0 < ε) (l u : ℝ) (T : ℝ≥0) :
    P (Q74 B h a l u T) ≤
      P {ω | Q2 B h T ω ∈ Icc (2 * (a - ε) - u) (2 * a - l)} := by
  classical
  letI : Nonempty (Set.Icc (0 : ℝ≥0) T) := ⟨⟨0, by simp⟩⟩
  let times := TopologicalSpace.denseSeq (Set.Icc (0 : ℝ≥0) T)
  have hdense : DenseRange times := TopologicalSpace.denseRange_denseSeq _
  let I (n : ℕ) := (Finset.range (n + 1)).image (fun k => (times k).val)
  let E (n : ℕ) := Q35 B (I n) h a ε l u T
  let E' (n : ℕ) := ⋂ j ≥ n, E j
  have hE'm : Monotone E' := by
    intro m n hmn ω hω
    simp only [E', mem_iInter] at *
    intro j hj
    exact hω j (hmn.trans hj)
  have hAE : (Q74 B h a l u T : Set Ω) ≤ᵐ[P] ((⋃ n, E' n) : Set Ω) := by
    filter_upwards [hB.cont, hB.toIsPreBrownianReal.eval_zero_ae_eq_zero] with ω hc hzero
    intro hω
    have hf : Continuous (fun t => Q2 B h t ω) := continuous_const.add hc
    have h0 : a ≤ Q2 B h 0 ω := by simpa only [Q2, hzero, add_zero] using hha
    obtain ⟨k, hbelow, hpre⟩ := Q151 times hdense hf h0 hε hω.1
    apply mem_iUnion.mpr
    refine ⟨k, ?_⟩
    simp only [E', mem_iInter]
    intro j hj
    have ht : (times k).val ∈ I j :=
      Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (by omega), rfl⟩
    exact Q72 B (I j) h a ε l u T ht hbelow hpre hω.2
  apply (measure_mono_ae hAE).trans
  rw [hE'm.measure_iUnion]
  apply iSup_le
  intro n
  refine (measure_mono (iInter₂_subset n le_rfl)).trans (Q138
    hB.toIsPreBrownianReal (I n) h a ε l u T ?_)
  intro s hs
  obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hs
  exact (times k).property.2

lemma Q111 (hB : IsBrownianReal B P) {h a : ℝ} (hha : a ≤ h)
    (l u : ℝ) (T : ℝ≥0) :
    P (Q74 B h a l u T) ≤
      P {ω | Q2 B h T ω ∈ Icc (2 * a - u) (2 * a - l)} := by
  let ε (n : ℕ) : ℝ := ((n : ℝ) + 1)⁻¹
  let E (n : ℕ) : Set Ω := {ω | Q2 B h T ω ∈ Icc (2 * (a - ε n) - u) (2 * a - l)}
  have hε (n : ℕ) : 0 < ε n := by unfold ε; positivity
  have hεm : Antitone ε := by
    intro j k hjk
    unfold ε
    exact inv_anti₀ (by positivity) (by exact_mod_cast Nat.succ_le_succ hjk)
  have hEm : Antitone E := by
    intro j k hjk ω hω
    have h := hεm hjk
    exact ⟨by linarith [hω.1], hω.2⟩
  have hMeas (n : ℕ) : NullMeasurableSet (E n) P :=
    (Q16 hB.toIsPreBrownianReal h T).nullMeasurableSet_preimage measurableSet_Icc
  have hs : (⋂ n, E n) = {ω | Q2 B h T ω ∈ Icc (2 * a - u) (2 * a - l)} := by
    ext ω
    simp only [mem_iInter, E, mem_ofPred_eq, mem_Icc]
    constructor
    · intro hω
      refine ⟨?_, (hω 0).2⟩
      by_contra! hh
      let g := 2 * a - u - Q2 B h T ω
      have hg : 0 < g := by unfold g; linarith
      obtain ⟨n, hn⟩ := exists_nat_gt (2 / g)
      have hc : (2 : ℝ) < ((n : ℝ) + 1) * g := by
        have hd := (div_lt_iff₀ hg).mp hn
        nlinarith
      have he : 2 * ε n < g := by
        unfold ε
        rw [← div_eq_mul_inv]
        exact (div_lt_iff₀ (by positivity : 0 < (n : ℝ) + 1)).mpr (by simpa [mul_comm] using hc)
      dsimp [g] at he
      linarith [(hω n).1]
    · intro hω n
      exact ⟨by linarith [hω.1, hε n], hω.2⟩
  rw [← hs, hEm.measure_iInter hMeas ⟨0, measure_ne_top P _⟩]
  exact le_iInf fun n => Q108 hB hha (hε n) l u T

end N0

namespace N0

open MeasureTheory ProbabilityTheory Set Real
open scoped NNReal ENNReal

lemma Q53 {v : ℝ≥0} (hv : v ≠ 0) (s : Set ℝ) :
    (gaussianReal 0 v).real s = ∫ x in s, gaussianPDFReal 0 v x := by
  unfold Measure.real
  rw [gaussianReal_apply_eq_integral _ hv s, ENNReal.toReal_ofReal]
  exact integral_nonneg fun x => gaussianPDFReal_nonneg _ _ x

lemma Q62 {v : ℝ≥0} {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    gaussianPDFReal 0 v y ≤ gaussianPDFReal 0 v x := by
  unfold gaussianPDFReal
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.exp_le_exp.mpr
  simp only [sub_zero]
  exact div_le_div_of_nonneg_right (neg_le_neg (pow_le_pow_left₀ hx hxy 2)) (by positivity)

lemma Q109 {v : ℝ≥0} (hv : v ≠ 0) {s : Set ℝ}
    (hs : MeasurableSet s) (hsf : volume s ≠ ∞) (c : ℝ)
    (hb : ∀ x ∈ s, c ≤ gaussianPDFReal 0 v x) :
    (volume s).toReal * c ≤ (gaussianReal 0 v).real s := by
  letI : IsFiniteMeasure (volume.restrict s) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact lt_top_iff_ne_top.mpr hsf⟩
  rw [Q53 hv]
  calc
    (volume s).toReal * c = ∫ _ in s, c := by simp [setIntegral_const, Measure.real]
    _ ≤ _ := integral_mono_ae (integrable_const _) (integrable_gaussianPDFReal _ _).restrict
      (by filter_upwards [ae_restrict_mem hs] with x hx using hb x hx)

lemma Q158 {v : ℝ≥0} (hv : v ≠ 0) {s : Set ℝ}
    (hs : MeasurableSet s) (hsf : volume s ≠ ∞) (c : ℝ)
    (hb : ∀ x ∈ s, gaussianPDFReal 0 v x ≤ c) :
    (gaussianReal 0 v).real s ≤ (volume s).toReal * c := by
  letI : IsFiniteMeasure (volume.restrict s) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact lt_top_iff_ne_top.mpr hsf⟩
  rw [Q53 hv]
  calc
    _ ≤ ∫ _ in s, c := integral_mono_ae (integrable_gaussianPDFReal _ _).restrict (integrable_const _)
      (by filter_upwards [ae_restrict_mem hs] with x hx using hb x hx)
    _ = _ := by simp [setIntegral_const, Measure.real]

lemma Q188 {z : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 1) :
    z / 2 ≤ 1 - Real.exp (-z) := by
  have hexp : Real.exp (-z) ≤ (1 + z)⁻¹ := by
    rw [Real.exp_neg]
    exact inv_anti₀ (by positivity) (by simpa only [add_comm] using Real.add_one_le_exp z)
  calc
    _ ≤ z / (1 + z) := div_le_div_of_nonneg_left hz (by positivity) (by linarith)
    _ = 1 - (1 + z)⁻¹ := by
      have hz₀ : 1 + z ≠ 0 := by positivity
      field_simp
      <;> ring
    _ ≤ _ := by linarith

noncomputable def Q13 : ℝ :=
  Real.exp (-(1 / 8)) * (3 / 32) / Real.sqrt (2 * Real.pi)

lemma Q66 : 0 < Q13 := by unfold Q13; positivity

lemma Q140 {v : ℝ≥0} (hv : 1 ≤ v) :
    Q13 / (Real.sqrt (v : ℝ)) ^ 3 ≤
      (1 / 2) * (gaussianPDFReal 0 v (1 / 2) - gaussianPDFReal 0 v 1) := by
  have hv' : (1 : ℝ) ≤ v := by exact_mod_cast hv
  have hp : (0 : ℝ) < v := by linarith
  let z := 3 / (8 * (v : ℝ))
  have hz : 0 ≤ z := by unfold z; positivity
  have hz' : z ≤ 1 := by
    unfold z
    exact (div_le_iff₀ (by positivity)).2 (by linarith)
  let c := (Real.sqrt (2 * (Real.pi * (v : ℝ))))⁻¹
  have hc : 0 ≤ c := by unfold c; positivity
  have he : Real.exp (-(1 / 8)) ≤ Real.exp (-1 / (8 * (v : ℝ))) := by
    apply Real.exp_le_exp.mpr
    have h := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 1)
      (by norm_num : (0 : ℝ) < 8) (by linarith : (8 : ℝ) ≤ 8 * (v : ℝ))
    simpa only [neg_div] using neg_le_neg h
  have hcalc : (1 / 2) * (gaussianPDFReal 0 v (1 / 2) - gaussianPDFReal 0 v 1) =
      (1 / 2) * c * Real.exp (-1 / (8 * (v : ℝ))) * (1 - Real.exp (-z)) := by
    unfold gaussianPDFReal c
    rw [show -((1 / 2 : ℝ) - 0) ^ 2 / (2 * (v : ℝ)) = -1 / (8 * (v : ℝ)) by ring,
      show -((1 : ℝ) - 0) ^ 2 / (2 * (v : ℝ)) = -1 / (8 * (v : ℝ)) + -z by
        unfold z
        field_simp
        <;> ring,
      Real.exp_add]
    ring
  rw [hcalc]
  calc
    _ = (1 / 2) * c * Real.exp (-(1 / 8)) * (z / 2) := by
      unfold Q13 c z
      rw [show 2 * (Real.pi * (v : ℝ)) = (2 * Real.pi) * (v : ℝ) by ring,
        Real.sqrt_mul (by positivity : 0 ≤ 2 * Real.pi)]
      have hs : (Real.sqrt (v : ℝ)) ^ 2 = (v : ℝ) := Real.sq_sqrt hp.le
      rw [← hs] at hp ⊢
      rw [Real.sqrt_sq (Real.sqrt_nonneg _)]
      field_simp
      <;> ring
    _ ≤ _ := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left he (by positivity)) (Q188 hz hz')
        (by positivity) (by positivity)

lemma Q73 {v : ℝ≥0} (hv : 1 ≤ v) :
    Q13 / (Real.sqrt (v : ℝ)) ^ 3 ≤
      (gaussianReal 0 v).real (Icc 0 1) - (gaussianReal 0 v).real (Icc 1 2) := by
  have hv0 : v ≠ 0 := by
    intro hz
    rw [hz] at hv
    norm_num at hv
  let μ := gaussianReal 0 v
  have h₁ := Q109 hv0 (s := Icc 0 (1 / 2 : ℝ)) measurableSet_Icc
    (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top) (gaussianPDFReal 0 v (1 / 2))
    (fun x hx => Q62 hx.1 hx.2)
  have h₂ := Q109 hv0 (s := Ioc (1 / 2 : ℝ) 1) measurableSet_Ioc
    (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top) (gaussianPDFReal 0 v 1)
    (fun x hx => Q62 (by linarith [hx.1]) hx.2)
  have h₃ := Q158 hv0 (s := Icc (1 : ℝ) 2) measurableSet_Icc
    (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top) (gaussianPDFReal 0 v 1)
    (fun x hx => Q62 (by norm_num) hx.1)
  rw [Real.volume_Icc, show (1 / 2 : ℝ) - 0 = 1 / 2 by ring,
    ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 2)] at h₁
  rw [Real.volume_Ioc, show (1 : ℝ) - 1 / 2 = 1 / 2 by ring,
    ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 2)] at h₂
  rw [Real.volume_Icc, show (2 : ℝ) - 1 = 1 by ring, ENNReal.ofReal_one, ENNReal.toReal_one, one_mul] at h₃
  have hsplit : μ.real (Icc 0 1) = μ.real (Icc 0 (1 / 2)) + μ.real (Ioc (1 / 2) 1) := by
    have hset : Icc (0 : ℝ) 1 = Icc 0 (1 / 2) ∪ Ioc (1 / 2) 1 := by
      ext x
      simp only [mem_Icc, mem_union, mem_Ioc]
      constructor
      · rintro ⟨hx, h1⟩
        rcases le_or_gt x (1 / 2) with h | h
        · exact Or.inl ⟨hx, h⟩
        · exact Or.inr ⟨h, h1⟩
      · rintro (⟨hx, hh⟩ | ⟨hh, h1⟩) <;> constructor <;> linarith
    rw [hset, measureReal_union]
    · exact disjoint_left.mpr (fun x hx hx' => (not_lt_of_ge hx.2) hx'.1)
    · exact measurableSet_Ioc
  have hgap := Q140 hv
  change Q13 / (Real.sqrt (v : ℝ)) ^ 3 ≤ μ.real (Icc 0 1) - μ.real (Icc 1 2)
  rw [hsplit]
  dsimp [μ] at *
  linarith

end N0

namespace N0

open MeasureTheory ProbabilityTheory Set Real
open scoped NNReal ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ}

def Q18 (B : ℝ≥0 → Ω → ℝ) (s T : ℝ≥0) (a l u : ℝ) : Set Ω :=
  {ω | (∀ t ∈ Icc s T, a ≤ B t ω) ∧ B T ω ∈ Icc l u}

def Q26 (times : ℕ → ℝ≥0) (T : ℝ≥0) (a l u : ℝ) :
    Set (ℝ≥0 → ℝ) := {f | (∀ k, a ≤ f (times k)) ∧ f T ∈ Icc l u}

lemma Q102 (times : ℕ → ℝ≥0) (T : ℝ≥0) (a l u : ℝ) :
    MeasurableSet (Q26 times T a l u) := by
  rw [show Q26 times T a l u =
    (⋂ k, {f : ℝ≥0 → ℝ | a ≤ f (times k)}) ∩ {f | f T ∈ Icc l u} by
      ext f
      simp [Q26]]
  exact (MeasurableSet.iInter fun k => measurableSet_le measurable_const
    (measurable_pi_apply (times k))).inter (measurable_pi_apply T measurableSet_Icc)

lemma Q30 {s T : ℝ≥0}
    (times : ℕ → Icc s T) (htimes : DenseRange times)
    (hcont : ∀ᵐ ω ∂P, Continuous (B · ω)) (a l u : ℝ) :
    (Q18 B s T a l u : Set Ω) =ᵐ[P]
      ((fun ω t => B t ω) ⁻¹' Q26 (fun k => (times k).val) T a l u : Set Ω) := by
  filter_upwards [hcont] with ω hc
  apply propext
  change ((∀ t ∈ Icc s T, a ≤ B t ω) ∧ B T ω ∈ Icc l u) ↔
    ((∀ k, a ≤ B (times k).val ω) ∧ B T ω ∈ Icc l u)
  constructor
  · intro h
    exact ⟨fun k => h.1 _ (times k).2, h.2⟩
  · intro h
    refine ⟨fun t ht => ?_, h.2⟩
    have hclosed : IsClosed {t : Icc s T | a ≤ B t.val ω} :=
      isClosed_le continuous_const (hc.comp continuous_subtype_val)
    exact htimes.induction_on (p := fun q : Icc s T => a ≤ B q.val ω) ⟨t, ht⟩ hclosed h.1

lemma Q116 (hB : IsBrownianReal B P) {T : ℝ≥0} (hT : 1 ≤ T) :
    Q13 / (Real.sqrt (T : ℝ)) ^ 3 ≤
      P.real (Q18 B 0 T (-1 / 2) 0 1) := by
  let G := Q18 B 0 T (-1 / 2) 0 1
  let E := Q74 B 1 (1 / 2) 1 2 T
  let A : Set Ω := {ω | B T ω ∈ Icc 0 1}
  let R : Set Ω := {ω | (-B T) ω ∈ Icc 1 2}
  have href : P E ≤ P R := by
    have h := Q111 hB (h := 1) (a := 1 / 2) (by norm_num) 1 2 T
    change P E ≤ _ at h
    convert h using 2
    ext ω
    simp only [R, Pi.neg_apply, mem_setOf_eq, mem_Icc, Q2]
    constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith
  have hG : A ⊆ E ∪ G := by
    intro ω hω
    by_cases h : ∀ t ∈ Icc (0 : ℝ≥0) T, -1 / 2 ≤ B t ω
    · exact Or.inr ⟨h, hω⟩
    · push Not at h
      obtain ⟨t, ht, hbelow⟩ := h
      change B T ω ∈ Icc (0 : ℝ) 1 at hω
      exact Or.inl ⟨⟨t, ht.2, by unfold Q2; linarith⟩,
        ⟨by unfold Q2; linarith [hω.1],
          by unfold Q2; linarith [hω.2]⟩⟩
  have hA : P.real A = (gaussianReal 0 T).real (Icc 0 1) :=
    (hB.toIsPreBrownianReal.hasLaw_eval T).measureReal_eq measurableSet_Icc
  have hNeg : HasLaw (-B T) (gaussianReal 0 T) P := by
    simpa only [neg_zero] using gaussianReal_neg (hB.toIsPreBrownianReal.hasLaw_eval T)
  have hR : P.real R = (gaussianReal 0 T).real (Icc 1 2) :=
    hNeg.measureReal_eq measurableSet_Icc
  have hsum := (measureReal_mono (μ := P) hG).trans (measureReal_union_le E G)
  have hcross : P.real E ≤ P.real R :=
    (ENNReal.toReal_le_toReal (measure_ne_top P E) (measure_ne_top P R)).2 href
  have hdiff := Q73 hT
  rw [← hA, ← hR] at hdiff
  change _ ≤ P.real G
  linarith

noncomputable def Q89 : ℝ := (gaussianReal 0 1).real (Icc 1 2)

lemma Q79 : 0 < Q89 := by
  apply ENNReal.toReal_pos _ (measure_ne_top _ _)
  intro h
  have hv := (gaussianReal_absolutelyContinuous' 0 (one_ne_zero : (1 : ℝ≥0) ≠ 0)) h
  rw [Real.volume_Icc, show (2 : ℝ) - 1 = 1 by norm_num, ENNReal.ofReal_one] at hv
  exact one_ne_zero hv

noncomputable def Q31 : ℝ := Q89 * Q13

lemma Q117 : 0 < Q31 :=
  mul_pos Q79 Q66

lemma Q143 (hB : IsBrownianReal B P) {T : ℝ≥0} (hT : 2 ≤ T) :
    Q31 / (Real.sqrt (T : ℝ)) ^ 3 ≤
      P.real (Q18 B 1 T (1 / 2) 1 3) := by
  let A : Set Ω := {ω | B 1 ω ∈ Icc 1 2}
  let R := T - 1
  let C := Q11 B 1
  let G := Q18 C 0 R (-1 / 2) 0 1
  have hR : 1 ≤ R := by
    dsimp [R]
    exact le_tsub_of_add_le_right (by rwa [show (1 : ℝ≥0) + 1 = 2 by norm_num])
  have hC : IsBrownianReal C P := hB.shift 1
  have hA : P.real A = Q89 :=
    (hB.toIsPreBrownianReal.hasLaw_eval 1).measureReal_eq measurableSet_Icc
  letI : Nonempty (Icc (0 : ℝ≥0) R) := ⟨⟨0, by simp⟩⟩
  let times := TopologicalSpace.denseSeq (Icc (0 : ℝ≥0) R)
  let CY := Q26 (fun k => (times k).val) R (-1 / 2) 0 1
  have hCY : MeasurableSet CY := Q102 _ _ _ _ _
  have hGae := Q30 times (TopologicalSpace.denseRange_denseSeq _) hC.cont
    (-1 / 2) 0 1
  have hAG : P.real (A ∩ G) = P.real A * P.real G := by
    let i : Iic (1 : ℝ≥0) := ⟨1, mem_Iic.mpr le_rfl⟩
    have hI : IndepFun (B 1) (fun ω t => C t ω) P :=
      (hB.toIsPreBrownianReal.indepFun_shift 1).symm.comp (measurable_pi_apply i) measurable_id
    have hmul := hI.measure_inter_preimage_eq_mul _ _ (measurableSet_Icc (a := (1 : ℝ)) (b := 2)) hCY
    change P (A ∩ ((fun ω t => C t ω) ⁻¹' CY)) = P A * P ((fun ω t => C t ω) ⁻¹' CY) at hmul
    have hae : ((A ∩ G) : Set Ω) =ᵐ[P] ((A ∩ ((fun ω t => C t ω) ⁻¹' CY)) : Set Ω) := by
      filter_upwards [hGae] with ω hω
      exact congrArg (fun p : Prop => (ω ∈ A) ∧ p) hω
    unfold Measure.real
    rw [measure_congr hae, hmul, ENNReal.toReal_mul, measure_congr hGae]
  have hSub : A ∩ G ⊆ Q18 B 1 T (1 / 2) 1 3 := by
    rintro ω ⟨hωA, hωG⟩
    change B 1 ω ∈ Icc (1 : ℝ) 2 at hωA
    change ((∀ t ∈ Icc (0 : ℝ≥0) R, -1 / 2 ≤ C t ω) ∧ C R ω ∈ Icc 0 1) at hωG
    constructor
    · intro t ht
      have hts : 1 + (t - 1) = t := add_tsub_cancel_of_le ht.1
      have h := hωG.1 (t - 1) ⟨zero_le, tsub_le_tsub_right ht.2 _⟩
      change -1 / 2 ≤ B (1 + (t - 1)) ω - B 1 ω at h
      rw [hts] at h
      linarith [hωA.1]
    · have hts : 1 + R = T := add_tsub_cancel_of_le ((by norm_num : (1 : ℝ≥0) ≤ 2).trans hT)
      have h := hωG.2
      change B (1 + R) ω - B 1 ω ∈ Icc (0 : ℝ) 1 at h
      rw [hts] at h
      exact ⟨by linarith [hωA.1, h.1], by linarith [hωA.2, h.2]⟩
  have hbound := Q116 hC hR
  have hs : 0 < Real.sqrt (R : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast (zero_lt_one.trans_le hR))
  have hs' : Real.sqrt (R : ℝ) ≤ Real.sqrt (T : ℝ) :=
    Real.sqrt_le_sqrt (by exact_mod_cast (show R ≤ T from tsub_le_self))
  calc
    _ ≤ Q89 * (Q13 / (Real.sqrt (R : ℝ)) ^ 3) := by
      unfold Q31
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left Q66.le
        (pow_pos hs _) (pow_le_pow_left₀ hs.le hs' _)) Q79.le
    _ ≤ P.real (A ∩ G) := by
      rw [hAG, hA]
      exact mul_le_mul_of_nonneg_left hbound Q79.le
    _ ≤ _ := measureReal_mono hSub

end N0

namespace N0

open MeasureTheory ProbabilityTheory Set Real
open scoped NNReal ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ}

noncomputable def Q28 (t T : ℝ≥0) : ℝ := (t : ℝ) / (T : ℝ)

noncomputable def Q34 (B : ℝ≥0 → Ω → ℝ) (T t : ℝ≥0) (ω : Ω) : ℝ :=
  B t ω - Q28 t T * B T ω

lemma Q54 (hB : IsPreBrownianReal B P) (T t : ℝ≥0) :
    AEMeasurable (Q34 B T t) P :=
  (hB.aemeasurable _).sub (aemeasurable_const.mul (hB.aemeasurable _))

lemma Q80 (hB : IsPreBrownianReal B P) {T : ℝ≥0}
    (hT : T ≠ 0) {t : ℕ → ℝ≥0} (ht : ∀ k, t k ≤ T) :
    IndepFun (fun ω k => Q34 B T (t k) ω) (B T) P := by
  let Y : Unit → Ω → ℝ := fun _ => B T
  have hJoint : IsGaussianProcess (Sum.elim (fun k => Q34 B T (t k)) Y) P := by
    apply hB.isGaussianProcess.of_isGaussianProcess
    intro i
    cases i with
    | inl j =>
      refine ⟨{t j, T},
        { toFun v := v ⟨t j, by simp⟩ - Q28 (t j) T * v ⟨T, by simp⟩
          map_add' x y := by simp; ring
          map_smul' c x := by simp; ring }, fun _ => rfl⟩
    | inr u =>
      exact ⟨{T},
        { toFun v := v ⟨T, by simp⟩
          map_add' _ _ := rfl
          map_smul' _ _ := rfl }, fun _ => rfl⟩
  have hIndep := hJoint.indepFun_of_covariance_eq_zero
    (fun j => Q54 hB T (t j)) (fun _ => hB.aemeasurable _)
    (fun j _ => by
      have hne : (T : ℝ) ≠ 0 := by exact_mod_cast hT
      change cov[fun ω => B (t j) ω - Q28 (t j) T * B T ω, B T; P] = 0
      rw [covariance_fun_sub_left, covariance_const_mul_left, hB.covariance_eval,
        hB.covariance_eval, min_eq_left (ht j), min_self]
      · unfold Q28
        field_simp
        <;> ring
      all_goals
        first
        | exact (hB.isGaussianProcess.hasGaussianLaw_eval _).memLp_two
        | exact (hB.isGaussianProcess.hasGaussianLaw_eval _).memLp_two.const_mul _)
  exact hIndep.comp measurable_id (measurable_pi_apply ())

lemma Q90 (hB : IsBrownianReal B P) (d : ℝ) :
    ∀ᵐ ω ∂P, Continuous (Q0 B d · ω) :=
  hB.cont.mono (fun _ h => h.sub (continuous_const.mul NNReal.continuous_coe))

lemma Q96 (hB : IsBrownianReal B P) {T : ℝ≥0} (hT : 1 ≤ T)
    {d : ℝ} (hd : 0 ≤ d) :
    Q9 (-d) T 3 * P (Q18 B 1 T (1 / 2) 1 3) ≤
      P (Q18 (Q0 B d) 1 T (1 / 2) 1 3) := by
  letI : Nonempty (Icc (1 : ℝ≥0) T) := ⟨⟨1, mem_Icc.mpr ⟨le_rfl, hT⟩⟩⟩
  let times := TopologicalSpace.denseSeq (Icc (1 : ℝ≥0) T)
  let t (k : ℕ) := (times k).val
  let V (ω : Ω) (k : ℕ) := Q34 B T (t k) ω
  let X := B T
  let Xd := Q0 B d T
  let A : Set ((ℕ → ℝ) × ℝ) :=
    {z | (∀ k, 1 / 2 ≤ z.1 k + Q28 (t k) T * z.2) ∧ z.2 ∈ Icc 1 3}
  have hT0 : T ≠ 0 := (zero_lt_one.trans_le hT).ne'
  have hV : AEMeasurable V P :=
    aemeasurable_pi_lambda _ (fun k => Q54 hB.toIsPreBrownianReal T (t k))
  have hX : AEMeasurable X P := hB.toIsPreBrownianReal.aemeasurable _
  have hXd : AEMeasurable Xd P := hX.sub aemeasurable_const
  have hA : MeasurableSet A := by
    rw [show A = (⋂ k, {z : (ℕ → ℝ) × ℝ |
        1 / 2 ≤ z.1 k + Q28 (t k) T * z.2}) ∩ {z | z.2 ∈ Icc 1 3} by
          ext z
          simp [A]]
    exact (MeasurableSet.iInter fun k => measurableSet_le measurable_const
      (((measurable_pi_apply k).comp measurable_fst).add
        (measurable_const.mul measurable_snd))).inter (measurable_snd measurableSet_Icc)
  have hIndep : IndepFun V X P := Q80
    hB.toIsPreBrownianReal hT0 (fun k => (times k).property.2)
  have hIndepD : IndepFun V Xd P :=
    hIndep.comp measurable_id (measurable_id.sub_const (d * (T : ℝ)))
  have hXlaw : HasLaw X (gaussianReal 0 T) P := hB.toIsPreBrownianReal.hasLaw_eval T
  have hXdlaw : HasLaw Xd (gaussianReal (-d * (T : ℝ)) T) P := by
    have heq : Xd = fun ω => X ω + -(d * (T : ℝ)) := funext fun _ => sub_eq_add_neg _ _
    rw [heq]
    simpa only [zero_add, neg_mul] using gaussianReal_add_const hXlaw (-(d * (T : ℝ)))
  have hMap : P.map (fun ω => (V ω, X ω)) = (P.map V).prod (gaussianReal 0 T) := by
    rw [hIndep.map_prod_eq_prod_map_map hV hX, hXlaw.map_eq]
  have hMapD : P.map (fun ω => (V ω, Xd ω)) = (P.map V).prod (gaussianReal (-d * (T : ℝ)) T) := by
    rw [hIndepD.map_prod_eq_prod_map_map hV hXd, hXdlaw.map_eq]
  have hPre : (fun ω => (V ω, X ω)) ⁻¹' A =
      (fun ω t => B t ω) ⁻¹' Q26 t T (1 / 2) 1 3 := by
    ext ω
    simp [A, V, X, Q34, Q26]
  have hCancel (k : ℕ) (ω : Ω) : V ω k + Q28 (t k) T * Xd ω = Q0 B d (t k) ω := by
    have hne : (T : ℝ) ≠ 0 := by exact_mod_cast hT0
    simp only [V, Q34, Q28, Xd, Q0]
    field_simp
    <;> ring
  have hPreD : (fun ω => (V ω, Xd ω)) ⁻¹' A =
      (fun ω t => Q0 B d t ω) ⁻¹' Q26 t T (1 / 2) 1 3 := by
    ext ω
    change ((∀ k, 1 / 2 ≤ V ω k + Q28 (t k) T * Xd ω) ∧ Xd ω ∈ Icc 1 3) ↔ _
    simp_rw [hCancel]
    rfl
  have hMain : (P.map V).prod (gaussianReal 0 T) A = P (Q18 B 1 T (1 / 2) 1 3) := by
    rw [← hMap, Measure.map_apply_of_aemeasurable (hV.prodMk hX) hA, hPre]
    exact (measure_congr (Q30 times (TopologicalSpace.denseRange_denseSeq _)
      hB.cont (1 / 2) 1 3)).symm
  have hDrift : (P.map V).prod (gaussianReal (-d * (T : ℝ)) T) A =
      P (Q18 (Q0 B d) 1 T (1 / 2) 1 3) := by
    rw [← hMapD, Measure.map_apply_of_aemeasurable (hV.prodMk hXd) hA, hPreD]
    exact (measure_congr (Q30 times (TopologicalSpace.denseRange_denseSeq _)
      (Q90 hB d) (1 / 2) 1 3)).symm
  have hbound := (Q65 (P.map V) hA hd (fun _ hz => hz.2) hT0).1
  rw [hMain, hDrift] at hbound
  exact hbound

noncomputable def Q48 (d : ℝ) : ℝ :=
  Q31 * Real.exp (-(3 * d))

lemma Q81 (d : ℝ) : 0 < Q48 d :=
  mul_pos Q117 (Real.exp_pos _)

lemma Q103 (hB : IsBrownianReal B P) {T : ℝ≥0} (hT : 2 ≤ T)
    {d : ℝ} (hd : 0 ≤ d) :
    Q48 d * Real.exp (-(d ^ 2 * (T : ℝ) / 2)) / (Real.sqrt (T : ℝ)) ^ 3 ≤
      P.real (Q18 (Q0 B d) 1 T (1 / 2) 1 3) := by
  have h1 : 1 ≤ T := (by norm_num : (1 : ℝ≥0) ≤ 2).trans hT
  have hL := Q96 hB h1 hd
  have hLR := ENNReal.toReal_mono (measure_ne_top P _) hL
  rw [ENNReal.toReal_mul, Q9, ENNReal.toReal_ofReal (Real.exp_nonneg _)] at hLR
  have he : Real.exp (-d * 3 - (-d) ^ 2 * (T : ℝ) / 2) =
      Real.exp (-(3 * d)) * Real.exp (-(d ^ 2 * (T : ℝ) / 2)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [he] at hLR
  have hc := Q143 hB hT
  unfold Measure.real at hc ⊢
  have hm := mul_le_mul_of_nonneg_left hc
    (mul_nonneg (Real.exp_nonneg (-(3 * d))) (Real.exp_nonneg (-(d ^ 2 * (T : ℝ) / 2))))
  refine le_trans ?_ (hm.trans hLR)
  unfold Q48
  ring_nf
  rfl

lemma Q91 (hB : IsBrownianReal B P) (T : ℝ≥0) :
    IsBrownianReal (Q12 B T) P where
  toIsPreBrownianReal := Q22 hB.toIsPreBrownianReal T
  cont := by
    filter_upwards [hB.cont] with ω h
    unfold Q12
    exact (h.comp (continuous_const.max continuous_id)).sub
      (h.comp (continuous_sub_left T))

end N0

namespace N0

open MeasureTheory ProbabilityTheory Set Real
open scoped NNReal ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {B C : ℝ≥0 → Ω → ℝ}

/-- A time whose height beats the other arm and this arm through the preceding unit. -/
def Q43 (B C : ℝ≥0 → Ω → ℝ) (d : ℝ) (T : ℝ≥0) : Set Ω :=
  Q18 (Q0 (Q12 B T) d) 1 T (1 / 2) 1 3 ∩ (Q33 C d (1 / 2))ᶜ

lemma Q112 (hB : IsBrownianReal B P)
    (hC : IsBrownianReal C P) (hBC : IndepFun (fun ω t => B t ω) (fun ω t => C t ω) P)
    {T : ℝ≥0} (hT : 1 ≤ T) (d : ℝ) :
    P.real (Q43 B C d T) =
      P.real (Q18 (Q0 (Q12 B T) d) 1 T (1 / 2) 1 3) *
        P.real (Q33 C d (1 / 2))ᶜ := by
  letI : Nonempty (Icc (1 : ℝ≥0) T) := ⟨⟨1, mem_Icc.mpr ⟨le_rfl, hT⟩⟩⟩
  let times := TopologicalSpace.denseSeq (Icc (1 : ℝ≥0) T)
  obtain ⟨S, hSc, hSd⟩ := TopologicalSpace.exists_countable_dense ℝ≥0
  let G := Q26 (fun k => (times k).val) T (1 / 2) 1 3
  let R := Q127 S d (1 / 2)
  let X (ω : Ω) (t : ℝ≥0) := Q0 (Q12 B T) d t ω
  let Y (ω : Ω) (t : ℝ≥0) := C t ω
  let F (x : ℝ≥0 → ℝ) (t : ℝ≥0) := x (max T t) - x (T - t) - d * (t : ℝ)
  let E := Q18 (Q0 (Q12 B T) d) 1 T (1 / 2) 1 3
  let H := Q33 C d (1 / 2)
  have hF : Measurable F := by
    apply measurable_pi_lambda
    intro t
    change Measurable (fun x : ℝ≥0 → ℝ => x (max T t) - x (T - t) - d * (t : ℝ))
    fun_prop
  have hI : IndepFun X Y P := hBC.comp hF measurable_id
  have hG : MeasurableSet G := Q102 _ _ _ _ _
  have hR : MeasurableSet R := Q170 hSc _ _
  have hEae : E =ᵐ[P] X ⁻¹' G :=
    Q30 times (TopologicalSpace.denseRange_denseSeq _)
      (Q90 (Q91 hB T) d) (1 / 2) 1 3
  have hHae : Hᶜ =ᵐ[P] Y ⁻¹' Rᶜ := by
    filter_upwards [Q61 hC hSd d (1 / 2)] with ω hω
    exact congrArg Not hω
  have hBoth : (Q43 B C d T : Set Ω) =ᵐ[P] ((X ⁻¹' G ∩ Y ⁻¹' Rᶜ) : Set Ω) := by
    filter_upwards [hEae, hHae] with ω hω hω'
    exact congrArg₂ And hω hω'
  change P.real (Q43 B C d T) = P.real E * P.real Hᶜ
  unfold Measure.real
  rw [measure_congr hBoth, hI.measure_inter_preimage_eq_mul G Rᶜ hG hR.compl, ENNReal.toReal_mul]
  exact congrArg₂ (fun a b : ℝ≥0∞ => a.toReal * b.toReal)
    (measure_congr hEae).symm (measure_congr hHae).symm

noncomputable def Q38 (d : ℝ) : ℝ :=
  Q48 d * (1 - Real.exp (-d))

lemma Q110 {d : ℝ} (hd : 0 < d) : 0 < Q38 d := by
  apply mul_pos (Q81 d)
  exact sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hd))

lemma Q164 (hB : IsBrownianReal B P)
    (hC : IsBrownianReal C P) (hBC : IndepFun (fun ω t => B t ω) (fun ω t => C t ω) P)
    {T : ℝ≥0} (hT : 2 ≤ T) {d : ℝ} (hd : 0 < d) :
    Q38 d * Real.exp (-(d ^ 2 * (T : ℝ) / 2)) / (Real.sqrt (T : ℝ)) ^ 3 ≤
      P.real (Q43 B C d T) := by
  let H := Q33 C d (1 / 2)
  have h1 : 1 ≤ T := (by norm_num : (1 : ℝ≥0) ≤ 2).trans hT
  rw [Q112 hB hC hBC h1]
  have hL := Q103 (Q91 hB T) hT hd.le
  have hU := Q92 hC hd (1 / 2)
  have hU' : P H ≤ ENNReal.ofReal (Real.exp (-d)) := by
    convert hU using 3 <;> ring
  have hUR := ENNReal.toReal_mono ENNReal.ofReal_ne_top hU'
  rw [ENNReal.toReal_ofReal (Real.exp_nonneg _)] at hUR
  change P.real H ≤ Real.exp (-d) at hUR
  have hCpl := measureReal_union_le (μ := P) H Hᶜ
  rw [union_compl_self, probReal_univ] at hCpl
  have hNR : 1 - Real.exp (-d) ≤ P.real Hᶜ := by linarith
  have hNP : 0 ≤ 1 - Real.exp (-d) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hd.le))
  have hPos := Q81 d
  have hprod := mul_le_mul hL hNR hNP (measureReal_nonneg (μ := P))
  refine le_trans ?_ hprod
  unfold Q38
  ring_nf
  rfl

lemma Q152 {T : ℝ≥0} {d : ℝ} {ω : Ω}
    (hω : ω ∈ Q43 B C d T) {t : ℝ≥0} (ht : t + 1 ≤ T) :
    Q0 B d t ω < Q0 B d T ω := by
  have hle : t ≤ T := (le_add_of_nonneg_right (zero_le : (0 : ℝ≥0) ≤ 1)).trans ht
  have hs : T - t ∈ Icc (1 : ℝ≥0) T :=
    ⟨le_tsub_of_add_le_right (by simpa only [add_comm] using ht), tsub_le_self⟩
  have h := hω.1.1 _ hs
  rw [Q17 B d hs.2 ω, tsub_tsub_cancel_of_le hle] at h
  linarith

lemma Q144 {T : ℝ≥0} {d : ℝ} {ω : Ω}
    (hω : ω ∈ Q43 B C d T) (hzero : B 0 ω = 0) (t : ℝ≥0) :
    Q0 C d t ω < Q0 B d T ω := by
  have hH : ¬ ∃ s, (1 / 2 : ℝ) < Q0 C d s ω := hω.2
  have hsmall : Q0 C d t ω ≤ 1 / 2 := le_of_not_gt fun ht => hH ⟨t, ht⟩
  have hT := hω.1.2.1
  rw [Q17 B d le_rfl ω, tsub_self] at hT
  simp only [Q0, hzero, NNReal.coe_zero, mul_zero, sub_zero] at hT
  change _ < B T ω - d * ↑T
  linarith

end N0

namespace N0

open MeasureTheory ProbabilityTheory Set Real
open scoped NNReal ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ}

def Q104 (n : ℕ) (d y : ℝ) : Set (Set.Iic (n : ℝ≥0) → ℝ) :=
  {f | ∀ j : Fin (n + 1),
    f ⟨(n : ℝ≥0) - (j.val : ℝ≥0), mem_Iic.mpr tsub_le_self⟩ -
      d * (((n : ℝ≥0) - (j.val : ℝ≥0) : ℝ≥0) : ℝ)
      ≤ f ⟨n, mem_Iic.mpr le_rfl⟩ - d * (n : ℝ) + y}

def Q52 (B : ℝ≥0 → Ω → ℝ) (n : ℕ) (d y : ℝ) : Set Ω :=
  Q3 B (n : ℝ≥0) ⁻¹' Q104 n d y

lemma Q171 {n : ℕ} {d y : ℝ} {ω : Ω} :
    ω ∈ Q52 B n d y ↔ ∀ j : Fin (n + 1),
      Q0 B d ((n : ℝ≥0) - (j.val : ℝ≥0)) ω ≤ Q0 B d (n : ℝ≥0) ω + y := by
  simp only [Q52, mem_preimage, Q104, mem_ofPred_eq, Q3,
    Q0, NNReal.coe_natCast]

lemma Q175 (n : ℕ) (d y : ℝ) : MeasurableSet (Q104 n d y) := by
  rw [show Q104 n d y = ⋂ j : Fin (n + 1), {f : Set.Iic (n : ℝ≥0) → ℝ |
    f ⟨(n : ℝ≥0) - (j.val : ℝ≥0), mem_Iic.mpr tsub_le_self⟩ -
      d * (((n : ℝ≥0) - (j.val : ℝ≥0) : ℝ≥0) : ℝ)
      ≤ f ⟨n, mem_Iic.mpr le_rfl⟩ - d * (n : ℝ) + y} by ext f; simp [Q104]]
  exact MeasurableSet.iInter fun _ =>
    measurableSet_le ((measurable_pi_apply _).sub_const _) (((measurable_pi_apply _).sub_const _).add_const _)

lemma Q159 (B : ℝ≥0 → Ω → ℝ) (n : ℕ) (d y : ℝ) :
    Q52 B n d y = survives (Q0 (Q12 B (n : ℝ≥0)) d) n y := by
  ext ω
  rw [Q171]
  change _ ↔ ∀ j : Fin (n + 1), -y ≤ Q0 (Q12 B (n : ℝ≥0)) d (j.val : ℝ≥0) ω
  apply forall_congr'
  intro j
  have hj : (j.val : ℝ≥0) ≤ (n : ℝ≥0) := by exact_mod_cast (show j.val ≤ n by omega)
  rw [Q17 B d hj ω]
  constructor <;> intro h <;> linarith

lemma Q131 (B : ℝ≥0 → Ω → ℝ) (d : ℝ)
    {s t : ℝ≥0} (h : s ≤ t) (ω : Ω) :
    Q0 (Q11 B s) d (t - s) ω =
      Q0 B d t ω - Q0 B d s ω := by
  have ht : s + (t - s) = t := by rw [add_comm, tsub_add_cancel_of_le h]
  simp only [Q0, Q11, ht, NNReal.coe_sub h]
  ring

def Q36 (B : ℝ≥0 → Ω → ℝ) (d : ℝ) (n : ℕ) : Set Ω :=
  {ω | ∃ t : ℝ≥0, (n : ℝ≥0) ≤ t ∧
    ∀ j : Fin (n + 1), Q0 B d (j.val : ℝ≥0) ω ≤ Q0 B d t ω}

lemma Q132 (B : ℝ≥0 → Ω → ℝ) (d : ℝ) (n : ℕ) :
    Q36 B d n ⊆ ⋃ k : ℕ,
      Q52 B n d ((k : ℝ) + 1) ∩ Q33 (Q11 B (n : ℝ≥0)) d ((k : ℝ) - 1) := by
  classical
  intro ω hω
  obtain ⟨t, ht, htd⟩ := hω
  let v (j : Fin (n + 1)) := Q0 B d ((n : ℝ≥0) - (j.val : ℝ≥0)) ω -
    Q0 B d (n : ℝ≥0) ω
  let G : ℝ := Finset.univ.sup' Finset.univ_nonempty v
  have hG (j : Fin (n + 1)) : v j ≤ G := Finset.le_sup' v (Finset.mem_univ j)
  have h0 : 0 ≤ G := by simpa [v] using hG (0 : Fin (n + 1))
  let k := ⌊G⌋₊
  have hk₁ : (k : ℝ) ≤ G := Nat.floor_le h0
  have hk₂ : G < (k : ℝ) + 1 := Nat.lt_floor_add_one G
  apply mem_iUnion.mpr
  refine ⟨k, Q171.mpr ?_, ?_⟩
  · intro j
    have h := (hG j).trans hk₂.le
    dsimp [v] at h
    linarith
  · refine ⟨t - (n : ℝ≥0), ?_⟩
    rw [Q131 B d ht ω]
    have hG' : G ≤ Q0 B d t ω - Q0 B d (n : ℝ≥0) ω := by
      apply Finset.sup'_le
      intro j _
      have hj : j.val ≤ n := by omega
      let i : Fin (n + 1) := ⟨n - j.val, by omega⟩
      exact sub_le_sub_right (by simpa [i, Q78 hj] using htd i) _
    linarith [hk₁.trans hG']

lemma Q153 (hB : IsBrownianReal B P) (n : ℕ) (d y z : ℝ) :
    P (Q52 B n d y ∩ Q33 (Q11 B (n : ℝ≥0)) d z) =
      P (Q52 B n d y) * P (Q33 (Q11 B (n : ℝ≥0)) d z) := by
  obtain ⟨S, hSc, hSd⟩ := TopologicalSpace.exists_countable_dense ℝ≥0
  let C (ω : Ω) (t : ℝ≥0) := Q11 B (n : ℝ≥0) t ω
  have hC : IsBrownianReal (Q11 B (n : ℝ≥0)) P := hB.shift _
  have hAE := Q61 hC hSd d z
  have hinter : ((Q52 B n d y ∩ Q33 (Q11 B (n : ℝ≥0)) d z) : Set Ω) =ᵐ[P]
      ((Q52 B n d y ∩ (C ⁻¹' Q127 S d z)) : Set Ω) := by
    filter_upwards [hAE] with ω hω
    change (_ ∧ ω ∈ Q33 _ d z) = (_ ∧ ω ∈ C ⁻¹' Q127 S d z)
    exact congrArg (fun p : Prop => (ω ∈ Q52 B n d y) ∧ p) hω
  have hIndep : IndepFun (Q3 B (n : ℝ≥0)) C P :=
    (hB.toIsPreBrownianReal.indepFun_shift (n : ℝ≥0)).symm
  rw [measure_congr hinter, Q52, hIndep.measure_inter_preimage_eq_mul _ _
    (Q175 n d y) (Q170 hSc d z)]
  rw [measure_congr hAE]

noncomputable def Q21 (d : ℝ) : ℝ :=
  2 * Q6 d * Real.exp (3 * d) * (∑' k, Q5 d k)

lemma Q133 (hB : IsBrownianReal B P) {n : ℕ} (hn : 1 ≤ n) {d : ℝ} (hd : 0 < d) :
    P.real (Q36 B d n) ≤ Q21 d * Real.exp (-(d ^ 2 * (n : ℝ) / 2)) /
      (Real.sqrt ((n : ℝ) + 1)) ^ 3 := by
  let U := 2 * Q6 d * Real.exp (3 * d) *
    Real.exp (-(d ^ 2 * (n : ℝ) / 2)) / (Real.sqrt ((n : ℝ) + 1)) ^ 3
  let E (k : ℕ) := Q52 B n d ((k : ℝ) + 1) ∩ Q33 (Q11 B (n : ℝ≥0)) d ((k : ℝ) - 1)
  have hC := Q23 hd
  have hU : 0 ≤ U := by unfold U; positivity
  have hEach (k : ℕ) : P (E k) ≤ ENNReal.ofReal (U * Q5 d k) := by
    let y := (k : ℝ) + 1
    let z := (k : ℝ) - 1
    let L := Q6 d * (1 + y) * Real.exp (d * y - d ^ 2 * (n : ℝ) / 2) /
      (Real.sqrt ((n : ℝ) + 1)) ^ 3
    have hL : 0 ≤ L := by unfold L y; positivity
    have hG : P (Q52 B n d y) ≤ ENNReal.ofReal L := by
      apply (ENNReal.toReal_le_toReal (measure_ne_top P _) ENNReal.ofReal_ne_top).1
      rw [ENNReal.toReal_ofReal hL, Q159]
      exact Q87 (Q22 hB.toIsPreBrownianReal _) hn hd
        (by unfold y; positivity)
    have hF := Q92 (show IsBrownianReal (Q11 B (n : ℝ≥0)) P from hB.shift _) hd z
    change P (Q52 B n d y ∩ Q33 (Q11 B (n : ℝ≥0)) d z) ≤ _
    rw [Q153 hB]
    calc
      _ ≤ ENNReal.ofReal L * ENNReal.ofReal (Real.exp (-(2 * d * z))) := by gcongr
      _ ≤ _ := by
        rw [← ENNReal.ofReal_mul hL]
        apply ENNReal.ofReal_le_ofReal
        have hExp : Real.exp (d * y - d ^ 2 * (n : ℝ) / 2) * Real.exp (-(2 * d * z)) =
            Real.exp (3 * d) * Real.exp (-(d ^ 2 * (n : ℝ) / 2)) * Real.exp (-d * (k : ℝ)) := by
          rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
          congr 1
          unfold y z
          ring
        have hlin : (1 + y) ≤ 2 * (1 + (k : ℝ)) := by unfold y; linarith [Nat.cast_nonneg (α := ℝ) k]
        have hprod := mul_le_mul_of_nonneg_right hlin
          (show 0 ≤ Q6 d * Real.exp (3 * d) *
            Real.exp (-(d ^ 2 * (n : ℝ) / 2)) * Real.exp (-d * (k : ℝ)) /
              (Real.sqrt ((n : ℝ) + 1)) ^ 3 by positivity)
        unfold L U Q5
        rw [show Q6 d * (1 + y) * Real.exp (d * y - d ^ 2 * (n : ℝ) / 2) /
              (Real.sqrt ((n : ℝ) + 1)) ^ 3 * Real.exp (-(2 * d * z)) =
            (1 + y) * (Q6 d *
              (Real.exp (d * y - d ^ 2 * (n : ℝ) / 2) * Real.exp (-(2 * d * z))) /
              (Real.sqrt ((n : ℝ) + 1)) ^ 3) by ring, hExp]
        convert hprod using 1 <;> first | rfl | ring
  have hSummable : Summable (fun k => U * Q5 d k) := (Q19 hd).mul_left U
  have hM : P (Q36 B d n) ≤ ENNReal.ofReal (U * ∑' k, Q5 d k) := by
    calc
      _ ≤ P (⋃ k : ℕ, E k) := measure_mono (Q132 B d n)
      _ ≤ ∑' k, P (E k) := measure_iUnion_le _
      _ ≤ ∑' k, ENNReal.ofReal (U * Q5 d k) := ENNReal.tsum_le_tsum hEach
      _ = _ := by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => mul_nonneg hU (Q25 d k)) hSummable,
          (Q19 hd).tsum_mul_left]
  have hNonneg : 0 ≤ U * ∑' k, Q5 d k := mul_nonneg hU (tsum_nonneg (Q25 d))
  have hReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hM
  rw [ENNReal.toReal_ofReal hNonneg] at hReal
  refine hReal.trans_eq ?_
  unfold U Q21
  ring

end N0

namespace N0

open MeasureTheory ProbabilityTheory Set Real
open scoped NNReal ENNReal

noncomputable def decay (d x : ℝ) : ℝ := Real.exp (-(d ^ 2 * x / 2))

lemma Q39 (d x : ℝ) : 0 < decay d x := Real.exp_pos _

lemma Q176 (d x y : ℝ) : decay d (x + y) = decay d x * decay d y := by
  unfold decay
  rw [← Real.exp_add]
  congr 1
  ring

lemma Q118 (d : ℝ) : Antitone (decay d) := by
  intro x y hxy
  apply Real.exp_le_exp.mpr
  linarith [mul_le_mul_of_nonneg_left hxy (sq_nonneg d)]

lemma Q172 {d x : ℝ} (hd : 0 < d) (hx : 0 < x) : decay d x < 1 := by
  apply Real.exp_lt_one_iff.mpr
  exact neg_neg_of_pos (div_pos (mul_pos (pow_pos hd _) hx) (by norm_num))

lemma Q189 (d x : ℝ) (n : ℕ) : decay d ((n : ℝ) * x) = decay d x ^ n := by
  unfold decay
  rw [← Real.exp_nat_mul]
  congr 1
  ring

noncomputable def Q7 (d x : ℝ) : ℝ := decay d x / (Real.sqrt (x + 1)) ^ 3

lemma Q134 (d : ℝ) {x : ℝ} (hx : 0 ≤ x) : 0 < Q7 d x :=
  div_pos (Q39 d x) (pow_pos (Real.sqrt_pos.mpr (by linarith)) _)

lemma Q119 (d : ℝ) {x b : ℝ} (hx : 0 ≤ x) (hb : 0 ≤ b) :
    Q7 d (x + b) ≤ decay d b * Q7 d x := by
  have h := Real.sqrt_le_sqrt (show x + 1 ≤ (x + b) + 1 by linarith)
  unfold Q7
  rw [add_comm x b, Q176, mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ (Q39 d b).le
  apply div_le_div_of_nonneg_left (Q39 d x).le
  · exact pow_pos (Real.sqrt_pos.mpr (by linarith)) _
  · rw [add_comm b x]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) h _

lemma Q93 (d : ℝ) {x : ℝ} (hx : 1 ≤ x) :
    Q7 d (⌊x⌋₊ : ℝ) ≤ (8 * decay d (-1)) * Q7 d x := by
  let n : ℝ := (⌊x⌋₊ : ℕ)
  have hn0 : 0 ≤ n := by unfold n; positivity
  have hn1 : 1 ≤ n := by
    have h : 1 ≤ ⌊x⌋₊ := (Nat.le_floor_iff (by linarith : 0 ≤ x)).2 (by simpa using hx)
    change (1 : ℝ) ≤ (⌊x⌋₊ : ℝ)
    exact_mod_cast h
  have hn : x - 1 ≤ n := by linarith [Nat.lt_floor_add_one x]
  have hExp : decay d n ≤ decay d (-1) * decay d x := by
    rw [← Q176]
    exact Q118 d (by linarith)
  have hD : Real.sqrt (x + 1) ≤ 2 * Real.sqrt (n + 1) := by
    rw [Real.sqrt_le_iff]
    constructor
    · positivity
    · rw [mul_pow, Real.sq_sqrt (by linarith : 0 ≤ n + 1)]
      nlinarith
  have hD' : (Real.sqrt (x + 1)) ^ 3 ≤ 8 * (Real.sqrt (n + 1)) ^ 3 := by
    have h := pow_le_pow_left₀ (Real.sqrt_nonneg _) hD 3
    calc
      _ ≤ (2 * Real.sqrt (n + 1)) ^ 3 := h
      _ = _ := by ring
  have hp : 0 < (Real.sqrt (n + 1)) ^ 3 := by positivity
  have hq : 0 < (Real.sqrt (x + 1)) ^ 3 := by
    exact pow_pos (Real.sqrt_pos.mpr (by linarith)) _
  change decay d n / (Real.sqrt (n + 1)) ^ 3 ≤ (8 * decay d (-1)) *
    (decay d x / (Real.sqrt (x + 1)) ^ 3)
  rw [← mul_div_assoc, div_le_div_iff₀ hp hq]
  calc
    _ ≤ (decay d (-1) * decay d x) * (8 * (Real.sqrt (n + 1)) ^ 3) :=
      mul_le_mul hExp hD' hq.le (mul_nonneg (Q39 _ _).le (Q39 _ _).le)
    _ = _ := by ring

lemma Q154 (d : ℝ) {x : ℝ} (hx : 1 ≤ x) :
    (decay d 2 / 8) * Q7 d x ≤
      decay d ((⌊x⌋₊ : ℝ) + 2) / (Real.sqrt ((⌊x⌋₊ : ℝ) + 2)) ^ 3 := by
  let n : ℝ := (⌊x⌋₊ : ℕ) + 2
  have hn : n ≤ x + 2 := by
    dsimp [n]
    linarith only [Nat.floor_le (by linarith : 0 ≤ x)]
  have hn0 : 0 < n := by unfold n; positivity
  have hExp : decay d 2 * decay d x ≤ decay d n := by
    rw [← Q176, add_comm]
    exact Q118 d hn
  have hD : Real.sqrt n ≤ 2 * Real.sqrt (x + 1) := by
    rw [Real.sqrt_le_iff]
    constructor
    · positivity
    · rw [mul_pow, Real.sq_sqrt (by linarith : 0 ≤ x + 1)]
      nlinarith
  have hD' : (Real.sqrt n) ^ 3 ≤ 8 * (Real.sqrt (x + 1)) ^ 3 := by
    calc
      _ ≤ (2 * Real.sqrt (x + 1)) ^ 3 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hD _
      _ = _ := by ring
  have hp : 0 < (Real.sqrt (x + 1)) ^ 3 := pow_pos (Real.sqrt_pos.mpr (by linarith)) _
  have hq : 0 < (Real.sqrt n) ^ 3 := by positivity
  change (decay d 2 / 8) * (decay d x / (Real.sqrt (x + 1)) ^ 3) ≤ decay d n / (Real.sqrt n) ^ 3
  rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos (by norm_num) hp) hq]
  exact mul_le_mul hExp hD' hq.le (Q39 _ _).le

noncomputable def Q49 (d : ℝ) : ℝ := Q6 d / (1 - decay d 1)

lemma Q82 {d : ℝ} (hd : 0 < d) : 0 < Q49 d :=
  div_pos (Q23 hd) (sub_pos.mpr (Q172 hd zero_lt_one))

lemma Q67 {d : ℝ} (hd : 0 < d) : 0 < Q21 d := by
  have h := (Q19 hd).tsum_pos (Q25 d) 0
    (by unfold Q5; positivity)
  unfold Q21
  exact mul_pos (mul_pos (mul_pos (by norm_num) (Q23 hd)) (Real.exp_pos _)) h

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ}

lemma Q165 (hB : IsPreBrownianReal B P) {m : ℕ} (hm : 1 ≤ m) {d : ℝ}
    (hd : 0 < d) :
    P.real (⋃ k : ℕ, Q45 B d (m + k)) ≤ Q49 d * Q7 d m := by
  let q := decay d 1
  let u := Q6 d * Q7 d m
  have hq₀ : 0 ≤ q := (Q39 _ _).le
  have hq₁ : q < 1 := Q172 hd zero_lt_one
  have hu : 0 ≤ u := mul_nonneg (Q23 hd).le (Q134 d (by positivity)).le
  have hs := summable_geometric_of_lt_one hq₀ hq₁
  have hEach (k : ℕ) : P (Q45 B d (m + k)) ≤ ENNReal.ofReal (u * q ^ k) := by
    apply (ENNReal.toReal_le_toReal (measure_ne_top P _) ENNReal.ofReal_ne_top).1
    rw [ENNReal.toReal_ofReal (mul_nonneg hu (pow_nonneg hq₀ _))]
    have h : P.real (Q45 B d (m + k)) ≤
        Q6 d * Q7 d ((m + k : ℕ) : ℝ) := by
      simpa only [Q7, decay, mul_div_assoc] using Q157 hB (n := m + k) (by omega) hd
    refine h.trans ?_
    have hshift := Q119 d (x := (m : ℝ)) (b := (k : ℝ)) (by positivity) (by positivity)
    have hqk : decay d (k : ℝ) = q ^ k := by simpa only [q, mul_one] using Q189 d 1 k
    rw [hqk] at hshift
    have hb := mul_le_mul_of_nonneg_left hshift (Q23 hd).le
    rw [Nat.cast_add]
    refine hb.trans_eq ?_
    unfold u
    ring
  have hM := (measure_iUnion_le (μ := P) (fun k : ℕ => Q45 B d (m + k))).trans
    (ENNReal.tsum_le_tsum hEach)
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => mul_nonneg hu (pow_nonneg hq₀ k)) (hs.mul_left u),
    hs.tsum_mul_left, tsum_geometric_of_lt_one hq₀ hq₁] at hM
  have hR := ENNReal.toReal_mono ENNReal.ofReal_ne_top hM
  rw [ENNReal.toReal_ofReal (mul_nonneg hu (inv_nonneg.mpr (sub_nonneg.mpr hq₁.le)))] at hR
  refine hR.trans_eq ?_
  unfold u q Q49
  ring

end N0

namespace N0

open MeasureTheory ProbabilityTheory Set Real
open OMA.S_mo_142880 (height)
open scoped NNReal ENNReal

noncomputable def Q113 (d : ℝ) : ℝ := Q49 d * (8 * decay d (-1))
noncomputable def Q75 (d : ℝ) : ℝ := Q21 d * (8 * decay d (-1))
noncomputable def Q105 (d : ℝ) : ℝ := Q38 d * (decay d 2 / 8)

lemma Q177 {d : ℝ} (hd : 0 < d) : 0 < Q113 d :=
  mul_pos (Q82 hd) (mul_pos (by norm_num) (Q39 _ _))

lemma Q160 {d : ℝ} (hd : 0 < d) : 0 < Q75 d :=
  mul_pos (Q67 hd) (mul_pos (by norm_num) (Q39 _ _))

lemma Q182 {d : ℝ} (hd : 0 < d) : 0 < Q105 d :=
  mul_pos (Q110 hd) (div_pos (Q39 _ _) (by norm_num))

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

abbrev Q14 (B : ℝ → Ω → ℝ) (t : ℝ≥0) := B (t : ℝ)
abbrev Q24 (B : ℝ → Ω → ℝ) (t : ℝ≥0) := B (-(t : ℝ))

lemma Q40 (B : ℝ → Ω → ℝ) (d : ℝ) (t : ℝ≥0) (ω : Ω) :
    height B d (t : ℝ) ω = Q0 (Q14 B) d t ω := by
  simp [height, Q0, abs_of_nonneg t.coe_nonneg]

lemma Q183 (B : ℝ → Ω → ℝ) (d : ℝ) (t : ℝ≥0) (ω : Ω) :
    height B d (-(t : ℝ)) ω = Q0 (Q24 B) d t ω := by
  simp [height, Q0, abs_of_nonneg t.coe_nonneg]

lemma Q44 {A E : Set Ω} (h : A ≤ᵐ[P] E) : P.real A ≤ P.real E :=
  ENNReal.toReal_mono (measure_ne_top P E) (measure_mono_ae h)

lemma Q71 {B : ℝ → Ω → ℝ} {d : ℝ} {ω : Ω} {n : ℕ} {x z : ℝ}
    (hω : ω ∈ Q43 (Q14 B) (Q24 B) d (n : ℝ≥0))
    (hzero : B 0 ω = 0) (hcut : x + 1 < (n : ℝ)) (hz : z ≤ x) :
    height B d z ω < height B d (n : ℝ) ω := by
  rw [← NNReal.coe_natCast, Q40]
  by_cases hz0 : 0 ≤ z
  · let t : ℝ≥0 := ⟨z, hz0⟩
    have ht : t + 1 ≤ (n : ℝ≥0) := by
      norm_cast
      change z + 1 ≤ (n : ℝ)
      linarith
    change height B d (t : ℝ) ω < _
    rw [Q40]
    exact Q152 hω ht
  · let t : ℝ≥0 := ⟨-z, by linarith⟩
    rw [show z = -(t : ℝ) by change z = - -z; ring, Q183]
    exact Q144 hω hzero t

lemma Q120 {x : ℝ} (hx : 1 ≤ x) : 1 ≤ ⌊x⌋₊ :=
  (Nat.le_floor_iff (by linarith : 0 ≤ x)).2 (by simpa using hx)

lemma Q121 {B : ℝ → Ω → ℝ}
    (hB : IsBrownianReal (Q14 B) P) (hC : IsBrownianReal (Q24 B) P)
    (hBC : IndepFun (fun ω t => Q14 B t ω) (fun ω t => Q24 B t ω) P)
    {d : ℝ} (hd : 0 < d) {x : ℝ} (hx : 1 ≤ x) :
    Q105 d * Q7 d x ≤
        P.real (Q43 (Q14 B) (Q24 B) d ((⌊x⌋₊ + 2 : ℕ) : ℝ≥0)) := by
  let n := ⌊x⌋₊ + 2
  have h2 : (2 : ℝ≥0) ≤ (n : ℝ≥0) := by exact_mod_cast (show 2 ≤ n by omega)
  have h := Q164 hB hC hBC h2 hd
  simp only [NNReal.coe_natCast] at h
  refine le_trans ?_ h
  have hs := mul_le_mul_of_nonneg_left (Q154 d hx) (Q110 hd).le
  change (Q38 d * (decay d 2 / 8)) * Q7 d x ≤
    Q38 d * decay d (n : ℝ) / (Real.sqrt (n : ℝ)) ^ 3
  rw [show (n : ℝ) = (⌊x⌋₊ : ℝ) + 2 by simp [n]]
  simpa only [mul_assoc, mul_div_assoc] using hs

lemma Q122 {B : ℝ → Ω → ℝ}
    (hB : IsBrownianReal (Q14 B) P) (hC : IsBrownianReal (Q24 B) P)
    (hBC : IndepFun (fun ω t => Q14 B t ω) (fun ω t => Q24 B t ω) P)
    {d : ℝ} (hd : 0 < d) {x : ℝ} (hx : 1 ≤ x) {D : Ω → ℤ}
    (hD : ∀ᵐ ω ∂P, ∀ n : ℤ, height B d n ω ≤ height B d (D ω) ω) :
    Q105 d * Q7 d x ≤ P.real {ω | x < (D ω : ℝ)} := by
  let n := ⌊x⌋₊ + 2
  have hcut : x + 1 < (n : ℝ) := by
    dsimp [n]
    push_cast
    linarith [Nat.lt_floor_add_one x]
  refine (Q121 hB hC hBC hd hx).trans (Q44 ?_)
  filter_upwards [hB.toIsPreBrownianReal.eval_zero_ae_eq_zero, hD] with ω hzero hDω hω
  change x < (D ω : ℝ)
  by_contra! h
  have hlt := Q71 hω hzero hcut h
  exact (not_lt_of_ge (by simpa [n] using hDω (n : ℤ))) hlt

lemma Q106 {B : ℝ → Ω → ℝ}
    (hB : IsBrownianReal (Q14 B) P) (hC : IsBrownianReal (Q24 B) P)
    (hBC : IndepFun (fun ω t => Q14 B t ω) (fun ω t => Q24 B t ω) P)
    {d : ℝ} (hd : 0 < d) {x : ℝ} (hx : 1 ≤ x) {T : Ω → ℝ}
    (hT : ∀ᵐ ω ∂P, ∀ t : ℝ, height B d t ω ≤ height B d (T ω) ω) :
    Q105 d * Q7 d x ≤ P.real {ω | x < T ω} := by
  let n := ⌊x⌋₊ + 2
  have hcut : x + 1 < (n : ℝ) := by
    dsimp [n]
    push_cast
    linarith [Nat.lt_floor_add_one x]
  refine (Q121 hB hC hBC hd hx).trans (Q44 ?_)
  filter_upwards [hB.toIsPreBrownianReal.eval_zero_ae_eq_zero, hT] with ω hzero hTω hω
  change x < T ω
  by_contra! h
  exact (not_lt_of_ge (hTω (n : ℝ))) (Q71 hω hzero hcut h)

lemma Q123 {B : ℝ → Ω → ℝ}
    (hB : IsPreBrownianReal (Q14 B) P) {d : ℝ} (hd : 0 < d)
    {x : ℝ} (hx : 1 ≤ x) {D : Ω → ℤ}
    (hD : ∀ᵐ ω ∂P, ∀ n : ℤ, height B d n ω ≤ height B d (D ω) ω) :
    P.real {ω | x ≤ (D ω : ℝ)} ≤ Q113 d * Q7 d x := by
  let m := ⌊x⌋₊
  have hM : ({ω | x ≤ (D ω : ℝ)} : Set Ω) ≤ᵐ[P]
      ((⋃ k : ℕ, Q45 (Q14 B) d (m + k)) : Set Ω) := by
    filter_upwards [hD] with ω hDω hω
    change x ≤ (D ω : ℝ) at hω
    have hnonneg : (0 : ℝ) ≤ (D ω : ℝ) := by linarith
    let k := (D ω).toNat
    have hk : (k : ℤ) = D ω := Int.toNat_of_nonneg (by exact_mod_cast hnonneg)
    have hkR : (k : ℝ) = (D ω : ℝ) := by exact_mod_cast hk
    have hkm : m ≤ k := by
      have h : (m : ℝ) ≤ (k : ℝ) := by rw [hkR]; exact (Nat.floor_le (by linarith)).trans hω
      exact_mod_cast h
    apply mem_iUnion.mpr
    refine ⟨k - m, ?_⟩
    rw [show m + (k - m) = k by omega]
    intro j
    rw [← Q40, ← Q40, NNReal.coe_natCast, NNReal.coe_natCast, hkR]
    simpa using hDω (j.val : ℤ)
  refine (Q44 hM).trans ((Q165 hB (Q120 hx) hd).trans ?_)
  have h := mul_le_mul_of_nonneg_left (Q93 d hx) (Q82 hd).le
  simpa only [Q113, mul_assoc] using h

lemma Q107 {B : ℝ → Ω → ℝ}
    (hB : IsBrownianReal (Q14 B) P) {d : ℝ} (hd : 0 < d)
    {x : ℝ} (hx : 1 ≤ x) {T : Ω → ℝ}
    (hT : ∀ᵐ ω ∂P, ∀ t : ℝ, height B d t ω ≤ height B d (T ω) ω) :
    P.real {ω | x ≤ T ω} ≤ Q75 d * Q7 d x := by
  let m := ⌊x⌋₊
  have hM : ({ω | x ≤ T ω} : Set Ω) ≤ᵐ[P] (Q36 (Q14 B) d m : Set Ω) := by
    filter_upwards [hT] with ω hTω hω
    change x ≤ T ω at hω
    let t : ℝ≥0 := ⟨T ω, by linarith⟩
    have ht : (m : ℝ≥0) ≤ t := by exact_mod_cast (show (m : ℝ) ≤ T ω from
      (Nat.floor_le (by linarith)).trans hω)
    refine ⟨t, ht, ?_⟩
    intro j
    rw [← Q40, ← Q40, NNReal.coe_natCast]
    exact hTω _
  have hb : P.real (Q36 (Q14 B) d m) ≤
      Q21 d * Q7 d m := by
    simpa only [Q7, decay, mul_div_assoc] using Q133 hB (Q120 hx) hd
  refine (Q44 hM).trans (hb.trans ?_)
  have h := mul_le_mul_of_nonneg_left (Q93 d hx) (Q67 hd).le
  simpa only [Q75, mul_assoc] using h

end N0

namespace N0

open MeasureTheory ProbabilityTheory Set Real
open OMA.S_mo_142880 (height)
open scoped NNReal ENNReal

lemma Q135 (d : ℝ) {w r y : ℝ} (hw : 0 ≤ w) (hr : 0 ≤ r)
    (hy : w + r ≤ y) : Q7 d y ≤ decay d r * Q7 d w := by
  have h := Q119 d hw (show 0 ≤ y - w by linarith)
  rw [show w + (y - w) = y by ring] at h
  exact h.trans (mul_le_mul_of_nonneg_right (Q118 d (by linarith)) (Q134 d hw).le)

lemma Q184 {d U L : ℝ} (hd : 0 < d) (hU : 0 < U) (hL : 0 < L) :
    ∃ r : ℝ, 0 ≤ r ∧ U * decay d r ≤ L := by
  let r := 2 * (U / L) / d ^ 2
  refine ⟨r, by unfold r; positivity, ?_⟩
  have hfactor : d ^ 2 * r / 2 = U / L := by
    unfold r
    have hd0 : d ≠ 0 := hd.ne'
    field_simp
  have hle : U / L ≤ Real.exp (U / L) := by
    linarith [Real.add_one_le_exp (U / L)]
  have hmul := (div_le_iff₀ hL).mp hle
  rw [decay, hfactor, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
  linarith

lemma Q141 {d U L r w y : ℝ} (hU : 0 ≤ U) (hr : 0 ≤ r)
    (hdecay : U * decay d r ≤ L) (hw : 0 ≤ w) (hy : w + r ≤ y) :
    U * Q7 d y ≤ L * Q7 d w := calc
  _ ≤ U * (decay d r * Q7 d w) :=
    mul_le_mul_of_nonneg_left (Q135 d hw hr hy) hU
  _ = (U * decay d r) * Q7 d w := (mul_assoc ..).symm
  _ ≤ _ := mul_le_mul_of_nonneg_right hdecay (Q134 d hw).le

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- Upper and lower tail estimates at the same rate give a uniform additive shift. -/
lemma Q166 {d U V L r : ℝ} (hU : 0 ≤ U) (hV : 0 ≤ V) (hr : 0 ≤ r)
    (hUdecay : U * decay d r ≤ L) (hVdecay : V * decay d r ≤ L)
    {D T : Ω → ℝ} (hDM : AEMeasurable D P) (hTM : AEMeasurable T P)
    (hDR : ∀ y ≥ 1, P.real {ω | y ≤ D ω} ≤ U * Q7 d y)
    (hTR : ∀ y ≥ 1, L * Q7 d y ≤ P.real {ω | y < T ω})
    (hDL : ∀ y ≥ 1, L * Q7 d y ≤ P.real {ω | D ω ≤ -y})
    (hTL : ∀ y ≥ 1, P.real {ω | T ω ≤ -y} ≤ V * Q7 d y)
    (x : ℝ) : P {ω | x < D ω} ≤ P {ω | x < T ω + (2 * r + 2)} := by
  let b := 2 * r + 2
  change P {ω | x < D ω} ≤ P {ω | x < T ω + b}
  have hShift : {ω | x < T ω + b} = {ω | x - b < T ω} := by
    ext ω
    change (x < T ω + b) ↔ x - b < T ω
    exact sub_lt_iff_lt_add.symm
  rw [hShift]
  apply (ENNReal.toReal_le_toReal (measure_ne_top P _) (measure_ne_top P _)).mp
  change P.real {ω | x < D ω} ≤ P.real {ω | x - b < T ω}
  by_cases hx : x ≤ r + 1
  · let w := max 1 (-x)
    have hw : 1 ≤ w := le_max_left _ _
    have hwx : -x ≤ w := le_max_right _ _
    have hwy : w + r ≤ b - x := by
      have h : w ≤ b - x - r := max_le (by dsimp [b]; linarith) (by dsimp [b]; linarith)
      linarith
    have hy : 1 ≤ b - x := by linarith
    have hLeft : P.real {ω | T ω ≤ x - b} ≤ P.real {ω | D ω ≤ x} := calc
      _ ≤ V * Q7 d (b - x) := by
        simpa only [neg_sub] using hTL (b - x) hy
      _ ≤ L * Q7 d w := Q141 hV hr hVdecay (by linarith) hwy
      _ ≤ P.real {ω | D ω ≤ -w} := hDL w hw
      _ ≤ _ := measureReal_mono (by
        intro ω hω
        change D ω ≤ -w at hω
        change D ω ≤ x
        linarith)
    have hDc : ({ω | x < D ω} : Set Ω)ᶜ = {ω | D ω ≤ x} := by ext ω; simp
    have hTc : ({ω | x - b < T ω} : Set Ω)ᶜ = {ω | T ω ≤ x - b} := by ext ω; simp
    have hDn : NullMeasurableSet {ω | x < D ω} P :=
      hDM.nullMeasurableSet_preimage measurableSet_Ioi
    have hTn : NullMeasurableSet {ω | x - b < T ω} P :=
      hTM.nullMeasurableSet_preimage measurableSet_Ioi
    rw [← hDc, ← hTc, measureReal_compl₀ hTn, measureReal_compl₀ hDn] at hLeft
    linarith
  · let w := max 1 (x - b)
    have hw : 1 ≤ w := le_max_left _ _
    have hwx : x - b ≤ w := le_max_right _ _
    have hwy : w + r ≤ x := by
      have h : w ≤ x - r := max_le (by linarith) (by dsimp [b]; linarith)
      linarith
    have hy : 1 ≤ x := by linarith
    calc
      _ ≤ P.real {ω | x ≤ D ω} := measureReal_mono (by
        intro ω hω
        change x < D ω at hω
        exact hω.le)
      _ ≤ U * Q7 d x := hDR x hy
      _ ≤ L * Q7 d w := Q141 hU hr hUdecay (by linarith) hwy
      _ ≤ P.real {ω | w < T ω} := hTR w hw
      _ ≤ _ := measureReal_mono (by
        intro ω hω
        change w < T ω at hω
        exact lt_of_le_of_lt hwx hω)

lemma Q155 (B : ℝ → Ω → ℝ) (d t : ℝ) (ω : Ω) :
    height (fun s => B (-s)) d t ω = height B d (-t) ω := by simp [height]

lemma Q161 (d : ℝ) (hd : 0 < d) :
    ∃ b : ℝ, ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (B : ℝ → Ω → ℝ),
      IsBrownianReal (Q14 B) P → IsBrownianReal (Q24 B) P →
      IndepFun (fun ω t => Q14 B t ω) (fun ω t => Q24 B t ω) P →
      ∀ (D : Ω → ℤ) (T : Ω → ℝ), AEMeasurable D P → AEMeasurable T P →
      (∀ᵐ ω ∂P, ∀ n : ℤ, height B d n ω ≤ height B d (D ω) ω) →
      (∀ᵐ ω ∂P, ∀ t : ℝ, height B d t ω ≤ height B d (T ω) ω) →
      ∀ x : ℝ, P {ω | x < (D ω : ℝ)} ≤ P {ω | x < T ω + b} := by
  let U := Q113 d
  let V := Q75 d
  let L := Q105 d
  have hU : 0 < U := Q177 hd
  have hV : 0 < V := Q160 hd
  have hL : 0 < L := Q182 hd
  obtain ⟨r, hr, hdecay⟩ := Q184 hd (add_pos hU hV) hL
  refine ⟨2 * r + 2, ?_⟩
  intro Ω mΩ P hP B hB hC hBC D T hDM hTM hD hT x
  have hDR : ∀ y ≥ 1, P.real {ω | y ≤ (D ω : ℝ)} ≤ U * Q7 d y :=
    fun _ hy => Q123 hB.toIsPreBrownianReal hd hy hD
  have hTR : ∀ y ≥ 1, L * Q7 d y ≤ P.real {ω | y < T ω} :=
    fun _ hy => Q106 hB hC hBC hd hy hT
  let Br (s : ℝ) := B (-s)
  have hBrev : IsBrownianReal (Q14 Br) P := hC
  have hCrev : IsBrownianReal (Q24 Br) P := by
    change IsBrownianReal (fun t : ℝ≥0 => B (- -(t : ℝ))) P
    simpa only [neg_neg] using hB
  have hBCrev : IndepFun (fun ω t => Q14 Br t ω) (fun ω t => Q24 Br t ω) P := by
    simpa only [Br, Q14, Q24, neg_neg] using hBC.symm
  have hDrev : ∀ᵐ ω ∂P, ∀ n : ℤ, height Br d n ω ≤ height Br d (-D ω : ℤ) ω := by
    filter_upwards [hD] with ω hω n
    simpa only [Br, Q155, Int.cast_neg, neg_neg] using hω (-n)
  have hTrev : ∀ᵐ ω ∂P, ∀ t : ℝ, height Br d t ω ≤ height Br d (-T ω) ω := by
    filter_upwards [hT] with ω hω t
    simpa only [Br, Q155, neg_neg] using hω (-t)
  have hDL : ∀ y ≥ 1, L * Q7 d y ≤ P.real {ω | (D ω : ℝ) ≤ -y} := by
    intro y hy
    refine (Q122 hBrev hCrev hBCrev hd hy
      (D := fun ω => -D ω) hDrev).trans (measureReal_mono ?_)
    intro ω hω
    change y < ((-D ω : ℤ) : ℝ) at hω
    rw [Int.cast_neg] at hω
    change (D ω : ℝ) ≤ -y
    linarith
  have hTL : ∀ y ≥ 1, P.real {ω | T ω ≤ -y} ≤ V * Q7 d y := by
    intro y hy
    refine (measureReal_mono ?_).trans
      (Q107 hBrev hd hy (T := fun ω => -T ω) hTrev)
    intro ω hω
    change T ω ≤ -y at hω
    change y ≤ -T ω
    linarith
  have hUdecay : U * decay d r ≤ L :=
    (mul_le_mul_of_nonneg_right (by linarith : U ≤ U + V) (Q39 _ _).le).trans hdecay
  have hVdecay : V * decay d r ≤ L :=
    (mul_le_mul_of_nonneg_right (by linarith : V ≤ U + V) (Q39 _ _).le).trans hdecay
  have hCast : Measurable (fun n : ℤ => (n : ℝ)) := measurable_of_countable _
  have hDC : AEMeasurable (fun ω => (D ω : ℝ)) P := hCast.comp_aemeasurable hDM
  exact Q166 hU.le hV.le hr hUdecay hVdecay hDC hTM hDR hTR hDL hTL x

end N0

theorem OMA.solution : type_of% @OMA.S_mo_142880.main := by
  intro d hd
  obtain ⟨b, hb⟩ := N0.Q161 d hd
  refine ⟨1, b, by norm_num, ?_⟩
  intro Ω mΩ P hP B hB hC hBC D T hDM hTM hD hT x
  simpa only [one_mul] using hb Ω P B hB hC hBC D T hDM hTM hD hT x
