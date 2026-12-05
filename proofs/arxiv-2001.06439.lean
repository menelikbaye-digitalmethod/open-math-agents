import OMAStatements.S_arxiv_2001_06439
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.Tactic

/-!
Formalization of Gonçalves, Madrid, and Ramos, arXiv:2608.00813, Theorem 1 and Corollary 3,
in the setting of Lamkin–Tkocz, arXiv:2001.06439, Conjecture 1.
We specialize the exchange-and-Jensen argument to two equal-size sample blocks
and integrate in the extended nonnegative reals.
-/

open scoped BigOperators ENNReal
open Finset MeasureTheory ProbabilityTheory

namespace LamkinTkocz

noncomputable def weight (x y : ℝ) : ℝ :=
  if x + y = 0 then 1 / 2 else y / (x + y)

lemma weight_nonneg {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ weight x y := by
  unfold weight
  split
  · norm_num
  · exact div_nonneg hy (add_nonneg hx hy)

lemma weight_comm (x y : ℝ) : weight x y + weight y x = 1 := by
  by_cases h : x + y = 0
  · have h' : y + x = 0 := by linarith
    simp [weight, h, h']; norm_num
  · rw [weight, weight, add_comm y x, if_neg h, if_neg h, ← add_div]
    rw [add_comm y x, div_self h]

lemma weight_exchange (A B x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    weight x y * ((A - x) * (B + x)) + weight y x * ((B - y) * (A + y)) =
      A * B - x * y := by
  by_cases h : x + y = 0
  · have hx' : x = 0 := by linarith
    have hy' : y = 0 := by linarith
    simp [weight, hx', hy']
    ring
  · rw [weight, weight, add_comm y x, if_neg h, if_neg h]
    field_simp
    ring

lemma exchange_convex {p d A B x y : ℝ} (hp : 1 ≤ p) (hd : 0 ≤ d)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hxA : x ≤ A) (hyB : y ≤ B) :
    ((A * B - x * y) / d) ^ p ≤
      weight x y * (((A - x) * (B + x)) / d) ^ p +
        weight y x * (((B - y) * (A + y)) / d) ^ p := by
  have hA : 0 ≤ A := le_trans hx hxA
  have hB : 0 ≤ B := le_trans hy hyB
  have h₁ : 0 ≤ (A - x) * (B + x) / d :=
    div_nonneg (mul_nonneg (sub_nonneg.mpr hxA) (add_nonneg hB hx)) hd
  have h₂ : 0 ≤ (B - y) * (A + y) / d :=
    div_nonneg (mul_nonneg (sub_nonneg.mpr hyB) (add_nonneg hA hy)) hd
  have h := (convexOn_rpow hp).2 h₁ h₂ (weight_nonneg hx hy)
    (weight_nonneg hy hx) (weight_comm x y)
  have he :
      weight x y * ((A - x) * (B + x) / d) +
          weight y x * ((B - y) * (A + y) / d) = (A * B - x * y) / d := by
    rw [← weight_exchange A B x y hx hy]
    ring
  simpa only [smul_eq_mul, he] using h

lemma mean_regular {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    (s : Finset ι) (t : Finset κ) (x : ι → ℝ) (y : κ → ℝ) (n : ℕ)
    (hs : s.card = n) (ht : t.card = n) (hn : 2 ≤ n)
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ j, 0 ≤ y j) {p : ℝ} (hp : 1 ≤ p) :
    let A := ∑ i ∈ s, x i
    let B := ∑ j ∈ t, y j
    let d := (n : ℝ)^2 - 1
    let c := ((n : ℝ)^2)⁻¹
    (A * B / (n : ℝ)^2) ^ p ≤ ∑ ij ∈ s ×ˢ t, c *
      (weight (x ij.1) (y ij.2) * (((A - x ij.1) * (B + x ij.1)) / d) ^ p +
       weight (y ij.2) (x ij.1) * (((B - y ij.2) * (A + y ij.2)) / d) ^ p) := by
  dsimp
  set A := ∑ i ∈ s, x i with hA
  set B := ∑ j ∈ t, y j with hB
  set k := (n : ℝ) ^ 2 with hk
  have hk' : 1 < k := by
    have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
    rw [hk]
    nlinarith
  have hcard : ((s ×ˢ t).card : ℝ) = k := by
    rw [Finset.card_product, hs, ht, Nat.cast_mul, hk, pow_two]
  have hprod : ∑ ij ∈ s ×ˢ t, x ij.1 * y ij.2 = A * B := by
    rw [Finset.sum_product, hA, hB, Finset.sum_mul]
    simp only [Finset.mul_sum]
  have hconst : ∑ _ij ∈ s ×ˢ t, k⁻¹ = 1 := by
    rw [Finset.sum_const, nsmul_eq_mul, hcard, mul_inv_cancel₀ (by linarith)]
  have hcenter :
      ∑ ij ∈ s ×ˢ t, k⁻¹ * ((A * B - x ij.1 * y ij.2) / (k - 1)) = A * B / k := by
    calc
      _ = (k⁻¹ * ∑ ij ∈ s ×ˢ t, (A * B - x ij.1 * y ij.2)) / (k - 1) := by
        conv_rhs => rw [mul_div_assoc, Finset.sum_div, Finset.mul_sum]
      _ = _ := by
        rw [Finset.sum_sub_distrib, hprod, Finset.sum_const, nsmul_eq_mul, hcard]
        have he : k * (A * B) - A * B = (k - 1) * (A * B) := by ring
        rw [he, mul_left_comm, mul_div_cancel_left₀ _ (sub_ne_zero.mpr hk'.ne'),
          div_eq_mul_inv, mul_comm]
  have hnonneg (ij : ι × κ) (hij : ij ∈ s ×ˢ t) :
      (A * B - x ij.1 * y ij.2) / (k - 1) ∈ Set.Ici (0 : ℝ) := by
    obtain ⟨hi, hj⟩ := Finset.mem_product.mp hij
    have hxa : x ij.1 ≤ A := Finset.single_le_sum (fun i _ ↦ hx i) hi
    have hyb : y ij.2 ≤ B := Finset.single_le_sum (fun j _ ↦ hy j) hj
    exact div_nonneg (sub_nonneg.mpr
      (mul_le_mul hxa hyb (hy _) (le_trans (hx _) hxa))) (by linarith)
  calc
    (A * B / k) ^ p ≤
        ∑ ij ∈ s ×ˢ t, k⁻¹ * ((A * B - x ij.1 * y ij.2) / (k - 1)) ^ p := by
      have h := (convexOn_rpow hp).map_sum_le
        (fun _ _ ↦ inv_nonneg.mpr (show 0 ≤ k by linarith)) hconst hnonneg
      simpa only [smul_eq_mul, hcenter] using h
    _ ≤ _ := by
      refine Finset.sum_le_sum fun ij hij ↦ mul_le_mul_of_nonneg_left ?_ ?_
      · obtain ⟨hi, hj⟩ := Finset.mem_product.mp hij
        exact exchange_convex hp (by linarith) (hx _) (hy _)
          (Finset.single_le_sum (fun i _ ↦ hx i) hi)
          (Finset.single_le_sum (fun j _ ↦ hy j) hj)
      · exact inv_nonneg.mpr (by linarith)

end LamkinTkocz


open scoped BigOperators ENNReal
open Finset MeasureTheory ProbabilityTheory

namespace LamkinTkocz

variable {Ω ι : Type*} [MeasurableSpace Ω]
variable {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {X : ι → Ω → ℝ}

omit [IsProbabilityMeasure μ] in
lemma iid_eval {κ : Type*} [Fintype κ] (hm : ∀ i, Measurable (X i))
    (hi : iIndepFun X μ) (hl : ∀ i j, μ.map (X i) = μ.map (X j))
    {a b : κ → ι} (ha : Function.Injective a) (hb : Function.Injective b) :
    μ.map (fun ω k ↦ X (a k) ω) = μ.map (fun ω k ↦ X (b k) ω) := by
  rw [(hi.precomp ha).map_fun_eq_pi_map (fun k ↦ (hm (a k)).aemeasurable),
    (hi.precomp hb).map_fun_eq_pi_map (fun k ↦ (hm (b k)).aemeasurable)]
  congr 1
  funext k
  exact hl _ _

noncomputable def moment {ι : Type*} (p : ℝ) (s : Finset ι) (x : ι → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (((∑ i ∈ s, x i) / s.card) ^ p)

lemma measurable_moment {Y : ι → Ω → ℝ} (hm : ∀ i, Measurable (Y i))
    {p : ℝ} (hp : 0 ≤ p) (s : Finset ι) :
    Measurable (fun ω ↦ moment p s (fun i ↦ Y i ω)) := by
  unfold moment
  exact ((Real.continuous_rpow_const hp).measurable.comp (by fun_prop)).ennreal_ofReal

omit [IsProbabilityMeasure μ] in
lemma moment_eq_of_card (hm : ∀ i, Measurable (X i)) (hi : iIndepFun X μ)
    (hl : ∀ i j, μ.map (X i) = μ.map (X j)) {p : ℝ} (hp : 0 ≤ p)
    {s t : Finset ι} (hcard : s.card = t.card) :
    (∫⁻ ω, moment p s (fun i ↦ X i ω) ∂μ) =
      ∫⁻ ω, moment p t (fun i ↦ X i ω) ∂μ := by
  let e : s ≃ t := Fintype.equivOfCardEq (by simpa using hcard)
  let F : (s → ℝ) → ℝ≥0∞ := fun f ↦ ENNReal.ofReal (((∑ i, f i) / s.card) ^ p)
  have hF : Measurable F := by
    dsimp [F]
    exact ((Real.continuous_rpow_const hp).measurable.comp (by fun_prop)).ennreal_ofReal
  have he := iid_eval hm hi hl
    (a := fun i : s ↦ i.val) (b := fun i : s ↦ (e i).val)
    Subtype.val_injective (Subtype.val_injective.comp e.injective)
  have hs : (fun ω ↦ moment p s (fun i ↦ X i ω)) = fun ω ↦ F (fun i ↦ X i ω) := by
    funext ω
    change ENNReal.ofReal (((∑ i ∈ s, X i ω) / s.card) ^ p) =
      ENNReal.ofReal (((∑ i : s, X i ω) / s.card) ^ p)
    rw [Finset.sum_coe_sort s (fun i ↦ X i ω)]
  have ht : (fun ω ↦ moment p t (fun i ↦ X i ω)) = fun ω ↦ F (fun i ↦ X (e i) ω) := by
    funext ω
    have hsums : (∑ i : s, X (e i) ω) = ∑ j : t, X j ω :=
      e.sum_comp (fun j : t ↦ X j ω)
    change ENNReal.ofReal (((∑ i ∈ t, X i ω) / t.card) ^ p) =
      ENNReal.ofReal (((∑ i : s, X (e i) ω) / s.card) ^ p)
    rw [hsums, hcard, Finset.sum_coe_sort t (fun i ↦ X i ω)]
  simp_rw [hs, ht]
  have hm₁ : Measurable (fun ω (i : s) ↦ X i ω) := by fun_prop
  have hm₂ : Measurable (fun ω (i : s) ↦ X (e i) ω) := by fun_prop
  rw [← lintegral_map hF hm₁, ← lintegral_map hF hm₂, he]

lemma indep_lintegral_mul {f g : Ω → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g)
    (hi : IndepFun f g μ) :
    (∫⁻ ω, f ω * g ω ∂μ) = (∫⁻ ω, f ω ∂μ) * (∫⁻ ω, g ω ∂μ) := by
  have : IsProbabilityMeasure (μ.map f) := Measure.isProbabilityMeasure_map hf.aemeasurable
  have : IsProbabilityMeasure (μ.map g) := Measure.isProbabilityMeasure_map hg.aemeasurable
  have h := hi.map_prod_eq_prod_map_map hf.aemeasurable hg.aemeasurable
  let F : ℝ≥0∞ × ℝ≥0∞ → ℝ≥0∞ := fun a ↦ a.1 * a.2
  have hF : Measurable F := by dsimp [F]; fun_prop
  change (∫⁻ ω, F (f ω, g ω) ∂μ) = _
  rw [← lintegral_map hF (hf.prodMk hg), h]
  change (∫⁻ z : ℝ≥0∞ × ℝ≥0∞, id z.1 * id z.2 ∂(μ.map f).prod (μ.map g)) = _
  rw [lintegral_prod_mul measurable_id.aemeasurable measurable_id.aemeasurable,
    lintegral_map measurable_id hf, lintegral_map measurable_id hg]
  rfl

lemma lintegral_moment_mul (hm : ∀ i, Measurable (X i)) (hi : iIndepFun X μ)
    {p : ℝ} (hp : 0 ≤ p) {s t : Finset ι} (hst : Disjoint s t) :
    (∫⁻ ω, moment p s (fun i ↦ X i ω) * moment p t (fun i ↦ X i ω) ∂μ) =
      (∫⁻ ω, moment p s (fun i ↦ X i ω) ∂μ) *
        (∫⁻ ω, moment p t (fun i ↦ X i ω) ∂μ) := by
  let F : (s → ℝ) → ℝ≥0∞ := fun z ↦ ENNReal.ofReal (((∑ i, z i) / s.card) ^ p)
  let G : (t → ℝ) → ℝ≥0∞ := fun z ↦ ENNReal.ofReal (((∑ i, z i) / t.card) ^ p)
  have hF : Measurable F := by
    dsimp [F]
    exact ((Real.continuous_rpow_const hp).measurable.comp (by fun_prop)).ennreal_ofReal
  have hG : Measurable G := by
    dsimp [G]
    exact ((Real.continuous_rpow_const hp).measurable.comp (by fun_prop)).ennreal_ofReal
  have h := (iIndepFun.indepFun_finset s t hst hi hm).comp hF hG
  apply indep_lintegral_mul (measurable_moment hm hp s) (measurable_moment hm hp t)
  have hF' : (fun ω ↦ moment p s (fun i ↦ X i ω)) =
      F ∘ (fun ω (i : s) ↦ X i ω) := by
    funext ω
    change ENNReal.ofReal (((∑ i ∈ s, X i ω) / s.card) ^ p) =
      ENNReal.ofReal (((∑ i : s, X i ω) / s.card) ^ p)
    rw [Finset.sum_coe_sort s (fun i ↦ X i ω)]
  have hG' : (fun ω ↦ moment p t (fun i ↦ X i ω)) =
      G ∘ (fun ω (i : t) ↦ X i ω) := by
    funext ω
    change ENNReal.ofReal (((∑ i ∈ t, X i ω) / t.card) ^ p) =
      ENNReal.ofReal (((∑ i : t, X i ω) / t.card) ^ p)
    rw [Finset.sum_coe_sort t (fun i ↦ X i ω)]
  rw [hF', hG']
  exact h

end LamkinTkocz

namespace LamkinTkocz

variable {Ω ι : Type*} [MeasurableSpace Ω]
variable {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {X : ι → Ω → ℝ}

lemma measurable_weight {f g : Ω → ℝ} (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun ω ↦ weight (f ω) (g ω)) := by
  unfold weight
  exact Measurable.ite (measurableSet_eq_fun (hf.add hg) measurable_const)
    measurable_const (hg.div (hf.add hg))

omit [IsProbabilityMeasure μ] in
lemma iid_swap_lintegral [DecidableEq ι] {F : (ι → ℝ) → ℝ≥0∞}
    (hF : Measurable F) (hm : ∀ i, Measurable (X i))
    (hi : iIndepFun X μ) (hl : ∀ i j, μ.map (X i) = μ.map (X j)) (i j : ι) :
    (∫⁻ ω, F (fun k ↦ X k ω) ∂μ) =
      ∫⁻ ω, F (fun k ↦ X (Equiv.swap i j k) ω) ∂μ := by
  have h : μ.map (fun ω k ↦ X k ω) = μ.map (fun ω k ↦ X (Equiv.swap i j k) ω) := by
    rw [hi.map_fun_eq_infinitePi_map hm,
      (hi.precomp (Equiv.swap i j).injective).map_fun_eq_infinitePi_map
        (fun k ↦ hm (Equiv.swap i j k))]
    congr 1
    funext k
    exact hl _ _
  have hm₁ : Measurable (fun ω k ↦ X k ω) := by fun_prop
  have hm₂ : Measurable (fun ω k ↦ X (Equiv.swap i j k) ω) := by fun_prop
  rw [← lintegral_map hF hm₁, ← lintegral_map hF hm₂]
  exact congrArg (fun ν ↦ ∫⁻ z, F z ∂ν) h

omit [IsProbabilityMeasure μ] in
lemma weighted_lintegral [DecidableEq ι] {F : (ι → ℝ) → ℝ≥0∞}
    (hF : Measurable F) (hm : ∀ i, Measurable (X i))
    (hi : iIndepFun X μ) (hl : ∀ i j, μ.map (X i) = μ.map (X j))
    (hx : ∀ i ω, 0 ≤ X i ω) (i j : ι)
    (hSwap : ∀ f : ι → ℝ, F (f ∘ Equiv.swap i j) = F f) :
    (∫⁻ ω, ENNReal.ofReal (weight (X i ω) (X j ω)) * F (fun k ↦ X k ω) ∂μ) =
      (2 : ℝ≥0∞)⁻¹ * ∫⁻ ω, F (fun k ↦ X k ω) ∂μ := by
  let U : Ω → ℝ≥0∞ := fun ω ↦ F (fun k ↦ X k ω)
  let w : Ω → ℝ≥0∞ := fun ω ↦ ENNReal.ofReal (weight (X i ω) (X j ω))
  let w' : Ω → ℝ≥0∞ := fun ω ↦ ENNReal.ofReal (weight (X j ω) (X i ω))
  let Q : (ι → ℝ) → ℝ≥0∞ := fun f ↦ ENNReal.ofReal (weight (f i) (f j)) * F f
  have hQ : Measurable Q :=
    (measurable_weight (measurable_pi_apply i) (measurable_pi_apply j)).ennreal_ofReal.mul hF
  have hEq : (∫⁻ ω, w ω * U ω ∂μ) = ∫⁻ ω, w' ω * U ω ∂μ := by
    have h := iid_swap_lintegral hQ hm hi hl i j
    change (∫⁻ ω, w ω * U ω ∂μ) =
      ∫⁻ ω, ENNReal.ofReal (weight (X (Equiv.swap i j i) ω) (X (Equiv.swap i j j) ω)) *
        F ((fun k ↦ X k ω) ∘ Equiv.swap i j) ∂μ at h
    simpa only [Equiv.swap_apply_left, Equiv.swap_apply_right, hSwap, w', U] using h
  have hProd : Measurable (fun ω ↦ w ω * U ω) := by
    exact (measurable_weight (hm i) (hm j)).ennreal_ofReal.mul (hF.comp (by fun_prop))
  have hAdd : (∫⁻ ω, w ω * U ω ∂μ) + (∫⁻ ω, w' ω * U ω ∂μ) = ∫⁻ ω, U ω ∂μ := by
    rw [← lintegral_add_left hProd]
    apply lintegral_congr
    intro ω
    rw [← add_mul]
    have hW : w ω + w' ω = 1 := by
      rw [show w ω = ENNReal.ofReal (weight (X i ω) (X j ω)) from rfl,
        show w' ω = ENNReal.ofReal (weight (X j ω) (X i ω)) from rfl,
        ← ENNReal.ofReal_add (weight_nonneg (hx i ω) (hx j ω))
          (weight_nonneg (hx j ω) (hx i ω)), weight_comm, ENNReal.ofReal_one]
    rw [hW, one_mul]
  change (∫⁻ ω, w ω * U ω ∂μ) = (2 : ℝ≥0∞)⁻¹ * ∫⁻ ω, U ω ∂μ
  rw [← hAdd, ← hEq, ← two_mul, ← mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by simp),
    one_mul]

lemma swap_removed_sum [DecidableEq ι] (s : Finset ι) (z : ι → ℝ) {i j : ι}
    (hi : i ∈ s) (hj : j ∉ s) :
    (∑ k ∈ s, z (Equiv.swap i j k)) - z (Equiv.swap i j i) =
      (∑ k ∈ s, z k) - z i := by
  have h₁ := s.sum_erase_add (fun k ↦ z (Equiv.swap i j k)) hi
  have h₂ := s.sum_erase_add z hi
  calc
    _ = ∑ k ∈ s.erase i, z (Equiv.swap i j k) := by linarith only [h₁]
    _ = ∑ k ∈ s.erase i, z k := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      obtain ⟨hki, hks⟩ := Finset.mem_erase.mp hk
      rw [Equiv.swap_apply_of_ne_of_ne hki (by rintro rfl; exact hj hks)]
    _ = _ := by linarith only [h₂]

noncomputable def moved (p d : ℝ) (s t : Finset ι) (i : ι) (z : ι → ℝ) : ℝ :=
  (((∑ k ∈ s, z k) - z i) * ((∑ k ∈ t, z k) + z i) / d) ^ p

lemma measurable_moved {Y : ι → Ω → ℝ} (hm : ∀ i, Measurable (Y i)) {p : ℝ}
    (hp : 0 ≤ p) (d : ℝ) (s t : Finset ι) (i : ι) :
    Measurable (fun ω ↦ moved p d s t i (fun k ↦ Y k ω)) := by
  unfold moved
  exact (Real.continuous_rpow_const hp).measurable.comp (by fun_prop)

lemma moved_nonneg [DecidableEq ι] {z : ι → ℝ} (hz : ∀ i, 0 ≤ z i) {p d : ℝ}
    (hd : 0 ≤ d) {s t : Finset ι} {i : ι} (hi : i ∈ s) :
    0 ≤ moved p d s t i z := by
  have h₁ : z i ≤ ∑ k ∈ s, z k := Finset.single_le_sum (fun k _ ↦ hz k) hi
  have h₂ : 0 ≤ ∑ k ∈ t, z k := Finset.sum_nonneg (fun k _ ↦ hz k)
  exact Real.rpow_nonneg (div_nonneg (mul_nonneg (sub_nonneg.mpr h₁) (add_nonneg h₂ (hz i))) hd) p

lemma moved_swap [DecidableEq ι] {p d : ℝ} {s t : Finset ι} (hst : Disjoint s t)
    {i j : ι} (hi : i ∈ s) (hj : j ∈ t) (z : ι → ℝ) :
    moved p d s t i (z ∘ Equiv.swap i j) = moved p d s t i z := by
  have h₁ := swap_removed_sum s z hi (fun hjs ↦ Finset.disjoint_left.mp hst hjs hj)
  have h₂ := swap_removed_sum t z hj (fun hit ↦ Finset.disjoint_left.mp hst hi hit)
  rw [Equiv.swap_comm j i] at h₂
  have h₃ : (∑ k ∈ t, z (Equiv.swap i j k)) + z (Equiv.swap i j i) =
      (∑ k ∈ t, z k) + z i := by
    simp only [Equiv.swap_apply_right] at h₂
    rw [Equiv.swap_apply_left]
    linarith only [h₂]
  change ((((∑ k ∈ s, z (Equiv.swap i j k)) - z (Equiv.swap i j i)) *
    ((∑ k ∈ t, z (Equiv.swap i j k)) + z (Equiv.swap i j i)) / d) ^ p) = _
  rw [h₁, h₃]
  rfl

lemma avg_product_moment {z : ι → ℝ} (hz : ∀ i, 0 ≤ z i) (p : ℝ) (s t : Finset ι) :
    ENNReal.ofReal (((∑ k ∈ s, z k) * (∑ k ∈ t, z k) / ((s.card : ℝ) * t.card)) ^ p) =
      moment p s z * moment p t z := by
  have hs : 0 ≤ (∑ k ∈ s, z k) / s.card :=
    div_nonneg (Finset.sum_nonneg (fun k _ ↦ hz k)) (by positivity)
  have ht : 0 ≤ (∑ k ∈ t, z k) / t.card :=
    div_nonneg (Finset.sum_nonneg (fun k _ ↦ hz k)) (by positivity)
  unfold moment
  rw [← div_mul_div_comm, Real.mul_rpow hs ht, ENNReal.ofReal_mul (Real.rpow_nonneg hs p)]

lemma ofReal_moved_eq_product [DecidableEq ι] {z : ι → ℝ} (hz : ∀ i, 0 ≤ z i)
    {p : ℝ} {s t : Finset ι} {n : ℕ} (hn : 2 ≤ n) (hs : s.card = n) (ht : t.card = n)
    (hst : Disjoint s t) {i : ι} (hi : i ∈ s) :
    ENNReal.ofReal (moved p ((n : ℝ)^2 - 1) s t i z) =
      moment p (s.erase i) z * moment p (insert i t) z := by
  have hn' : 1 ≤ n := by omega
  have hit : i ∉ t := fun hj ↦ Finset.disjoint_left.mp hst hi hj
  have hCard : ((s.erase i).card : ℝ) * (insert i t).card = (n : ℝ)^2 - 1 := by
    rw [Finset.card_erase_of_mem hi, Finset.card_insert_of_notMem hit, hs, ht, Nat.cast_sub hn',
      Nat.cast_add, Nat.cast_one]
    ring
  have hLeft : (∑ k ∈ s.erase i, z k) = (∑ k ∈ s, z k) - z i := by
    linarith only [s.sum_erase_add z hi]
  rw [← avg_product_moment hz p, hLeft, Finset.sum_insert hit, add_comm (z i), hCard]
  rfl

end LamkinTkocz

namespace LamkinTkocz

open scoped ENNReal

variable {Ω : Type} [MeasurableSpace Ω]
variable {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {X : ℕ → Ω → ℝ}

noncomputable def seq (μ : Measure Ω) (X : ℕ → Ω → ℝ) (p : ℝ) (n : ℕ) : ℝ≥0∞ :=
  ∫⁻ ω, moment p (Finset.range n) (fun i ↦ X i ω) ∂μ

theorem logConvex (hm : ∀ i, Measurable (X i)) (hi : iIndepFun X μ)
    (hl : ∀ i, μ.map (X i) = μ.map (X 0)) (hx : ∀ i ω, 0 ≤ X i ω)
    {p : ℝ} (hp : 1 < p) {n : ℕ} (hn : 2 ≤ n) :
    seq μ X p n ^ 2 ≤ seq μ X p (n - 1) * seq μ X p (n + 1) := by
  let s := Finset.range n
  let t := Finset.Ico n (2 * n)
  have hs : s.card = n := Finset.card_range n
  have ht : t.card = n := by
    dsimp [t]
    rw [Nat.card_Ico]
    omega
  have hst : Disjoint s t := by
    refine Finset.disjoint_left.mpr fun i his hit ↦ ?_
    exact (not_lt_of_ge (Finset.mem_Ico.mp hit).1) (Finset.mem_range.mp his)
  have hp₀ : 0 ≤ p := by linarith
  let d := (n : ℝ)^2 - 1
  let c := ENNReal.ofReal (((n : ℝ)^2)⁻¹)
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hd : 0 ≤ d := by dsimp [d]; nlinarith
  let F (i : ℕ) (ω : Ω) := ENNReal.ofReal (moved p d s t i (fun k ↦ X k ω))
  let G (j : ℕ) (ω : Ω) := ENNReal.ofReal (moved p d t s j (fun k ↦ X k ω))
  let W (ij : ℕ × ℕ) (ω : Ω) :=
    ENNReal.ofReal (weight (X ij.1 ω) (X ij.2 ω)) * F ij.1 ω +
      ENNReal.ofReal (weight (X ij.2 ω) (X ij.1 ω)) * G ij.2 ω
  let E := seq μ X p (n - 1) * seq μ X p (n + 1)
  have hLaw (a b : ℕ) : μ.map (X a) = μ.map (X b) := (hl a).trans (hl b).symm
  have hMoment (u : Finset ℕ) : (∫⁻ ω, moment p u (fun k ↦ X k ω) ∂μ) =
      seq μ X p u.card :=
    moment_eq_of_card hm hi hLaw hp₀ (Finset.card_range _).symm
  have hShift (u v : Finset ℕ) (hu : u.card = n) (hv : v.card = n)
      (huv : Disjoint u v) (i : ℕ) (hui : i ∈ u) :
      (∫⁻ ω, ENNReal.ofReal (moved p d u v i (fun k ↦ X k ω)) ∂μ) = E := by
    have hiv : i ∉ v := fun h ↦ Finset.disjoint_left.mp huv hui h
    have hDis : Disjoint (u.erase i) (insert i v) := by
      refine Finset.disjoint_left.mpr fun k h₁ h₂ ↦ ?_
      obtain ⟨hne, hku⟩ := Finset.mem_erase.mp h₁
      rcases Finset.mem_insert.mp h₂ with h | h
      · exact hne h
      · exact Finset.disjoint_left.mp huv hku h
    have heq (ω : Ω) : ENNReal.ofReal (moved p d u v i (fun k ↦ X k ω)) =
        moment p (u.erase i) (fun k ↦ X k ω) * moment p (insert i v) (fun k ↦ X k ω) :=
      ofReal_moved_eq_product (fun k ↦ hx k ω) hn hu hv huv hui
    simp_rw [heq]
    rw [lintegral_moment_mul hm hi hp₀ hDis, hMoment, hMoment,
      Finset.card_erase_of_mem hui, Finset.card_insert_of_notMem hiv, hu, hv]
  have hF (i : ℕ) : Measurable (F i) :=
    (measurable_moved hm hp₀ d s t i).ennreal_ofReal
  have hG (j : ℕ) : Measurable (G j) :=
    (measurable_moved hm hp₀ d t s j).ennreal_ofReal
  have hW (ij : ℕ × ℕ) : Measurable (W ij) :=
    ((measurable_weight (hm ij.1) (hm ij.2)).ennreal_ofReal.mul (hF _)).add
      ((measurable_weight (hm ij.2) (hm ij.1)).ennreal_ofReal.mul (hG _))
  have hWE (ij : ℕ × ℕ) (hij : ij ∈ s ×ˢ t) : (∫⁻ ω, W ij ω ∂μ) = E := by
    obtain ⟨his, hjt⟩ := Finset.mem_product.mp hij
    let F₁ : (ℕ → ℝ) → ℝ≥0∞ := fun z ↦ ENNReal.ofReal (moved p d s t ij.1 z)
    let G₁ : (ℕ → ℝ) → ℝ≥0∞ := fun z ↦ ENNReal.ofReal (moved p d t s ij.2 z)
    have hF₁ : Measurable F₁ :=
      (measurable_moved (fun k ↦ measurable_pi_apply k) hp₀ d s t ij.1).ennreal_ofReal
    have hG₁ : Measurable G₁ :=
      (measurable_moved (fun k ↦ measurable_pi_apply k) hp₀ d t s ij.2).ennreal_ofReal
    have hSwapF (z : ℕ → ℝ) : F₁ (z ∘ Equiv.swap ij.1 ij.2) = F₁ z :=
      congrArg ENNReal.ofReal (moved_swap hst his hjt z)
    have hSwapG (z : ℕ → ℝ) : G₁ (z ∘ Equiv.swap ij.2 ij.1) = G₁ z :=
      congrArg ENNReal.ofReal (moved_swap hst.symm hjt his z)
    change (∫⁻ ω, ENNReal.ofReal (weight (X ij.1 ω) (X ij.2 ω)) * F₁ (fun k ↦ X k ω) +
       ENNReal.ofReal (weight (X ij.2 ω) (X ij.1 ω)) * G₁ (fun k ↦ X k ω) ∂μ) = E
    have hFirst : Measurable (fun ω ↦
        ENNReal.ofReal (weight (X ij.1 ω) (X ij.2 ω)) * F₁ (fun k ↦ X k ω)) :=
      (measurable_weight (hm _) (hm _)).ennreal_ofReal.mul (hF _)
    rw [lintegral_add_left hFirst,
      weighted_lintegral hF₁ hm hi hLaw hx ij.1 ij.2 hSwapF,
      weighted_lintegral hG₁ hm hi hLaw hx ij.2 ij.1 hSwapG]
    change (2 : ℝ≥0∞)⁻¹ * (∫⁻ ω, ENNReal.ofReal (moved p d s t ij.1 (fun k ↦ X k ω)) ∂μ) +
      (2 : ℝ≥0∞)⁻¹ * (∫⁻ ω, ENNReal.ofReal (moved p d t s ij.2 (fun k ↦ X k ω)) ∂μ) = E
    rw [hShift s t hs ht hst _ his, hShift t s ht hs hst.symm _ hjt, ← add_mul,
      ← two_mul, ENNReal.mul_inv_cancel (by norm_num) (by simp), one_mul]
  have hPointwise (ω : Ω) : moment p s (fun k ↦ X k ω) * moment p t (fun k ↦ X k ω) ≤
      ∑ ij ∈ s ×ˢ t, c * W ij ω := by
    let z : ℕ → ℝ := fun k ↦ X k ω
    let J (ij : ℕ × ℕ) : ℝ :=
      weight (z ij.1) (z ij.2) * moved p d s t ij.1 z +
        weight (z ij.2) (z ij.1) * moved p d t s ij.2 z
    have hJ (ij : ℕ × ℕ) (hij : ij ∈ s ×ˢ t) : 0 ≤ J ij := by
      obtain ⟨his, hjt⟩ := Finset.mem_product.mp hij
      exact add_nonneg
        (mul_nonneg (weight_nonneg (hx _ _) (hx _ _)) (moved_nonneg (fun k ↦ hx k ω) hd his))
        (mul_nonneg (weight_nonneg (hx _ _) (hx _ _)) (moved_nonneg (fun k ↦ hx k ω) hd hjt))
    have h := mean_regular s t z z n hs ht hn (fun k ↦ hx k ω) (fun k ↦ hx k ω) hp.le
    have hCast := ENNReal.ofReal_le_ofReal h
    change ENNReal.ofReal (((∑ k ∈ s, z k) * (∑ k ∈ t, z k) / (n : ℝ)^2) ^ p) ≤
      ENNReal.ofReal (∑ ij ∈ s ×ˢ t, ((n : ℝ)^2)⁻¹ * J ij) at hCast
    rw [ENNReal.ofReal_sum_of_nonneg (fun ij hij ↦ mul_nonneg (by positivity) (hJ ij hij))] at hCast
    rw [← avg_product_moment (fun k ↦ hx k ω) p, hs, ht, ← pow_two]
    refine hCast.trans_eq (Finset.sum_congr rfl fun ij hij ↦ ?_)
    obtain ⟨his, hjt⟩ := Finset.mem_product.mp hij
    have ha := weight_nonneg (hx ij.1 ω) (hx ij.2 ω)
    have hb := weight_nonneg (hx ij.2 ω) (hx ij.1 ω)
    change ENNReal.ofReal (((n : ℝ)^2)⁻¹ * J ij) = c * W ij ω
    rw [ENNReal.ofReal_mul (by positivity : 0 ≤ ((n : ℝ)^2)⁻¹)]
    congr 1
    unfold J W F G
    rw [ENNReal.ofReal_add
       (mul_nonneg ha (moved_nonneg (fun k ↦ hx k ω) hd his))
       (mul_nonneg hb (moved_nonneg (fun k ↦ hx k ω) hd hjt)),
      ENNReal.ofReal_mul ha, ENNReal.ofReal_mul hb]
  have hCoeff : ((s ×ˢ t).card : ℝ≥0∞) * c = 1 := by
    change ((s ×ˢ t).card : ℝ≥0∞) * ENNReal.ofReal (((n : ℝ)^2)⁻¹) = 1
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity), Finset.card_product,
        hs, ht, Nat.cast_mul, ← pow_two, mul_inv_cancel₀ (by positivity), ENNReal.ofReal_one]
  calc
    seq μ X p n ^ 2 =
        ∫⁻ ω, moment p s (fun k ↦ X k ω) * moment p t (fun k ↦ X k ω) ∂μ := by
      rw [lintegral_moment_mul hm hi hp₀ hst, hMoment, hMoment, hs, ht, pow_two]
    _ ≤ ∫⁻ ω, ∑ ij ∈ s ×ˢ t, c * W ij ω ∂μ := lintegral_mono hPointwise
    _ = E := by
      have hMeas (ij : ℕ × ℕ) : Measurable (fun ω ↦ c * W ij ω) :=
        measurable_const.mul (hW ij)
      rw [lintegral_finsetSum (s ×ˢ t) (fun ij _ ↦ hMeas ij)]
      have hTerm (ij : ℕ × ℕ) (hij : ij ∈ s ×ˢ t) : (∫⁻ ω, c * W ij ω ∂μ) = c * E := by
        rw [lintegral_const_mul c (hW ij), hWE ij hij]
      rw [Finset.sum_congr rfl hTerm, Finset.sum_const, nsmul_eq_mul, ← mul_assoc, hCoeff, one_mul]

end LamkinTkocz

theorem OMA.solution : type_of% @OMA.S_arxiv_2001_06439.main := by
  intro Ω _ μ _ X p hp hm hi hl hx n hn
  simpa only [LamkinTkocz.seq, LamkinTkocz.moment, Finset.card_range,
    OMA.S_arxiv_2001_06439.b] using LamkinTkocz.logConvex hm hi hl hx hp hn
