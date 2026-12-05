import FormalConjectures.ErdosProblems.«1152»
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.Topology.ContinuousMap.Interval

-- Credit: @jangsa

/-!
# Erdős 1152: reducing to exponentially bounded inverse nodal products

For a row S with n distinct nodes, the highest divided difference is the
functional L(f) = sum of f(x) / product_(y != x) (x - y). Its norm on C([-1,1])
is at least the absolute value of any one weight, by testing a continuous
function that is one at that node and zero at the other nodes. If no uniform
exponential bound on the weights exists, select positive rows n_k >= k with
one weight larger than (k+1)^(2*n_k). Uniform boundedness for the functionals
L_(n_k)/(k+1)^n_k produces one continuous f whose values along those rows
exceed every fixed exponential bound arbitrarily late.

The first hypothesis is a polynomial estimate on a measurable set K of
positive measure. Its elementary proof picks 2*n+1 ordered points in K with
successive spacing at least volume(K)/(4*n+2), by packing or quantiles.
In the Lagrange interpolation formula at these points the denominator for
index i is bounded below by spacing^(2*n) * i! * (2*n-i)!. On the complex
circle of radius 2 each numerator factor is at most 3. Summing the reciprocal
factorials gives 2^(2*n)/(2*n)! and (2*n)^(2*n)/(2*n)! <= exp(2*n).
The divided difference on S of a polynomial is the contour integral of the
polynomial divided by the nodal product, with factor 1/(2*pi*i); each nodal
factor has modulus at least one on that circle. These estimates give an
exponential constant depending only on K. If any interpolants stayed bounded
on K, they would violate the growth of the selected f's divided differences.

For example, a fixed positive fraction of the nodes in intervals of
vanishing length along a subsequence prevents any exponential bound: at a
node in that cluster, the other cluster nodes each contribute a vanishing
factor, and the remaining factors are at most two.

The second hypothesis is the remaining case with an exponential bound on
all the inverse nodal products. This includes Chebyshev roots, where the
inverse weights have absolute value at most 2^(n-1)/n. The reduction allows the original degree
bound, even though the fast-growth case works for eventual degree at most 2*n.
-/

namespace OMA.R_Erdos1152_erdos_1152_R2

open Filter MeasureTheory Finset ContinuousMap
open scoped Topology Polynomial Classical

/-- Uniform exponential bound on a row divided difference of a polynomial bounded on K. -/
def H1 : Prop := ∀ K : Set ℝ, MeasurableSet K → K ⊆ Set.Icc (-1 : ℝ) 1 → volume K ≠ 0 →
  ∃ C > (0 : ℝ), ∀ (s : Finset ℝ), s.Nonempty → (∀ x ∈ s, x ∈ Set.Icc (-1 : ℝ) 1) →
    ∀ (p : ℝ[X]) (B : ℝ), 0 ≤ B → p.natDegree ≤ 2 * s.card →
      (∀ x ∈ K, |p.eval x| ≤ B) →
        |∑ x ∈ s, p.eval x * (∏ y ∈ s.erase x, (x - y))⁻¹| ≤ B * C ^ s.card

/-- Almost-everywhere divergence for arrays with uniformly exponentially bounded weights. -/
def H2 : Prop := ∀ nodes : ℕ → Finset ℝ, (∀ n, (nodes n).card = n) →
  (∀ n, ∀ x ∈ nodes n, x ∈ Set.Icc (-1 : ℝ) 1) →
  (∃ C > (0 : ℝ), ∀ n, 1 ≤ n → ∀ x ∈ nodes n,
    |(∏ y ∈ (nodes n).erase x, (x - y))⁻¹| ≤ C ^ n) →
  ∀ ε : ℕ → ℝ, (∀ n, 0 < ε n) → Tendsto ε atTop (𝓝 0) →
    ∃ f : ℝ → ℝ, ContinuousOn f (Set.Icc (-1 : ℝ) 1) ∧
      ∀ p : ℕ → ℝ[X],
        (∀ n : ℕ, 1 ≤ n → ((p n).natDegree : ℝ) < (1 + ε n) * n) →
        (∀ n, ∀ x ∈ nodes n, (p n).eval x = f x) →
          ∀ᵐ t ∂(volume.restrict (Set.Icc (-1 : ℝ) 1)),
            ¬ Tendsto (fun n => (p n).eval t) atTop (𝓝 (f t))

section

variable {s : Finset ℝ}

private lemma test_weight (hs : ∀ y ∈ s, y ∈ Set.Icc (-1 : ℝ) 1)
    (w : ℝ → ℝ) {x : ℝ} (hx : x ∈ s) :
    |w x| ≤ ‖(∑ y ∈ s.attach, w y • ContinuousMap.evalCLM ℝ
        (⟨y, hs y y.property⟩ : Set.Icc (-1 : ℝ) 1) : C(Set.Icc (-1 : ℝ) 1, ℝ) →L[ℝ] ℝ)‖ := by
  let h : C(Set.Icc (-1 : ℝ) 1, ℝ) :=
    ⟨fun z => ∏ y ∈ s.erase x, max 0 (1 - |(z : ℝ) - x| / |y - x|), by fun_prop⟩
  have hnorm : ‖h‖ ≤ 1 := (ContinuousMap.norm_le h zero_le_one).mpr fun z => by
    change |∏ y ∈ s.erase x, max 0 (1 - |(z : ℝ) - x| / |y - x|)| ≤ 1
    rw [abs_of_nonneg (Finset.prod_nonneg fun _ _ => le_max_left _ _)]
    exact Finset.prod_le_one (fun _ _ => le_max_left _ _) fun y _ =>
      max_le zero_le_one (sub_le_self _ (by positivity))
  have htest (y : {y // y ∈ s}) : h ⟨y, hs y y.property⟩ = if y.val = x then 1 else 0 := by
    by_cases hy : y.val = x
    · simp [h, hy]
    · simp only [if_neg hy]
      change (∏ j ∈ s.erase x, max 0 (1 - |(y : ℝ) - x| / |j - x|)) = 0
      apply Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hy, y.property⟩)
      rw [div_self (abs_ne_zero.mpr (sub_ne_zero.mpr hy))]
      simp
  let L : C(Set.Icc (-1 : ℝ) 1, ℝ) →L[ℝ] ℝ :=
    ∑ y ∈ s.attach, w y • ContinuousMap.evalCLM ℝ (⟨y, hs y y.property⟩ : Set.Icc (-1 : ℝ) 1)
  have hL : L h = w x := by
    dsimp only [L]
    simp only [_root_.sum_apply, _root_.smul_apply,
      ContinuousMap.evalCLM_apply, smul_eq_mul, htest, mul_ite, mul_zero, mul_one]
    rw [Finset.sum_eq_single (⟨x, hx⟩ : {y // y ∈ s})]
    · simp
    · intro y _ hy
      exact if_neg (fun h => hy (Subtype.ext h))
    · simp
  change |w x| ≤ ‖L‖
  rw [← hL, ← Real.norm_eq_abs]
  exact L.unit_le_opNorm h hnorm

end

private lemma select_large_rows {nodes : ℕ → Finset ℝ}
    (w : ℕ → ℝ → ℝ)
    (hbig : ∀ C > (0 : ℝ), ∃ n, 1 ≤ n ∧ ∃ x ∈ nodes n, C ^ n < |w n x|) :
    ∀ k : ℕ, ∃ n, k + 1 ≤ n ∧ ∃ x ∈ nodes n, ((k : ℝ) + 1) ^ (2 * n) < |w n x| := by
  intro k
  let S : ℝ := ∑ j ∈ range (k + 1), ∑ x ∈ nodes j, |w j x|
  let C := max (((k : ℝ) + 1) ^ 2) (S + 1)
  have hC : 1 ≤ C := by
    have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
    exact (show 1 ≤ S + 1 by linarith).trans (le_max_right _ _)
  obtain ⟨n, hn, x, hx, hw⟩ := hbig C (by linarith)
  have hlate : k + 1 ≤ n := by
    by_contra! h
    have hsum₁ : |w n x| ≤ ∑ y ∈ nodes n, |w n y| :=
      single_le_sum (fun y _ => abs_nonneg (w n y)) hx
    have hsum₂ : (∑ y ∈ nodes n, |w n y|) ≤ S :=
      single_le_sum (fun j _ => Finset.sum_nonneg fun y _ => abs_nonneg (w j y)) (mem_range.mpr h)
    have hc : C ≤ C ^ n := by simpa using pow_le_pow_right₀ hC hn
    have hSC : S + 1 ≤ C := le_max_right _ _
    linarith
  have hpow : ((k : ℝ) + 1) ^ (2 * n) ≤ C ^ n := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (by positivity) (le_max_left _ _) _
  exact ⟨n, hlate, x, hx, hpow.trans_lt hw⟩

private lemma function_with_large_differences {nodes : ℕ → Finset ℝ}
    (hnodes : ∀ n, ∀ x ∈ nodes n, x ∈ Set.Icc (-1 : ℝ) 1)
    (w : ℕ → ℝ → ℝ)
    (hbig : ∀ C > (0 : ℝ), ∃ n, 1 ≤ n ∧ ∃ x ∈ nodes n, C ^ n < |w n x|) :
    ∃ f : ℝ → ℝ, Continuous f ∧ ∀ C > (0 : ℝ), ∀ B ≥ (0 : ℝ), ∀ N : ℕ,
      ∃ n ≥ N, B * C ^ n < |∑ x ∈ nodes n, f x * w n x| := by
  choose r hr using select_large_rows w hbig
  let I := Set.Icc (-1 : ℝ) 1
  let L (n : ℕ) : C(I, ℝ) →L[ℝ] ℝ :=
    ∑ x ∈ (nodes n).attach, w n x • ContinuousMap.evalCLM ℝ (⟨x, hnodes n x x.property⟩ : I)
  let G (k : ℕ) : C(I, ℝ) →L[ℝ] ℝ := (((k : ℝ) + 1) ^ r k)⁻¹ • L (r k)
  have hnorm (k : ℕ) : (k : ℝ) + 1 < ‖G k‖ := by
    obtain ⟨hn, x, hx, hw⟩ := hr k
    have hl := (test_weight (hnodes (r k)) (w (r k)) hx)
    change |w (r k) x| ≤ ‖L (r k)‖ at hl
    have hpos : 0 < ((k : ℝ) + 1) ^ r k := by positivity
    have hbase : (1 : ℝ) ≤ (k : ℝ) + 1 := le_add_of_nonneg_left (Nat.cast_nonneg k)
    have hle : (k : ℝ) + 1 ≤ ((k : ℝ) + 1) ^ r k := by
      simpa using pow_le_pow_right₀ hbase (show 1 ≤ r k by omega)
    have hscale : ((k : ℝ) + 1) ^ r k • G k = L (r k) := by
      dsimp [G]
      rw [smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
    have hLle : ‖L (r k)‖ ≤ ((k : ℝ) + 1) ^ r k * ‖G k‖ := by
      rw [← hscale]
      simpa only [Real.norm_eq_abs, abs_of_pos hpos] using
        (G k).opNorm_smul_le (((k : ℝ) + 1) ^ r k)
    have hstrict : ((k : ℝ) + 1) ^ r k < ‖G k‖ := by
      by_contra! h
      have hm := mul_le_mul_of_nonneg_left h hpos.le
      rw [← pow_add, ← two_mul] at hm
      exact (not_lt_of_ge hm) (hw.trans_le (hl.trans hLle))
    exact hle.trans_lt hstrict
  have hunbdd : ¬ ∃ C : ℝ, ∀ k, ‖G k‖ ≤ C := by
    rintro ⟨C, hC⟩
    obtain ⟨k : ℕ, hk⟩ := exists_nat_gt C
    have hl := hnorm k
    have hb := hC k
    linarith
  have heval : ¬ ∀ g : C(I, ℝ), ∃ K, ∀ k, ‖G k g‖ ≤ K :=
    fun h => hunbdd (banach_steinhaus h)
  push Not at heval
  obtain ⟨g, hg⟩ := heval
  let : Fact ((-1 : ℝ) ≤ 1) := ⟨by norm_num⟩
  let f : C(ℝ, ℝ) := ContinuousMap.IccExtendCM g
  have hL (n : ℕ) : L n g = ∑ x ∈ nodes n, f x * w n x := by
    dsimp only [L]
    simp only [_root_.sum_apply, _root_.smul_apply,
      ContinuousMap.evalCLM_apply, smul_eq_mul]
    calc
      (∑ x ∈ (nodes n).attach, w n x * g ⟨x, hnodes n x x.property⟩) =
          ∑ x ∈ (nodes n).attach, f x * w n x := by
        apply Finset.sum_congr rfl
        intro x _
        rw [show f x = g ⟨x, hnodes n x x.property⟩ from ContinuousMap.IccExtendCM_of_mem _]
        ring
      _ = _ := Finset.sum_attach (nodes n) (fun x => f x * w n x)
  refine ⟨f, f.continuous, fun C hC B hB N => ?_⟩
  by_contra! h
  obtain ⟨j : ℕ, hj⟩ := exists_nat_gt C
  let K := max j N
  let M := B + ∑ k ∈ range K, ‖G k g‖
  obtain ⟨k, hk⟩ := hg M
  have hBM : B ≤ M := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  by_cases hcut : k < K
  · have hterm : ‖G k g‖ ≤ ∑ l ∈ range K, ‖G l g‖ :=
      single_le_sum (fun l _ => norm_nonneg (G l g)) (mem_range.mpr hcut)
    exact (not_lt_of_ge (hterm.trans (le_add_of_nonneg_left hB))) hk
  · have hkK := Nat.le_of_not_gt hcut
    have hn : N ≤ r k := ((le_max_right _ _).trans hkK).trans
      ((Nat.le_succ _).trans (hr k).1)
    have hkj : j ≤ k := (le_max_left _ _).trans hkK
    have hbase : C ≤ (k : ℝ) + 1 := by
      have : (j : ℝ) ≤ k := by exact_mod_cast hkj
      linarith
    have hdiv : ‖G k g‖ ≤ B := by
      dsimp [G]
      rw [_root_.smul_apply, smul_eq_mul, abs_mul,
        abs_of_pos (inv_pos.mpr (by positivity)), ← div_eq_inv_mul]
      rw [hL]
      apply (div_le_iff₀ (by positivity)).mpr
      refine (h _ hn).trans ?_
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hC.le hbase _) hB
    exact (not_lt_of_ge (hdiv.trans hBM)) hk

private lemma aee_divergence_from_differences (hbound : H1) {nodes : ℕ → Finset ℝ}
    (hcard : ∀ n, (nodes n).card = n) (hnodes : ∀ n, ∀ x ∈ nodes n, x ∈ Set.Icc (-1 : ℝ) 1)
    {f : ℝ → ℝ}
    (hf : ∀ C > (0 : ℝ), ∀ B ≥ (0 : ℝ), ∀ N : ℕ,
      ∃ n ≥ N, B * C ^ n < |∑ x ∈ nodes n, f x * (∏ y ∈ (nodes n).erase x, (x - y))⁻¹|)
    (p : ℕ → ℝ[X]) (hdeg : ∀ᶠ n in atTop, (p n).natDegree ≤ 2 * n)
    (hm : ∀ n, ∀ x ∈ nodes n, (p n).eval x = f x) :
    ∀ᵐ t ∂(volume.restrict (Set.Icc (-1 : ℝ) 1)),
      ¬ Tendsto (fun n => (p n).eval t) atTop (𝓝 (f t)) := by
  let I := Set.Icc (-1 : ℝ) 1
  let E (B : ℕ) := {t : ℝ | ∀ n, |(p n).eval t| ≤ B}
  have hmeas (B : ℕ) : MeasurableSet (E B) := by
    change MeasurableSet {t : ℝ | ∀ n, |(p n).eval t| ≤ B}
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun n => measurableSet_le (p n).continuous.measurable.abs measurable_const
  have hnull (B : ℕ) : volume.restrict I (E B) = 0 := by
    rw [Measure.restrict_apply (hmeas B)]
    by_contra hpos
    obtain ⟨C, hC, hc⟩ := hbound (E B ∩ I) ((hmeas B).inter measurableSet_Icc) Set.inter_subset_right hpos
    obtain ⟨N, hN⟩ := eventually_atTop.mp hdeg
    obtain ⟨n, hn, hlarge⟩ := hf C hC B (by positivity) (max 1 N)
    have hnpos : 0 < n := (le_max_left 1 N).trans hn
    have hnonempty : (nodes n).Nonempty := Finset.card_pos.mp (by rw [hcard]; exact hnpos)
    have hsmall := hc (nodes n) hnonempty (hnodes n) (p n) B (by positivity)
      (by rw [hcard]; exact hN n ((le_max_right 1 N).trans hn)) (fun t ht => ht.1 n)
    have hevals : (∑ x ∈ nodes n, (p n).eval x * (∏ y ∈ (nodes n).erase x, (x - y))⁻¹) =
        ∑ x ∈ nodes n, f x * (∏ y ∈ (nodes n).erase x, (x - y))⁻¹ :=
      Finset.sum_congr rfl fun x hx => by rw [hm n x hx]
    rw [hevals, hcard] at hsmall
    exact (not_lt_of_ge hsmall) hlarge
  have he (B : ℕ) : ∀ᵐ t ∂volume.restrict I, t ∉ E B := by
    rw [ae_iff]
    simpa only [not_not, Set.ofPred_mem_eq] using hnull B
  filter_upwards [ae_all_iff.mpr he] with t ht hlim
  obtain ⟨B₀, hB₀⟩ := (Metric.isBounded_range_of_tendsto (fun n => (p n).eval t) hlim).exists_norm_le
  obtain ⟨B : ℕ, hB⟩ := exists_nat_gt B₀
  exact ht B (fun n => (by simpa only [Real.norm_eq_abs] using hB₀ _ (Set.mem_range_self n) :
    |(p n).eval t| ≤ B₀).trans hB.le)


theorem main : H1 → H2 → type_of% @Erdos1152.erdos_1152 := by
  intro hpoly hregular nodes hcard hnodes ε hε hlim
  by_cases h : ∃ C > (0 : ℝ), ∀ n, 1 ≤ n → ∀ x ∈ nodes n,
      |(∏ y ∈ (nodes n).erase x, (x - y))⁻¹| ≤ C ^ n
  · exact hregular nodes hcard hnodes h ε hε hlim
  push Not at h
  obtain ⟨f, hf, hw⟩ := function_with_large_differences hnodes
    (fun n x => (∏ y ∈ (nodes n).erase x, (x - y))⁻¹) h
  refine ⟨f, hf.continuousOn, fun p hdeg hm => aee_divergence_from_differences hpoly hcard hnodes hw p ?_ hm⟩
  have hεlt : ∀ᶠ n in atTop, ε n < 1 := hlim.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))
  filter_upwards [hεlt, eventually_ge_atTop 1] with n hεn hn
  have hdeg' := hdeg n hn
  have hR : ((p n).natDegree : ℝ) ≤ 2 * (n : ℝ) := by
    nlinarith [mul_le_mul_of_nonneg_right hεn.le (show (0 : ℝ) ≤ n by positivity)]
  exact_mod_cast hR

end OMA.R_Erdos1152_erdos_1152_R2
