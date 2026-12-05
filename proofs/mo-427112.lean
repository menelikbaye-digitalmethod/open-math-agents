import OMAStatements.S_mo_427112
import Mathlib

/-! Proof by a pointwise Cauchy-Schwarz (Sedrakyan) bound for 1 / L_n(-r), with weights
u_m = C(n,m) C(j,m) / j!, Gamma integrals, and Vandermonde's identity; strictness comes from
the first term splitting off. -/

open Real MeasureTheory Set Finset

namespace OMA.mo427112

lemma gintegrable (p : ℕ) : IntegrableOn (fun r : ℝ => exp (-r) * r ^ p) (Ioi 0) := by
  have h := Real.GammaIntegral_convergent (s := (p : ℝ) + 1) (by positivity)
  refine h.congr_fun (fun x _ => ?_) measurableSet_Ioi
  simp only [add_sub_cancel_right, Real.rpow_natCast]

lemma gint (p : ℕ) : ∫ r in Ioi (0 : ℝ), exp (-r) * r ^ p = (p.factorial : ℝ) := by
  have h := Real.Gamma_eq_integral (s := (p : ℝ) + 1) (by positivity)
  rw [Real.Gamma_nat_eq_factorial] at h
  rw [h]
  refine setIntegral_congr_fun measurableSet_Ioi (fun x _ => ?_)
  simp only [add_sub_cancel_right, Real.rpow_natCast]

lemma vandermonde (n j : ℕ) :
    ∑ m ∈ range (n + 1), n.choose m * j.choose m = (n + j).choose n := by
  rw [Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl (fun a ha => ?_)
  simp only [Finset.mem_range] at ha
  rw [show n + 1 - 1 - a = n - a by omega, Nat.choose_symm (by omega)]

lemma two_term (a b G : ℝ) (hG : 0 < G) :
    a ^ 2 + b ^ 2 / G - (a + b) ^ 2 / (1 + G) = (a * G - b) ^ 2 / (G * (1 + G)) := by
  field_simp
  ring

lemma key (n j : ℕ) (hn : 1 ≤ n) :
    ∫ r in Ioi (0 : ℝ), exp (-r) * r ^ j / OMA.S_mo_427112.lagNeg n r <
      (j.factorial : ℝ) * n.factorial * j.factorial / (n + j).factorial := by
  set c : ℕ → ℝ := fun m => (n.factorial : ℝ) / ((m.factorial : ℝ) ^ 2 * ((n - m).factorial : ℝ))
    with hcdef
  set u : ℕ → ℝ := fun m => ((n.choose m : ℝ) * (j.choose m : ℝ)) / (j.factorial : ℝ) with hudef
  set U : ℝ := ∑ m ∈ range (n + 1), u m with hUdef
  have hjf : (0 : ℝ) < j.factorial := by exact_mod_cast Nat.factorial_pos j
  have hU : U = ((n + j).choose n : ℝ) / j.factorial := by
    rw [hUdef, ← Finset.sum_div]
    congr 1
    rw [← vandermonde]
    push_cast
    rfl
  have hUpos : 0 < U := by
    rw [hU]
    have : 0 < (n + j).choose n := Nat.choose_pos (by omega)
    positivity
  have hc_pos : ∀ m, 0 < c m := fun m => by
    simp only [hcdef]
    have h1 : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
    have h2 : (0 : ℝ) < m.factorial := by exact_mod_cast Nat.factorial_pos m
    have h3 : (0 : ℝ) < (n - m).factorial := by exact_mod_cast Nat.factorial_pos _
    positivity
  have hu_nn : ∀ m, 0 ≤ u m := fun m => by simp only [hudef]; positivity
  have hu_c : ∀ m ∈ range (n + 1), u m ^ 2 / c m * ((j - m).factorial : ℝ) = u m := by
    intro m hm
    simp only [Finset.mem_range] at hm
    by_cases hmj : m ≤ j
    · have hum : u m = c m / ((j - m).factorial : ℝ) := by
        simp only [hudef, hcdef]
        rw [Nat.cast_choose ℝ (show m ≤ n by omega), Nat.cast_choose ℝ hmj]
        have h1 : (0 : ℝ) < (j - m).factorial := by exact_mod_cast Nat.factorial_pos _
        have h2 : (0 : ℝ) < m.factorial := by exact_mod_cast Nat.factorial_pos m
        have h3 : (0 : ℝ) < (n - m).factorial := by exact_mod_cast Nat.factorial_pos _
        field_simp
      have h1 : (0 : ℝ) < (j - m).factorial := by exact_mod_cast Nat.factorial_pos _
      have := hc_pos m
      rw [hum]
      field_simp
    · have : u m = 0 := by
        simp only [hudef]
        rw [Nat.choose_eq_zero_of_lt (show j < m by omega)]
        simp
      rw [this]
      simp
  have hlag : ∀ r, OMA.S_mo_427112.lagNeg n r = ∑ m ∈ range (n + 1), c m * r ^ m := fun r => rfl
  -- the comparison function
  set g : ℝ → ℝ := fun r =>
    (1 / U ^ 2) * ∑ m ∈ range (n + 1), u m ^ 2 / c m * (exp (-r) * r ^ (j - m)) with hgdef
  have hg_int : IntegrableOn g (Ioi 0) := by
    refine Integrable.const_mul ?_ _
    refine integrable_finsetSum _ (fun m _ => ?_)
    exact (gintegrable (j - m)).const_mul _
  have hg_val : ∫ r in Ioi (0 : ℝ), g r = 1 / U := by
    simp only [hgdef]
    rw [integral_const_mul, integral_finsetSum _ (fun m _ => (gintegrable (j - m)).const_mul _)]
    simp only [integral_const_mul, gint]
    rw [Finset.sum_congr rfl hu_c, ← hUdef]
    field_simp
  -- pointwise comparison
  set a : ℝ := u 0 with hadef
  set b : ℝ := ∑ i ∈ range n, u (i + 1) with hbdef
  have ha : a = 1 / j.factorial := by simp [hadef, hudef]
  have hc0 : c 0 = 1 := by
    simp only [hcdef]
    have : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
    simp [Nat.factorial_ne_zero]
  have hUab : U = a + b := by rw [hUdef, Finset.sum_range_succ', add_comm]
  have hb_nn : 0 ≤ b := Finset.sum_nonneg (fun i _ => hu_nn _)
  set R0 : ℝ := b / (a * c 1) with hR0
  have ha_pos : 0 < a := by rw [ha]; positivity
  have hR0_nn : 0 ≤ R0 := by have := hc_pos 1; positivity
  have hpt : ∀ r : ℝ, 0 < r →
      U ^ 2 / OMA.S_mo_427112.lagNeg n r ≤ ∑ m ∈ range (n + 1), u m ^ 2 / (c m * r ^ m) ∧
      (R0 < r → U ^ 2 / OMA.S_mo_427112.lagNeg n r <
        ∑ m ∈ range (n + 1), u m ^ 2 / (c m * r ^ m)) := by
    intro r hr
    set G : ℝ := ∑ i ∈ range n, c (i + 1) * r ^ (i + 1) with hGdef
    have hGpos : 0 < G := by
      apply Finset.sum_pos (fun i _ => by have := hc_pos (i + 1); positivity)
      exact ⟨0, by simp; omega⟩
    have hL : OMA.S_mo_427112.lagNeg n r = 1 + G := by
      rw [hlag, Finset.sum_range_succ', hc0, ← hGdef, pow_zero, mul_one, add_comm]
    have hT : ∑ m ∈ range (n + 1), u m ^ 2 / (c m * r ^ m) =
        a ^ 2 + ∑ i ∈ range n, u (i + 1) ^ 2 / (c (i + 1) * r ^ (i + 1)) := by
      rw [Finset.sum_range_succ', hc0]
      simp [add_comm, hadef]
    have htitu : b ^ 2 / G ≤ ∑ i ∈ range n, u (i + 1) ^ 2 / (c (i + 1) * r ^ (i + 1)) :=
      Finset.sq_sum_div_le_sum_sq_div _ _ (fun i _ => by have := hc_pos (i + 1); positivity)
    have hid := two_term a b G hGpos
    have hG1 : c 1 * r ≤ G := by
      have := Finset.single_le_sum (f := fun i => c (i + 1) * r ^ (i + 1))
        (fun i _ => by have := hc_pos (i + 1); positivity) (show 0 ∈ range n by simp; omega)
      simpa [hGdef] using this
    clear_value G
    have hGG : 0 < G * (1 + G) := mul_pos hGpos (by linarith)
    rw [hL, hT, hUab]
    refine ⟨?_, fun hr0 => ?_⟩
    · have : 0 ≤ (a * G - b) ^ 2 / (G * (1 + G)) := div_nonneg (sq_nonneg _) hGG.le
      linarith
    · have hc1 := hc_pos 1
      have hlt : b < a * G := by
        have h1 : b = a * c 1 * R0 := by rw [hR0]; field_simp
        have h2 : a * c 1 * R0 < a * c 1 * r :=
          mul_lt_mul_of_pos_left hr0 (mul_pos ha_pos hc1)
        have h3 : a * (c 1 * r) ≤ a * G := mul_le_mul_of_nonneg_left hG1 ha_pos.le
        rw [← mul_assoc] at h3
        linarith
      have : 0 < (a * G - b) ^ 2 / (G * (1 + G)) :=
        div_pos (pow_pos (by linarith) 2) hGG
      linarith
  -- rewrite g pointwise
  have hg_eq : ∀ r : ℝ, 0 < r → g r =
      exp (-r) * r ^ j * (∑ m ∈ range (n + 1), u m ^ 2 / (c m * r ^ m)) / U ^ 2 := by
    intro r hr
    simp only [hgdef]
    rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl (fun m hm => ?_)
    by_cases hmj : m ≤ j
    · have hrm : r ^ j = r ^ (j - m) * r ^ m := by
        rw [← pow_add, Nat.sub_add_cancel hmj]
      rw [hrm]
      have := hc_pos m
      have : 0 < r ^ m := by positivity
      field_simp
    · have : u m = 0 := by
        simp only [hudef]
        rw [Nat.choose_eq_zero_of_lt (show j < m by omega)]
        simp
      rw [this]
      simp
  set f : ℝ → ℝ := fun r => exp (-r) * r ^ j / OMA.S_mo_427112.lagNeg n r with hfdef
  have hf_le : ∀ r : ℝ, 0 < r → f r ≤ g r := by
    intro r hr
    have hL : 0 < OMA.S_mo_427112.lagNeg n r := by
      rw [hlag]
      exact Finset.sum_pos (fun m _ => by have := hc_pos m; positivity) ⟨0, by simp⟩
    rw [hg_eq r hr]
    simp only [hfdef]
    have h := (hpt r hr).1
    rw [div_le_iff₀ hL] at h
    rw [div_le_div_iff₀ hL (by positivity)]
    have he : 0 ≤ exp (-r) * r ^ j := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h he]
  have hf_lt : ∀ r : ℝ, R0 < r → f r < g r := by
    intro r hr0
    have hr : 0 < r := lt_of_le_of_lt hR0_nn hr0
    have hL : 0 < OMA.S_mo_427112.lagNeg n r := by
      rw [hlag]
      exact Finset.sum_pos (fun m _ => by have := hc_pos m; positivity) ⟨0, by simp⟩
    rw [hg_eq r hr]
    simp only [hfdef]
    have h := (hpt r hr).2 hr0
    rw [div_lt_iff₀ hL] at h
    rw [div_lt_div_iff₀ hL (by positivity)]
    have he : 0 < exp (-r) * r ^ j := by positivity
    nlinarith [mul_lt_mul_of_pos_left h he]
  have hf_meas : AEStronglyMeasurable f (volume.restrict (Ioi 0)) := by
    apply Measurable.aestronglyMeasurable
    simp only [hfdef, hlag]
    fun_prop
  have hf_int : IntegrableOn f (Ioi 0) := by
    refine Integrable.mono' hg_int hf_meas ?_
    rw [ae_restrict_iff' measurableSet_Ioi]
    refine Filter.Eventually.of_forall (fun r hr => ?_)
    have hr' : (0 : ℝ) < r := hr
    have hL : 0 < OMA.S_mo_427112.lagNeg n r := by
      rw [hlag]
      exact Finset.sum_pos (fun m _ => by have := hc_pos m; positivity) ⟨0, by simp⟩
    have : 0 ≤ f r := by simp only [hfdef]; positivity
    rw [Real.norm_eq_abs, abs_of_nonneg this]
    exact hf_le r hr
  have hlt : ∫ r in Ioi (0 : ℝ), f r < ∫ r in Ioi (0 : ℝ), g r := by
    rw [← sub_pos, ← integral_sub hg_int hf_int]
    rw [setIntegral_pos_iff_support_of_nonneg_ae]
    · have hsub : Ioo R0 (R0 + 1) ⊆ Function.support (fun r => g r - f r) ∩ Ioi 0 := by
        intro r hr
        refine ⟨?_, lt_of_le_of_lt hR0_nn hr.1⟩
        have := hf_lt r hr.1
        simp only [Function.mem_support]
        linarith
      refine lt_of_lt_of_le ?_ (measure_mono hsub)
      simp
    · rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Ioi]
      refine Filter.Eventually.of_forall (fun r hr => ?_)
      have := hf_le r hr
      simp only [Pi.zero_apply]
      linarith
    · exact hg_int.sub hf_int
  have hfin : 1 / U = (j.factorial : ℝ) * n.factorial * j.factorial / (n + j).factorial := by
    rw [hU]
    have h := Nat.choose_mul_factorial_mul_factorial (show n ≤ n + j by omega)
    rw [show n + j - n = j by omega] at h
    have h' : ((n + j).choose n : ℝ) * n.factorial * j.factorial = (n + j).factorial := by
      exact_mod_cast h
    have : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
    rw [← h']
    have : (0 : ℝ) < (n + j).choose n := by exact_mod_cast Nat.choose_pos (by omega)
    field_simp
  calc ∫ r in Ioi (0 : ℝ), exp (-r) * r ^ j / OMA.S_mo_427112.lagNeg n r
      = ∫ r in Ioi (0 : ℝ), f r := rfl
    _ < ∫ r in Ioi (0 : ℝ), g r := hlt
    _ = _ := by rw [hg_val, hfin]

end OMA.mo427112

theorem OMA.solution : type_of% @OMA.S_mo_427112.main := by
  intro k n hn hnk
  obtain ⟨j, rfl⟩ : ∃ j, k = n + j := ⟨k - n, by omega⟩
  have hk := OMA.mo427112.key n j hn
  simp only [OMA.S_mo_427112.A]
  rw [show n + j - n = j by omega]
  have h1 : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  have h2 : (0 : ℝ) < j.factorial := by exact_mod_cast Nat.factorial_pos j
  have h3 : (0 : ℝ) < (n + j).factorial := by exact_mod_cast Nat.factorial_pos _
  have hpos : 0 < ((n + j).factorial : ℝ) / (n.factorial * (j.factorial : ℝ) ^ 2) := by positivity
  calc ((n + j).factorial : ℝ) / (n.factorial * (j.factorial : ℝ) ^ 2) *
        ∫ r in Ioi (0 : ℝ), exp (-r) * r ^ j / OMA.S_mo_427112.lagNeg n r
      < ((n + j).factorial : ℝ) / (n.factorial * (j.factorial : ℝ) ^ 2) *
        ((j.factorial : ℝ) * n.factorial * j.factorial / (n + j).factorial) :=
        mul_lt_mul_of_pos_left hk hpos
    _ = 1 := by field_simp
