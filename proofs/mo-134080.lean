import OMAStatements.S_mo_134080
import Mathlib

open OMA.S_mo_134080
open scoped Topology

private lemma pdf_pos (b s x : ℝ) (hs : 0 < s) : 0 < pdf b s x := by
  unfold pdf
  have hpi : 0 < 2 * Real.pi := by positivity
  have hden : 0 < s * Real.sqrt (2 * Real.pi) := mul_pos hs (Real.sqrt_pos.mpr hpi)
  exact div_pos (Real.exp_pos _) hden

private lemma pdf_le_inv (b s x : ℝ) (hs : 0 < s) :
    pdf b s x ≤ 1 / (s * Real.sqrt (2 * Real.pi)) := by
  unfold pdf
  have hpi : 0 < 2 * Real.pi := by positivity
  have hden : 0 < s * Real.sqrt (2 * Real.pi) := mul_pos hs (Real.sqrt_pos.mpr hpi)
  apply div_le_div_of_nonneg_right _ hden.le
  rw [Real.exp_le_one_iff, neg_div]
  have h1 : 0 ≤ (x - b) ^ 2 / (2 * s ^ 2) := by positivity
  linarith

private lemma continuous_pdf (b s : ℝ) : Continuous (pdf b s) := by
  unfold pdf
  fun_prop

private lemma continuous_mix {n : ℕ} (w μ σ : Fin n → ℝ) : Continuous (mix w μ σ) := by
  unfold mix
  exact continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_pdf (μ i) (σ i))

private lemma integrable_pdf (b s : ℝ) (hs : 0 < s) : MeasureTheory.Integrable (pdf b s) := by
  have ha : 0 < (1 : ℝ) / (2 * s ^ 2) := by positivity
  have h1 : MeasureTheory.Integrable (fun x : ℝ => Real.exp (-(1 / (2 * s ^ 2)) * (x - b) ^ 2)) :=
    (integrable_exp_neg_mul_sq ha).comp_sub_right b
  have h2 : (fun x : ℝ => Real.exp (-(1 / (2 * s ^ 2)) * (x - b) ^ 2) / (s * Real.sqrt (2 * Real.pi))) =
      pdf b s := by
    ext x
    unfold pdf
    congr 2
    ring
  rw [← h2]
  exact h1.div_const _

private lemma integral_pdf (b s : ℝ) (hs : 0 < s) : ∫ x : ℝ, pdf b s x = 1 := by
  have h1 : (fun x : ℝ => pdf b s x) =
      fun x : ℝ => Real.exp (-(1 / (2 * s ^ 2)) * (x - b) ^ 2) / (s * Real.sqrt (2 * Real.pi)) := by
    ext x
    unfold pdf
    congr 2
    ring
  rw [h1, MeasureTheory.integral_div,
    MeasureTheory.integral_sub_right_eq_self (f := fun x : ℝ => Real.exp (-(1 / (2 * s ^ 2)) * x ^ 2)) b,
    integral_gaussian]
  have hpi : 0 < 2 * Real.pi := by positivity
  have hden : s * Real.sqrt (2 * Real.pi) ≠ 0 :=
    (mul_pos hs (Real.sqrt_pos.mpr hpi)).ne'
  have hsq : Real.sqrt (Real.pi / (1 / (2 * s ^ 2))) = s * Real.sqrt (2 * Real.pi) := by
    rw [div_div_eq_mul_div, div_one, show Real.pi * (2 * s ^ 2) = s ^ 2 * (2 * Real.pi) by ring,
      Real.sqrt_mul (sq_nonneg s), Real.sqrt_sq hs.le]
  rw [hsq, div_self hden]

private lemma integrable_mix {n : ℕ} (w μ σ : Fin n → ℝ) (hσ : ∀ i, 0 < σ i) :
    MeasureTheory.Integrable (mix w μ σ) := by
  unfold mix
  exact MeasureTheory.integrable_finsetSum _ fun i _ => (integrable_pdf (μ i) (σ i) (hσ i)).const_mul (w i)

private lemma integral_mix {n : ℕ} (w μ σ : Fin n → ℝ) (hw : ∑ i, w i = 1) (hσ : ∀ i, 0 < σ i) :
    ∫ x : ℝ, mix w μ σ x = 1 := by
  unfold mix
  rw [MeasureTheory.integral_finsetSum _ fun i _ => (integrable_pdf (μ i) (σ i) (hσ i)).const_mul (w i)]
  simp_rw [MeasureTheory.integral_const_mul, integral_pdf _ _ (hσ _), mul_one]
  exact hw

private lemma exists_pos_mix {n : ℕ} (w μ σ : Fin n → ℝ) (hw : ∑ i, w i = 1)
    (hσ : ∀ i, 0 < σ i) (hf : ∀ x, 0 ≤ mix w μ σ x) :
    ∃ x₀ : ℝ, 0 < mix w μ σ x₀ := by
  by_contra h
  push Not at h
  have hzero : mix w μ σ = 0 := by
    ext x
    exact le_antisymm (h x) (hf x)
  have hint := integral_mix w μ σ hw hσ
  rw [hzero] at hint
  simp at hint

private lemma exp_neg_le_inv {u : ℝ} (hu : 0 < u) : Real.exp (-u) ≤ u⁻¹ := by
  rw [Real.exp_neg]
  have h1 : u < Real.exp u := by linarith [Real.add_one_le_exp u]
  exact inv_anti₀ hu h1.le

private lemma mix_le_const {n : ℕ} (w μ σ : Fin n → ℝ) (hσ : ∀ i, 0 < σ i) (x : ℝ) :
    mix w μ σ x ≤ ∑ i, |w i| / (σ i * Real.sqrt (2 * Real.pi)) := by
  unfold mix
  apply Finset.sum_le_sum
  intro i _
  have hpos : 0 ≤ pdf (μ i) (σ i) x := (pdf_pos (μ i) (σ i) x (hσ i)).le
  calc w i * pdf (μ i) (σ i) x
      ≤ |w i| * pdf (μ i) (σ i) x := mul_le_mul_of_nonneg_right (le_abs_self (w i)) hpos
    _ ≤ |w i| * (1 / (σ i * Real.sqrt (2 * Real.pi))) :=
        mul_le_mul_of_nonneg_left (pdf_le_inv (μ i) (σ i) x (hσ i)) (abs_nonneg _)
    _ = |w i| / (σ i * Real.sqrt (2 * Real.pi)) := by ring

private lemma mix_vanish_at_infty {n : ℕ} (w μ σ : Fin n → ℝ) (hσ : ∀ i, 0 < σ i)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℝ, 0 < R ∧ ∀ x : ℝ, R ≤ |x| → mix w μ σ x ≤ ε := by
  set A : ℝ := ∑ i, 2 * |w i| * σ i / Real.sqrt (2 * Real.pi)
  have hA : 0 ≤ A := Finset.sum_nonneg fun i _ => by
    have := hσ i
    positivity
  set d : ℝ := 1 + Real.sqrt (A / ε)
  have hd : 0 < d := by positivity
  have hd2 : A / ε ≤ d ^ 2 := by
    have h1 : Real.sqrt (A / ε) ≤ d := by linarith
    have h2 : 0 ≤ Real.sqrt (A / ε) := Real.sqrt_nonneg _
    calc A / ε = Real.sqrt (A / ε) ^ 2 := (Real.sq_sqrt (div_nonneg hA hε.le)).symm
      _ ≤ d ^ 2 := sq_le_sq' (by linarith) h1
  set R : ℝ := (∑ i, |μ i|) + d
  have hR : 0 < R := by
    have hsum : 0 ≤ ∑ i, |μ i| := Finset.sum_nonneg fun i _ => abs_nonneg _
    linarith
  refine ⟨R, hR, fun x hx => ?_⟩
  have hterm : ∀ i : Fin n, w i * pdf (μ i) (σ i) x ≤
      (2 * |w i| * σ i / Real.sqrt (2 * Real.pi)) / d ^ 2 := by
    intro i
    have hσi : 0 < σ i := hσ i
    have hpi : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
    have hμ : |μ i| ≤ ∑ j, |μ j| :=
      Finset.single_le_sum (fun j _ => abs_nonneg (μ j)) (Finset.mem_univ i)
    have hxb : d ≤ |x - μ i| := by
      have htri : |x| - |μ i| ≤ |x - μ i| := abs_sub_abs_le_abs_sub x (μ i)
      linarith
    have hsq : d ^ 2 ≤ (x - μ i) ^ 2 := by
      have := sq_le_sq' (by linarith [abs_nonneg (x - μ i)]) hxb
      simpa [sq_abs] using this
    have hu : 0 < d ^ 2 / (2 * σ i ^ 2) := by positivity
    have hexp : Real.exp (-((x - μ i) ^ 2) / (2 * σ i ^ 2)) ≤ 2 * σ i ^ 2 / d ^ 2 := by
      have hle : -((x - μ i) ^ 2) / (2 * σ i ^ 2) ≤ -(d ^ 2 / (2 * σ i ^ 2)) := by
        rw [neg_div]
        exact neg_le_neg (div_le_div_of_nonneg_right hsq (by positivity))
      calc Real.exp (-((x - μ i) ^ 2) / (2 * σ i ^ 2))
          ≤ Real.exp (-(d ^ 2 / (2 * σ i ^ 2))) := Real.exp_le_exp.mpr hle
        _ ≤ (d ^ 2 / (2 * σ i ^ 2))⁻¹ := exp_neg_le_inv hu
        _ = 2 * σ i ^ 2 / d ^ 2 := by rw [inv_div]
    have hpdf : pdf (μ i) (σ i) x ≤ (2 * σ i / Real.sqrt (2 * Real.pi)) / d ^ 2 := by
      unfold pdf
      calc Real.exp (-((x - μ i) ^ 2) / (2 * σ i ^ 2)) / (σ i * Real.sqrt (2 * Real.pi))
          ≤ (2 * σ i ^ 2 / d ^ 2) / (σ i * Real.sqrt (2 * Real.pi)) :=
            div_le_div_of_nonneg_right hexp (mul_pos hσi hpi).le
        _ = (2 * σ i / Real.sqrt (2 * Real.pi)) / d ^ 2 := by
            field_simp [hσi.ne', hpi.ne', hd.ne']
    calc w i * pdf (μ i) (σ i) x
        ≤ |w i| * pdf (μ i) (σ i) x :=
          mul_le_mul_of_nonneg_right (le_abs_self (w i)) (pdf_pos (μ i) (σ i) x hσi).le
      _ ≤ |w i| * ((2 * σ i / Real.sqrt (2 * Real.pi)) / d ^ 2) :=
          mul_le_mul_of_nonneg_left hpdf (abs_nonneg _)
      _ = (2 * |w i| * σ i / Real.sqrt (2 * Real.pi)) / d ^ 2 := by ring
  unfold mix
  calc ∑ i, w i * pdf (μ i) (σ i) x
      ≤ ∑ i, (2 * |w i| * σ i / Real.sqrt (2 * Real.pi)) / d ^ 2 :=
        Finset.sum_le_sum fun i _ => hterm i
    _ = A / d ^ 2 := by rw [← Finset.sum_div]
    _ ≤ ε := by
        rw [div_le_iff₀ (sq_pos_of_pos hd)]
        have := (div_le_iff₀ hε).mp hd2
        linarith

private lemma mem_printedHeights_of_pos {n : ℕ} (w μ σ : Fin n → ℝ) (hσ : ∀ i, 0 < σ i)
    {ε : ℝ} (hε : 0 < ε) : ε ∈ printedHeights (mix w μ σ) := by
  set C : ℝ := ∑ i, |w i| / (σ i * Real.sqrt (2 * Real.pi))
  have hC : 0 ≤ C := Finset.sum_nonneg fun i _ => by
    have := hσ i
    positivity
  obtain ⟨R, hR, hvan⟩ := mix_vanish_at_infty w μ σ hσ hε
  set b : ℝ := R + 1
  set u : ℝ := C / ε + 1
  have hu : 0 < u := by positivity
  set c : ℝ := 1 / Real.sqrt (2 * u)
  have hc : 0 < c := by positivity
  refine ⟨b, c, hc, fun x => ?_⟩
  by_cases hx : R ≤ |x|
  · have hle : mix w μ σ x ≤ ε := hvan x hx
    have hexp : 1 ≤ Real.exp ((x - b) ^ 2 / (2 * c ^ 2)) :=
      Real.one_le_exp (by positivity)
    calc mix w μ σ x ≤ ε := hle
      _ = ε * 1 := (mul_one ε).symm
      _ ≤ ε * Real.exp ((x - b) ^ 2 / (2 * c ^ 2)) :=
          mul_le_mul_of_nonneg_left hexp hε.le
  · push Not at hx
    have hxR : x < R := (le_abs_self x).trans_lt hx
    have hxb : 1 ≤ (x - b) ^ 2 := by
      have : b - x ≥ 1 := by linarith
      nlinarith
    have hc2 : 1 / (2 * c ^ 2) = u := by
      have hsq : c ^ 2 = 1 / (2 * u) := by
        dsimp [c]
        rw [div_pow, one_pow, Real.sq_sqrt (by positivity)]
      rw [hsq]
      field_simp [hu.ne']
    have hu_le : u ≤ (x - b) ^ 2 / (2 * c ^ 2) := by
      rw [← hc2]
      exact div_le_div_of_nonneg_right hxb (by positivity)
    have hCu : C ≤ ε * Real.exp u := by
      have h1 : C / ε ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
      have h2 := (div_le_iff₀ hε).mp h1
      linarith
    calc mix w μ σ x ≤ C := mix_le_const w μ σ hσ x
      _ ≤ ε * Real.exp u := hCu
      _ ≤ ε * Real.exp ((x - b) ^ 2 / (2 * c ^ 2)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hu_le) hε.le

private lemma proposal_fst_ge_one {n : ℕ} (w μ σ : Fin n → ℝ) (hw : ∑ i, w i = 1)
    (hσ : ∀ i, 0 < σ i) {p : ℝ × ℝ × ℝ} (hp : p ∈ proposals (mix w μ σ)) :
    1 ≤ p.1 := by
  rcases p with ⟨M, b, s⟩
  rcases hp with ⟨hs, hle⟩
  have h1 : ∫ x : ℝ, mix w μ σ x ≤ ∫ x : ℝ, M * pdf b s x :=
    MeasureTheory.integral_mono (integrable_mix w μ σ hσ)
      ((integrable_pdf b s hs).const_mul M) hle
  rw [integral_mix w μ σ hw hσ, MeasureTheory.integral_const_mul, integral_pdf b s hs, mul_one] at h1
  exact h1

private lemma proposals_nonempty {n : ℕ} (w μ σ : Fin n → ℝ) (hσ : ∀ i, 0 < σ i) :
    (proposals (mix w μ σ)).Nonempty := by
  set s₀ : ℝ := 1 + ∑ i, σ i
  have hs₀ : 0 < s₀ := by
    have : 0 ≤ ∑ i, σ i := Finset.sum_nonneg fun i _ => (hσ i).le
    linarith
  have hσ_lt : ∀ i, σ i < s₀ := fun i => by
    have hle : σ i ≤ ∑ j, σ j :=
      Finset.single_le_sum (fun j _ => (hσ j).le) (Finset.mem_univ i)
    linarith
  have hd_pos : ∀ i, 0 < s₀ ^ 2 - σ i ^ 2 := fun i => by
    nlinarith [hσ i, hσ_lt i]
  set K : Fin n → ℝ := fun i =>
    (s₀ / σ i) * Real.exp (μ i ^ 2 / (2 * (s₀ ^ 2 - σ i ^ 2)))
  set M₀ : ℝ := ∑ i, |w i| * K i
  refine ⟨(M₀, 0, s₀), hs₀, fun x => ?_⟩
  have hterm : ∀ i : Fin n, w i * pdf (μ i) (σ i) x ≤ |w i| * K i * pdf 0 s₀ x := by
    intro i
    have hσi : 0 < σ i := hσ i
    have hdi : 0 < s₀ ^ 2 - σ i ^ 2 := hd_pos i
    have hpi : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
    have hexp_le : -((x - μ i) ^ 2) / (2 * σ i ^ 2) ≤
        μ i ^ 2 / (2 * (s₀ ^ 2 - σ i ^ 2)) + -((x - 0) ^ 2) / (2 * s₀ ^ 2) := by
      have hid : μ i ^ 2 / (2 * (s₀ ^ 2 - σ i ^ 2)) + -((x - 0) ^ 2) / (2 * s₀ ^ 2) -
          (-((x - μ i) ^ 2) / (2 * σ i ^ 2)) =
          (s₀ ^ 2 - σ i ^ 2) / (2 * σ i ^ 2 * s₀ ^ 2) *
            (x - s₀ ^ 2 * μ i / (s₀ ^ 2 - σ i ^ 2)) ^ 2 := by
        field_simp [hσi.ne', hs₀.ne', hdi.ne']
        ring
      have hnn : 0 ≤ (s₀ ^ 2 - σ i ^ 2) / (2 * σ i ^ 2 * s₀ ^ 2) *
          (x - s₀ ^ 2 * μ i / (s₀ ^ 2 - σ i ^ 2)) ^ 2 := by positivity
      linarith
    have hpdf : pdf (μ i) (σ i) x ≤ K i * pdf 0 s₀ x := by
      unfold pdf
      dsimp [K]
      calc Real.exp (-((x - μ i) ^ 2) / (2 * σ i ^ 2)) / (σ i * Real.sqrt (2 * Real.pi))
          ≤ Real.exp (μ i ^ 2 / (2 * (s₀ ^ 2 - σ i ^ 2)) + -((x - 0) ^ 2) / (2 * s₀ ^ 2)) /
              (σ i * Real.sqrt (2 * Real.pi)) :=
            div_le_div_of_nonneg_right (Real.exp_le_exp.mpr hexp_le) (mul_pos hσi hpi).le
        _ = (s₀ / σ i) * Real.exp (μ i ^ 2 / (2 * (s₀ ^ 2 - σ i ^ 2))) *
              (Real.exp (-((x - 0) ^ 2) / (2 * s₀ ^ 2)) / (s₀ * Real.sqrt (2 * Real.pi))) := by
            rw [Real.exp_add]
            field_simp [hσi.ne', hs₀.ne', hpi.ne']
    calc w i * pdf (μ i) (σ i) x
        ≤ |w i| * pdf (μ i) (σ i) x :=
          mul_le_mul_of_nonneg_right (le_abs_self (w i)) (pdf_pos (μ i) (σ i) x hσi).le
      _ ≤ |w i| * (K i * pdf 0 s₀ x) := mul_le_mul_of_nonneg_left hpdf (abs_nonneg _)
      _ = |w i| * K i * pdf 0 s₀ x := by ring
  unfold mix
  calc ∑ i, w i * pdf (μ i) (σ i) x
      ≤ ∑ i, |w i| * K i * pdf 0 s₀ x := Finset.sum_le_sum fun i _ => hterm i
    _ = M₀ * pdf 0 s₀ x := by rw [← Finset.sum_mul]

private lemma exists_minimizer {n : ℕ} (w μ σ : Fin n → ℝ) (hw : ∑ i, w i = 1)
    (hσ : ∀ i, 0 < σ i) (hf : ∀ x, 0 ≤ mix w μ σ x) :
    ∃ p : ℝ × ℝ × ℝ, p ∈ proposals (mix w μ σ) ∧
      ∀ q ∈ proposals (mix w μ σ), p.1 ≤ q.1 := by
  set f := mix w μ σ
  set S : Set ℝ := Prod.fst '' proposals f
  have hS_ne : S.Nonempty := (proposals_nonempty w μ σ hσ).image Prod.fst
  have hS_bdd : BddBelow S := ⟨1, by rintro M ⟨p, hp, rfl⟩; exact proposal_fst_ge_one w μ σ hw hσ hp⟩
  set M_star : ℝ := sInf S
  have hM_ge : 1 ≤ M_star := le_csInf hS_ne (by rintro M ⟨p, hp, rfl⟩; exact proposal_fst_ge_one w μ σ hw hσ hp)
  have hM1_pos : 0 < M_star + 1 := by linarith
  -- Choose minimizing sequence
  have hseq : ∀ k : ℕ, ∃ p ∈ proposals f, p.1 < M_star + 1 / ((k : ℝ) + 1) := by
    intro k
    have hlt : M_star < M_star + 1 / ((k : ℝ) + 1) := by
      have : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      linarith
    obtain ⟨M, ⟨p, hp, rfl⟩, hM⟩ := exists_lt_of_csInf_lt hS_ne hlt
    exact ⟨p, hp, hM⟩
  choose p hp_mem hp_lt using hseq
  -- Positive point x₀ and local lower bound on [x₀ - δ, x₀ + δ]
  obtain ⟨x₀, hx₀⟩ := exists_pos_mix w μ σ hw hσ hf
  have hcont : ContinuousAt f x₀ := (continuous_mix w μ σ).continuousAt
  obtain ⟨δ₀, hδ₀, hball⟩ := Metric.continuousAt_iff.mp hcont (f x₀ / 2) (by linarith)
  set δ : ℝ := δ₀ / 2
  have hδ : 0 < δ := by positivity
  have hloc : ∀ x : ℝ, |x - x₀| ≤ δ → f x₀ / 2 ≤ f x := by
    intro x hx
    have hdist : dist x x₀ < δ₀ := by
      rw [Real.dist_eq]
      dsimp [δ] at hx
      linarith
    have hfx := hball hdist
    rw [Real.dist_eq] at hfx
    have := (abs_lt.mp hfx).1
    linarith
  -- Compact box parameters
  have hpi : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  set s_max : ℝ := (M_star + 1) / (f x₀ * Real.sqrt (2 * Real.pi))
  set s_min : ℝ := (f x₀ * δ ^ 2 * Real.sqrt (2 * Real.pi)) / (4 * (M_star + 1))
  have hs_max_pos : 0 < s_max := by positivity
  have hs_min_pos : 0 < s_min := by positivity
  set R_b : ℝ := Real.sqrt (2 * s_max ^ 2 * ((M_star + 1) / (f x₀ * s_min * Real.sqrt (2 * Real.pi))))
  set B : ℝ := |x₀| + R_b
  -- Show p k lies in the compact box for all k
  set K : Set (ℝ × ℝ × ℝ) := Set.Icc 1 (M_star + 1) ×ˢ (Set.Icc (-B) B ×ˢ Set.Icc s_min s_max)
  have hK_compact : IsCompact K :=
    isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hp_in_K : ∀ k : ℕ, p k ∈ K := by
    intro k
    have hmem := hp_mem k
    have hs_pos : 0 < (p k).2.2 := hmem.1
    have hM_lo : 1 ≤ (p k).1 := proposal_fst_ge_one w μ σ hw hσ hmem
    have hM_hi : (p k).1 ≤ M_star + 1 := by
      have h1 : (1 : ℝ) / ((k : ℝ) + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]
        linarith [Nat.cast_nonneg (α := ℝ) k]
      linarith [hp_lt k]
    -- Upper bound on s
    have hs_hi : (p k).2.2 ≤ s_max := by
      have hfx₀ : f x₀ ≤ (p k).1 * pdf (p k).2.1 (p k).2.2 x₀ := hmem.2 x₀
      have h1 : f x₀ ≤ (M_star + 1) * (1 / ((p k).2.2 * Real.sqrt (2 * Real.pi))) :=
        hfx₀.trans ((mul_le_mul_of_nonneg_right hM_hi (pdf_pos _ _ _ hs_pos).le).trans
          (mul_le_mul_of_nonneg_left (pdf_le_inv _ _ _ hs_pos) hM1_pos.le))
      have h2 : f x₀ * ((p k).2.2 * Real.sqrt (2 * Real.pi)) ≤ M_star + 1 := by
        have hden : 0 < (p k).2.2 * Real.sqrt (2 * Real.pi) := mul_pos hs_pos hpi
        rw [mul_one_div] at h1
        exact (le_div_iff₀ hden).mp h1
      dsimp [s_max]
      rw [le_div_iff₀ (mul_pos hx₀ hpi)]
      linarith
    -- Lower bound on s
    have hs_lo : s_min ≤ (p k).2.2 := by
      have hex : ∃ x : ℝ, |x - x₀| ≤ δ ∧ δ ≤ |x - (p k).2.1| := by
        by_cases hb : (p k).2.1 ≤ x₀
        · refine ⟨x₀ + δ, ?_, ?_⟩
          · simp [abs_of_pos hδ]
          · have : δ ≤ x₀ + δ - (p k).2.1 := by linarith
            exact this.trans (le_abs_self _)
        · refine ⟨x₀ - δ, ?_, ?_⟩
          · simp [abs_of_pos hδ]
          · have : δ ≤ (p k).2.1 - (x₀ - δ) := by linarith
            calc δ ≤ (p k).2.1 - (x₀ - δ) := this
              _ ≤ |(p k).2.1 - (x₀ - δ)| := le_abs_self _
              _ = |x₀ - δ - (p k).2.1| := abs_sub_comm _ _
      obtain ⟨x, hx1, hx2⟩ := hex
      have hfx : f x₀ / 2 ≤ f x := hloc x hx1
      have hsq : δ ^ 2 ≤ (x - (p k).2.1) ^ 2 := by
        have := sq_le_sq' (by linarith [abs_nonneg (x - (p k).2.1)]) hx2
        simpa [sq_abs] using this
      have hu : 0 < δ ^ 2 / (2 * (p k).2.2 ^ 2) := by positivity
      have hexp : Real.exp (-((x - (p k).2.1) ^ 2) / (2 * (p k).2.2 ^ 2)) ≤
          2 * (p k).2.2 ^ 2 / δ ^ 2 := by
        have hle : -((x - (p k).2.1) ^ 2) / (2 * (p k).2.2 ^ 2) ≤
            -(δ ^ 2 / (2 * (p k).2.2 ^ 2)) := by
          rw [neg_div]
          exact neg_le_neg (div_le_div_of_nonneg_right hsq (by positivity))
        calc Real.exp (-((x - (p k).2.1) ^ 2) / (2 * (p k).2.2 ^ 2))
            ≤ Real.exp (-(δ ^ 2 / (2 * (p k).2.2 ^ 2))) := Real.exp_le_exp.mpr hle
          _ ≤ (δ ^ 2 / (2 * (p k).2.2 ^ 2))⁻¹ := exp_neg_le_inv hu
          _ = 2 * (p k).2.2 ^ 2 / δ ^ 2 := by rw [inv_div]
      have hpdf : pdf (p k).2.1 (p k).2.2 x ≤ 2 * (p k).2.2 / (δ ^ 2 * Real.sqrt (2 * Real.pi)) := by
        unfold pdf
        calc Real.exp (-((x - (p k).2.1) ^ 2) / (2 * (p k).2.2 ^ 2)) /
              ((p k).2.2 * Real.sqrt (2 * Real.pi))
            ≤ (2 * (p k).2.2 ^ 2 / δ ^ 2) / ((p k).2.2 * Real.sqrt (2 * Real.pi)) :=
              div_le_div_of_nonneg_right hexp (mul_pos hs_pos hpi).le
          _ = 2 * (p k).2.2 / (δ ^ 2 * Real.sqrt (2 * Real.pi)) := by
              field_simp [hs_pos.ne', hpi.ne', hδ.ne']
      have hchain : f x₀ / 2 ≤ (M_star + 1) * (2 * (p k).2.2 / (δ ^ 2 * Real.sqrt (2 * Real.pi))) :=
        hfx.trans ((hmem.2 x).trans ((mul_le_mul_of_nonneg_right hM_hi (pdf_pos _ _ _ hs_pos).le).trans
          (mul_le_mul_of_nonneg_left hpdf hM1_pos.le)))
      dsimp [s_min]
      rw [div_le_iff₀ (by positivity)]
      have hden : 0 < δ ^ 2 * Real.sqrt (2 * Real.pi) := by positivity
      have hmul := mul_le_mul_of_nonneg_right hchain hden.le
      have hsimp : (M_star + 1) * (2 * (p k).2.2 / (δ ^ 2 * Real.sqrt (2 * Real.pi))) *
          (δ ^ 2 * Real.sqrt (2 * Real.pi)) = (M_star + 1) * (2 * (p k).2.2) := by
        field_simp [hden.ne']
      rw [hsimp] at hmul
      linarith
    -- Bound on |b|
    have hb_bd : (p k).2.1 ∈ Set.Icc (-B) B := by
      have hfx₀ : f x₀ ≤ (p k).1 * pdf (p k).2.1 (p k).2.2 x₀ := hmem.2 x₀
      set u : ℝ := (x₀ - (p k).2.1) ^ 2 / (2 * s_max ^ 2)
      have hu_nn : 0 ≤ u := by positivity
      have h1u_pos : 0 < 1 + u := by linarith
      have hexp : Real.exp (-((x₀ - (p k).2.1) ^ 2) / (2 * (p k).2.2 ^ 2)) ≤ (1 + u)⁻¹ := by
        have hsq_s : 2 * (p k).2.2 ^ 2 ≤ 2 * s_max ^ 2 := by nlinarith
        have hle1 : u ≤ (x₀ - (p k).2.1) ^ 2 / (2 * (p k).2.2 ^ 2) :=
          div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hsq_s
        have hle2 : -((x₀ - (p k).2.1) ^ 2) / (2 * (p k).2.2 ^ 2) ≤ -u := by
          rw [neg_div]
          exact neg_le_neg hle1
        calc Real.exp (-((x₀ - (p k).2.1) ^ 2) / (2 * (p k).2.2 ^ 2))
            ≤ Real.exp (-u) := Real.exp_le_exp.mpr hle2
          _ = (Real.exp u)⁻¹ := Real.exp_neg u
          _ ≤ (1 + u)⁻¹ := inv_anti₀ h1u_pos (by linarith [Real.add_one_le_exp u])
      have hpdf : pdf (p k).2.1 (p k).2.2 x₀ ≤ (1 + u)⁻¹ / (s_min * Real.sqrt (2 * Real.pi)) := by
        unfold pdf
        have hden_le : s_min * Real.sqrt (2 * Real.pi) ≤ (p k).2.2 * Real.sqrt (2 * Real.pi) :=
          mul_le_mul_of_nonneg_right hs_lo hpi.le
        calc Real.exp (-((x₀ - (p k).2.1) ^ 2) / (2 * (p k).2.2 ^ 2)) /
              ((p k).2.2 * Real.sqrt (2 * Real.pi))
            ≤ (1 + u)⁻¹ / ((p k).2.2 * Real.sqrt (2 * Real.pi)) :=
              div_le_div_of_nonneg_right hexp (mul_pos hs_pos hpi).le
          _ ≤ (1 + u)⁻¹ / (s_min * Real.sqrt (2 * Real.pi)) :=
              div_le_div_of_nonneg_left (inv_nonneg.mpr h1u_pos.le) (mul_pos hs_min_pos hpi) hden_le
      have hchain : f x₀ ≤ (M_star + 1) * ((1 + u)⁻¹ / (s_min * Real.sqrt (2 * Real.pi))) :=
        hfx₀.trans ((mul_le_mul_of_nonneg_right hM_hi (pdf_pos _ _ _ hs_pos).le).trans
          (mul_le_mul_of_nonneg_left hpdf hM1_pos.le))
      have hu_le : 1 + u ≤ (M_star + 1) / (f x₀ * s_min * Real.sqrt (2 * Real.pi)) := by
        have hden : 0 < s_min * Real.sqrt (2 * Real.pi) := mul_pos hs_min_pos hpi
        have hmul : f x₀ * ((1 + u) * (s_min * Real.sqrt (2 * Real.pi))) ≤ M_star + 1 := by
          have htmp := mul_le_mul_of_nonneg_right hchain (mul_pos h1u_pos hden).le
          have hsimp : (M_star + 1) * ((1 + u)⁻¹ / (s_min * Real.sqrt (2 * Real.pi))) *
              ((1 + u) * (s_min * Real.sqrt (2 * Real.pi))) = M_star + 1 := by
            field_simp [h1u_pos.ne', hden.ne']
          rw [hsimp] at htmp
          exact htmp
        rw [le_div_iff₀ (by positivity)]
        linarith
      have hsq_xb : (x₀ - (p k).2.1) ^ 2 ≤ R_b ^ 2 := by
        have hu' : u ≤ (M_star + 1) / (f x₀ * s_min * Real.sqrt (2 * Real.pi)) := by linarith
        have hmul := (div_le_iff₀ (show (0 : ℝ) < 2 * s_max ^ 2 by positivity)).mp hu'
        have hnn : 0 ≤ 2 * s_max ^ 2 * ((M_star + 1) / (f x₀ * s_min * Real.sqrt (2 * Real.pi))) := by
          positivity
        rw [Real.sq_sqrt hnn]
        linarith
      have habs_xb : |x₀ - (p k).2.1| ≤ R_b := by
        have hR_nn : 0 ≤ R_b := Real.sqrt_nonneg _
        rw [← Real.sqrt_sq_eq_abs]
        calc Real.sqrt ((x₀ - (p k).2.1) ^ 2)
            ≤ Real.sqrt (R_b ^ 2) := Real.sqrt_le_sqrt hsq_xb
          _ = R_b := Real.sqrt_sq hR_nn
      have habs_b : |(p k).2.1| ≤ B := by
        have h1 : |(p k).2.1| - |x₀| ≤ |(p k).2.1 - x₀| := abs_sub_abs_le_abs_sub (p k).2.1 x₀
        rw [abs_sub_comm] at h1
        dsimp [B]
        linarith
      exact abs_le.mp habs_b
    exact ⟨⟨hM_lo, hM_hi⟩, hb_bd, ⟨hs_lo, hs_hi⟩⟩
  -- Extract convergent subsequence
  obtain ⟨p_star, hp_star_K, φ, hφ_mono, hp_tendsto⟩ := hK_compact.tendsto_subseq hp_in_K
  have hs_star_pos : 0 < p_star.2.2 := lt_of_lt_of_le hs_min_pos hp_star_K.2.2.1
  -- Show p_star.1 = M_star
  have hfst_tendsto : Filter.Tendsto (fun k => (p (φ k)).1) Filter.atTop (𝓝 p_star.1) :=
    continuous_fst.continuousAt.tendsto.comp hp_tendsto
  have hfst_M : Filter.Tendsto (fun k => (p k).1) Filter.atTop (𝓝 M_star) := by
    have hupper : Filter.Tendsto (fun k : ℕ => M_star + 1 / ((k : ℝ) + 1)) Filter.atTop (𝓝 M_star) := by
      have h0 : Filter.Tendsto (fun k : ℕ => M_star + 1 / ((k : ℝ) + 1)) Filter.atTop (𝓝 (M_star + 0)) :=
        tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
      simpa using h0
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
      (fun k => csInf_le hS_bdd ⟨p k, hp_mem k, rfl⟩)
      (fun k => (hp_lt k).le)
  have hfst_M' : Filter.Tendsto (fun k => (p (φ k)).1) Filter.atTop (𝓝 M_star) :=
    hfst_M.comp hφ_mono.tendsto_atTop
  have hp_star_fst : p_star.1 = M_star := tendsto_nhds_unique hfst_tendsto hfst_M'
  -- Show p_star ∈ proposals f
  have hp_star_mem : p_star ∈ proposals f := by
    refine ⟨hs_star_pos, fun x => ?_⟩
    have hcont_eval : ContinuousAt (fun q : ℝ × ℝ × ℝ => q.1 * pdf q.2.1 q.2.2 x) p_star := by
      unfold pdf
      have hden_ne : p_star.2.2 * Real.sqrt (2 * Real.pi) ≠ 0 :=
        (mul_pos hs_star_pos hpi).ne'
      have h2s_ne : 2 * p_star.2.2 ^ 2 ≠ 0 := by positivity
      fun_prop (disch := assumption)
    have htend : Filter.Tendsto (fun k => (p (φ k)).1 * pdf (p (φ k)).2.1 (p (φ k)).2.2 x)
        Filter.atTop (𝓝 (p_star.1 * pdf p_star.2.1 p_star.2.2 x)) :=
      hcont_eval.tendsto.comp hp_tendsto
    exact ge_of_tendsto htend (Filter.Eventually.of_forall fun k => (hp_mem (φ k)).2 x)
  refine ⟨p_star, hp_star_mem, fun q hq => ?_⟩
  rw [hp_star_fst]
  exact csInf_le hS_bdd ⟨q, hq, rfl⟩

private lemma unique_minimizer {n : ℕ} (w μ σ : Fin n → ℝ) (hw : ∑ i, w i = 1)
    (hσ : ∀ i, 0 < σ i) (hf : ∀ x, 0 ≤ mix w μ σ x)
    {p₁ p₂ : ℝ × ℝ × ℝ}
    (h₁ : p₁ ∈ proposals (mix w μ σ) ∧ ∀ q ∈ proposals (mix w μ σ), p₁.1 ≤ q.1)
    (h₂ : p₂ ∈ proposals (mix w μ σ) ∧ ∀ q ∈ proposals (mix w μ σ), p₂.1 ≤ q.1) :
    p₁ = p₂ := by
  rcases p₁ with ⟨M₁, b₁, s₁⟩
  rcases p₂ with ⟨M₂, b₂, s₂⟩
  have hM_eq : M₁ = M₂ := le_antisymm (h₁.2 _ h₂.1) (h₂.2 _ h₁.1)
  subst hM_eq
  have hs₁ : 0 < s₁ := h₁.1.1
  have hs₂ : 0 < s₂ := h₂.1.1
  have hM_ge : 1 ≤ M₁ := proposal_fst_ge_one w μ σ hw hσ h₁.1
  have hM_pos : 0 < M₁ := by linarith
  -- Canonical exponential-family parameters
  set τ₁ : ℝ := 1 / (2 * s₁ ^ 2)
  set τ₂ : ℝ := 1 / (2 * s₂ ^ 2)
  set η₁ : ℝ := b₁ / s₁ ^ 2
  set η₂ : ℝ := b₂ / s₂ ^ 2
  set τ_m : ℝ := (τ₁ + τ₂) / 2
  set η_m : ℝ := (η₁ + η₂) / 2
  have hτ₁ : 0 < τ₁ := by positivity
  have hτ₂ : 0 < τ₂ := by positivity
  have hτ_m : 0 < τ_m := by positivity
  set s_m : ℝ := 1 / Real.sqrt (2 * τ_m)
  have hs_m : 0 < s_m := by positivity
  have hs_m_sq : s_m ^ 2 = 1 / (2 * τ_m) := by
    dsimp [s_m]
    rw [div_pow, one_pow, Real.sq_sqrt (by positivity)]
  set b_m : ℝ := η_m * s_m ^ 2
  set α : ℝ := s_m / Real.sqrt (s₁ * s₂)
  have hα_pos : 0 < α := by positivity
  set Δ : ℝ := (η₁ ^ 2 / (4 * τ₁) + η₂ ^ 2 / (4 * τ₂)) / 2 - η_m ^ 2 / (4 * τ_m)
  set M_m : ℝ := M₁ * α * Real.exp (-Δ)
  have hM_m_pos : 0 < M_m := by positivity
  -- Show (M_m, b_m, s_m) ∈ proposals (mix w μ σ)
  have hmid_mem : (M_m, b_m, s_m) ∈ proposals (mix w μ σ) := by
    refine ⟨hs_m, fun x => ?_⟩
    have hfx : 0 ≤ mix w μ σ x := hf x
    have hle₁ : mix w μ σ x ≤ M₁ * pdf b₁ s₁ x := h₁.1.2 x
    have hle₂ : mix w μ σ x ≤ M₁ * pdf b₂ s₂ x := h₂.1.2 x
    have hsq_le : (mix w μ σ x) ^ 2 ≤ (M₁ * pdf b₁ s₁ x) * (M₁ * pdf b₂ s₂ x) := by
      rw [sq]
      exact mul_le_mul hle₁ hle₂ hfx (mul_nonneg hM_pos.le (pdf_pos _ _ _ hs₁).le)
    have hsq_eq : (M_m * pdf b_m s_m x) ^ 2 = (M₁ * pdf b₁ s₁ x) * (M₁ * pdf b₂ s₂ x) := by
      have hpi : 0 < 2 * Real.pi := by positivity
      have hsqrt_pi : Real.sqrt (2 * Real.pi) ^ 2 = 2 * Real.pi := Real.sq_sqrt hpi.le
      have hsqrt_s : Real.sqrt (s₁ * s₂) ^ 2 = s₁ * s₂ := Real.sq_sqrt (mul_pos hs₁ hs₂).le
      have hexp_id : -2 * Δ + (-((x - b_m) ^ 2) / (2 * s_m ^ 2) + -((x - b_m) ^ 2) / (2 * s_m ^ 2)) =
          -((x - b₁) ^ 2) / (2 * s₁ ^ 2) + -((x - b₂) ^ 2) / (2 * s₂ ^ 2) := by
        dsimp [Δ, b_m]
        rw [hs_m_sq]
        dsimp [τ_m, η_m, τ₁, τ₂, η₁, η₂]
        field_simp [hs₁.ne', hs₂.ne', (show (0 : ℝ) < s₁ ^ 2 + s₂ ^ 2 by positivity).ne']
        ring
      have hLHS : (M_m * pdf b_m s_m x) ^ 2 =
          M₁ ^ 2 * Real.exp (-2 * Δ + (-((x - b_m) ^ 2) / (2 * s_m ^ 2) +
            -((x - b_m) ^ 2) / (2 * s_m ^ 2))) / (s₁ * s₂ * (2 * Real.pi)) := by
        unfold pdf
        dsimp [M_m, α]
        have hexp_sq1 : Real.exp (-Δ) ^ 2 = Real.exp (-2 * Δ) := by
          rw [sq, ← Real.exp_add]; congr 1; ring
        have hexp_sq2 : Real.exp (-((x - b_m) ^ 2) / (2 * s_m ^ 2)) ^ 2 =
            Real.exp (-((x - b_m) ^ 2) / (2 * s_m ^ 2) + -((x - b_m) ^ 2) / (2 * s_m ^ 2)) := by
          rw [sq, ← Real.exp_add]
        calc (M₁ * (s_m / Real.sqrt (s₁ * s₂)) * Real.exp (-Δ) *
              (Real.exp (-((x - b_m) ^ 2) / (2 * s_m ^ 2)) / (s_m * Real.sqrt (2 * Real.pi)))) ^ 2
            = M₁ ^ 2 * (s_m ^ 2 / Real.sqrt (s₁ * s₂) ^ 2) * Real.exp (-Δ) ^ 2 *
              (Real.exp (-((x - b_m) ^ 2) / (2 * s_m ^ 2)) ^ 2 /
                (s_m ^ 2 * Real.sqrt (2 * Real.pi) ^ 2)) := by ring
          _ = M₁ ^ 2 * (s_m ^ 2 / (s₁ * s₂)) * Real.exp (-2 * Δ) *
              (Real.exp (-((x - b_m) ^ 2) / (2 * s_m ^ 2) + -((x - b_m) ^ 2) / (2 * s_m ^ 2)) /
                (s_m ^ 2 * (2 * Real.pi))) := by
              rw [hsqrt_s, hsqrt_pi, hexp_sq1, hexp_sq2]
          _ = M₁ ^ 2 * (Real.exp (-2 * Δ) *
                Real.exp (-((x - b_m) ^ 2) / (2 * s_m ^ 2) + -((x - b_m) ^ 2) / (2 * s_m ^ 2))) /
                (s₁ * s₂ * (2 * Real.pi)) := by
              field_simp [hs_m.ne', hs₁.ne', hs₂.ne', hpi.ne']
          _ = M₁ ^ 2 * Real.exp (-2 * Δ + (-((x - b_m) ^ 2) / (2 * s_m ^ 2) +
                -((x - b_m) ^ 2) / (2 * s_m ^ 2))) / (s₁ * s₂ * (2 * Real.pi)) := by
              rw [← Real.exp_add]
      have hRHS : (M₁ * pdf b₁ s₁ x) * (M₁ * pdf b₂ s₂ x) =
          M₁ ^ 2 * Real.exp (-((x - b₁) ^ 2) / (2 * s₁ ^ 2) + -((x - b₂) ^ 2) / (2 * s₂ ^ 2)) /
            (s₁ * s₂ * (2 * Real.pi)) := by
        unfold pdf
        calc (M₁ * (Real.exp (-((x - b₁) ^ 2) / (2 * s₁ ^ 2)) / (s₁ * Real.sqrt (2 * Real.pi)))) *
              (M₁ * (Real.exp (-((x - b₂) ^ 2) / (2 * s₂ ^ 2)) / (s₂ * Real.sqrt (2 * Real.pi))))
            = M₁ ^ 2 * (Real.exp (-((x - b₁) ^ 2) / (2 * s₁ ^ 2)) *
                Real.exp (-((x - b₂) ^ 2) / (2 * s₂ ^ 2))) /
                (s₁ * s₂ * Real.sqrt (2 * Real.pi) ^ 2) := by ring
          _ = M₁ ^ 2 * Real.exp (-((x - b₁) ^ 2) / (2 * s₁ ^ 2) + -((x - b₂) ^ 2) / (2 * s₂ ^ 2)) /
                (s₁ * s₂ * (2 * Real.pi)) := by rw [← Real.exp_add, hsqrt_pi]
      rw [hLHS, hRHS, hexp_id]
    have hsq_le' : (mix w μ σ x) ^ 2 ≤ (M_m * pdf b_m s_m x) ^ 2 := by linarith
    have hrhs_nn : 0 ≤ M_m * pdf b_m s_m x := mul_nonneg hM_m_pos.le (pdf_pos _ _ _ hs_m).le
    nlinarith [sq_nonneg (M_m * pdf b_m s_m x - mix w μ σ x)]
  -- By minimality of M₁, M₁ ≤ M_m
  have hmin : M₁ ≤ M_m := h₁.2 _ hmid_mem
  have hprod : 1 ≤ α * Real.exp (-Δ) := by
    have : M₁ * 1 ≤ M₁ * (α * Real.exp (-Δ)) := by
      dsimp [M_m] at hmin
      linarith
    exact le_of_mul_le_mul_left this hM_pos
  -- Factor 1: 1 - α^2 = (s₁ - s₂)^2 / (s₁^2 + s₂^2) ≥ 0
  have hα_sq_id : 1 - α ^ 2 = (s₁ - s₂) ^ 2 / (s₁ ^ 2 + s₂ ^ 2) := by
    dsimp [α]
    rw [div_pow, hs_m_sq, Real.sq_sqrt (mul_pos hs₁ hs₂).le]
    dsimp [τ_m, τ₁, τ₂]
    field_simp [hs₁.ne', hs₂.ne', (show (0 : ℝ) < s₁ ^ 2 + s₂ ^ 2 by positivity).ne']
    ring
  have hα_sq_le : α ^ 2 ≤ 1 := by
    have : 0 ≤ (s₁ - s₂) ^ 2 / (s₁ ^ 2 + s₂ ^ 2) := by positivity
    linarith
  have hα_le : α ≤ 1 := by nlinarith
  -- Factor 2: Δ = (τ₁ * η₂ - τ₂ * η₁)^2 / (8 * τ₁ * τ₂ * (τ₁ + τ₂)) ≥ 0
  have hΔ_id : Δ = (τ₁ * η₂ - τ₂ * η₁) ^ 2 / (8 * τ₁ * τ₂ * (τ₁ + τ₂)) := by
    dsimp [Δ, τ_m, η_m]
    field_simp [hτ₁.ne', hτ₂.ne', (show 0 < τ₁ + τ₂ by linarith).ne']
    ring
  have hΔ_nn : 0 ≤ Δ := by
    rw [hΔ_id]
    positivity
  have hexp_le : Real.exp (-Δ) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  -- Both factors must equal 1
  have hα_eq : α = 1 := by
    by_contra hne
    have hlt : α < 1 := lt_of_le_of_ne hα_le hne
    have : α * Real.exp (-Δ) < 1 := by nlinarith [Real.exp_pos (-Δ)]
    linarith
  have hexp_eq : Real.exp (-Δ) = 1 := by
    rw [hα_eq, one_mul] at hprod
    exact le_antisymm hexp_le hprod
  -- Deduce s₁ = s₂
  have hs_eq : s₁ = s₂ := by
    have h0 : (s₁ - s₂) ^ 2 / (s₁ ^ 2 + s₂ ^ 2) = 0 := by
      rw [← hα_sq_id, hα_eq]
      ring
    have hden : s₁ ^ 2 + s₂ ^ 2 ≠ 0 := (show (0 : ℝ) < s₁ ^ 2 + s₂ ^ 2 by positivity).ne'
    have hsq0 : (s₁ - s₂) ^ 2 = 0 := (div_eq_zero_iff.mp h0).resolve_right hden
    linarith [sq_eq_zero_iff.mp hsq0]
  -- Deduce b₁ = b₂
  have hb_eq : b₁ = b₂ := by
    have hΔ0 : Δ = 0 := by
      have : -Δ = 0 := Real.exp_injective (by simpa using hexp_eq)
      linarith
    rw [hΔ_id] at hΔ0
    have hden : 8 * τ₁ * τ₂ * (τ₁ + τ₂) ≠ 0 := by positivity
    have hsq0 : (τ₁ * η₂ - τ₂ * η₁) ^ 2 = 0 := (div_eq_zero_iff.mp hΔ0).resolve_right hden
    have hlin : τ₁ * η₂ = τ₂ * η₁ := by linarith [sq_eq_zero_iff.mp hsq0]
    have hτ_eq : τ₁ = τ₂ := by dsimp [τ₁, τ₂]; rw [hs_eq]
    rw [hτ_eq] at hlin
    have hη_eq : η₂ = η₁ := mul_left_cancel₀ hτ₂.ne' hlin
    dsimp [η₁, η₂] at hη_eq
    rw [hs_eq] at hη_eq
    exact ((div_left_inj' (sq_pos_of_pos hs₂).ne').mp hη_eq).symm
  rw [hb_eq, hs_eq]

theorem OMA.solution : type_of% @OMA.S_mo_134080.main := by
  intro n _ w μ σ hw hσ hf
  obtain ⟨x₀, hx₀⟩ := exists_pos_mix w μ σ hw hσ hf
  have hzero_not_mem : 0 ∉ printedHeights (mix w μ σ) := by
    rintro ⟨b, c, _, hle⟩
    have := hle x₀
    simp at this
    linarith
  have hpos_mem : ∀ a ∈ printedHeights (mix w μ σ), 0 ≤ a := by
    rintro a ⟨b, c, _, hle⟩
    have h1 := hle x₀
    have hexp : 0 < Real.exp ((x₀ - b) ^ 2 / (2 * c ^ 2)) := Real.exp_pos _
    by_contra ha
    push Not at ha
    have : a * Real.exp ((x₀ - b) ^ 2 / (2 * c ^ 2)) < 0 := mul_neg_of_neg_of_pos ha hexp
    linarith
  have hsInf_zero : sInf (printedHeights (mix w μ σ)) = 0 := by
    have hne : (printedHeights (mix w μ σ)).Nonempty :=
      ⟨1, mem_printedHeights_of_pos w μ σ hσ one_pos⟩
    have hbdd : BddBelow (printedHeights (mix w μ σ)) := ⟨0, hpos_mem⟩
    refine le_antisymm ?_ (le_csInf hne hpos_mem)
    by_contra hlt
    push Not at hlt
    set ε : ℝ := sInf (printedHeights (mix w μ σ)) / 2
    have hε : 0 < ε := by positivity
    have hle : sInf (printedHeights (mix w μ σ)) ≤ ε :=
      csInf_le hbdd (mem_printedHeights_of_pos w μ σ hσ hε)
    dsimp [ε] at hle
    linarith
  refine ⟨hsInf_zero, hzero_not_mem, ?_⟩
  obtain ⟨p, hp⟩ := exists_minimizer w μ σ hw hσ hf
  exact ⟨p, hp, fun q hq => unique_minimizer w μ σ hw hσ hf hq hp⟩
