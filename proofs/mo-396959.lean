import OMAStatements.S_mo_396959
-- Credit: @LordMike. Shortened from the proof by @zarnab222-dev.
import Mathlib
open Finset Real


/-!
# Bounds for a size-biased Laplace transform with given first moment

Write `H = ∑ h i`; the mean condition is `∑ (h i)^2 = μ H`.

* Lower bound: the tangent line inequality `e^y ≥ e^a (1 + y - a)` at `a = -s μ`, multiplied by
  `h i` and summed, gives `∑ h i e^(-s h i) ≥ e^(-s μ) H`.
* Upper bound: some index has `h i₀ ≥ μ`, so its term is at most `H e^(-s μ)`; each of the other
  `m` terms is at most `e^(-1) / s` because `x e^(-s x) ≤ e^(-1) / s`; and `H ≥ μ`.
* Limit: the upper bound gives `s * worst m s ≤ s e^(-s) + m e^(-1)`. For the lower bound take one
  value `1` and `m` values `1 / s`, rescaled by their size-biased mean `μ_s = Q_s / H_s` with
  `H_s = 1 + m / s` and `Q_s = 1 + m / s^2`; this gives
  `s * worst m s ≥ m e^(-H_s / Q_s) / H_s`, which tends to `m e^(-1)`.
-/

namespace OMA.B396959

open OMA.S_mo_396959 Filter Topology

theorem xexp (x s : ℝ) (hs : 0 < s) : x * exp (-s * x) ≤ exp (-1) / s := by
  have h1 : s * x - 1 + 1 ≤ exp (s * x - 1) := add_one_le_exp _
  have h2 : exp (s * x - 1) = exp (s * x) * exp (-1) := by
    rw [← exp_add]
    congr 1
  have h3 : exp (s * x) * exp (-s * x) = 1 := by
    rw [← exp_add]
    simp
  have hpos : 0 < exp (-s * x) := exp_pos _
  rw [le_div_iff₀ hs]
  have h4 : s * x ≤ exp (s * x) * exp (-1) := by
    rw [← h2]
    linarith
  have h5 := mul_le_mul_of_nonneg_right h4 hpos.le
  calc x * exp (-s * x) * s = s * x * exp (-s * x) := by ring
    _ ≤ exp (s * x) * exp (-1) * exp (-s * x) := h5
    _ = exp (-1) * (exp (s * x) * exp (-s * x)) := by ring
    _ = exp (-1) := by rw [h3, mul_one]

theorem partA (m : ℕ) (h : Fin (m + 1) → ℝ) (μ s : ℝ) (hpos : ∀ i, 0 < h i)
    (hm : hasMean h μ) (hμ : 0 < μ) (hs : 0 < s) :
    exp (-s * μ) ≤ transform h s ∧
      transform h s ≤ exp (-s * μ) + (m : ℝ) * exp (-1) / (s * μ) := by
  have hm' : (∑ i, h i ^ 2) = μ * (∑ i, h i) := hm
  have hH : 0 < ∑ i, h i := sum_pos (fun i _ => hpos i) univ_nonempty
  have hE : 0 < exp (-s * μ) := exp_pos _
  constructor
  · unfold transform
    rw [le_div_iff₀ hH]
    have hterm : ∀ i, h i * (exp (-s * μ) * (-s * h i + s * μ + 1)) ≤
        h i * exp (-s * h i) := by
      intro i
      apply mul_le_mul_of_nonneg_left _ (hpos i).le
      have h1 : -s * h i + s * μ + 1 ≤ exp (-s * h i + s * μ) := add_one_le_exp _
      have h2 : exp (-s * h i) = exp (-s * μ) * exp (-s * h i + s * μ) := by
        rw [← exp_add]
        congr 1
        ring
      rw [h2]
      exact mul_le_mul_of_nonneg_left h1 hE.le
    have hsum := sum_le_sum (fun i (_ : i ∈ univ) => hterm i)
    have hl : ∑ i, h i * (exp (-s * μ) * (-s * h i + s * μ + 1)) =
        exp (-s * μ) * (∑ i, h i) := by
      have e : ∀ i, h i * (exp (-s * μ) * (-s * h i + s * μ + 1)) =
          exp (-s * μ) * (-s) * h i ^ 2 + exp (-s * μ) * (s * μ + 1) * h i := by
        intro i
        ring
      simp only [e]
      rw [sum_add_distrib, ← mul_sum, ← mul_sum, hm']
      ring
    rw [hl] at hsum
    exact hsum
  · obtain ⟨i0, _, hi0⟩ : ∃ i ∈ (univ : Finset (Fin (m + 1))), μ * h i ≤ h i ^ 2 := by
      apply exists_le_of_sum_le univ_nonempty
      rw [← mul_sum]
      exact hm'.symm.le
    have hμle : μ ≤ h i0 := by
      have hp := hpos i0
      nlinarith
    have hle : h i0 ≤ ∑ i, h i :=
      single_le_sum (f := h) (fun i _ => (hpos i).le) (mem_univ i0)
    have hμH : μ ≤ ∑ i, h i := le_trans hμle hle
    have h0 : h i0 * exp (-s * h i0) ≤ (∑ i, h i) * exp (-s * μ) := by
      apply mul_le_mul hle _ (exp_pos _).le hH.le
      apply exp_le_exp.mpr
      nlinarith
    have hrest : ∑ i ∈ univ.erase i0, h i * exp (-s * h i) ≤
        (m : ℝ) * (exp (-1) / s) := by
      have hc := sum_le_card_nsmul (univ.erase i0)
        (fun i => h i * exp (-s * h i)) (exp (-1) / s) (fun i _ => xexp (h i) s hs)
      rw [card_erase_of_mem (mem_univ i0), card_univ, Fintype.card_fin,
        Nat.add_sub_cancel, nsmul_eq_mul] at hc
      exact hc
    have hsplit := add_sum_erase univ (fun i => h i * exp (-s * h i))
      (mem_univ i0)
    unfold transform
    rw [div_le_iff₀ hH]
    have hfrac : (m : ℝ) * (exp (-1) / s) ≤
        (m : ℝ) * exp (-1) / (s * μ) * (∑ i, h i) := by
      have e : (m : ℝ) * exp (-1) / (s * μ) * (∑ i, h i) =
          (m : ℝ) * (exp (-1) / s) * ((∑ i, h i) / μ) := by
        field_simp
      rw [e]
      have h1 : 1 ≤ (∑ i, h i) / μ := (one_le_div hμ).mpr hμH
      have h2 : 0 ≤ (m : ℝ) * (exp (-1) / s) := by positivity
      nlinarith
    calc ∑ i, h i * exp (-s * h i)
        = h i0 * exp (-s * h i0) + ∑ i ∈ univ.erase i0, h i * exp (-s * h i) :=
          hsplit.symm
      _ ≤ (∑ i, h i) * exp (-s * μ) + (m : ℝ) * (exp (-1) / s) := add_le_add h0 hrest
      _ ≤ (exp (-s * μ) + (m : ℝ) * exp (-1) / (s * μ)) * (∑ i, h i) := by
          rw [add_mul]
          have e2 : (∑ i, h i) * exp (-s * μ) = exp (-s * μ) * (∑ i, h i) := mul_comm _ _
          linarith

theorem worst_bound (m : ℕ) (s : ℝ) (hs : 0 < s) (v : ℝ)
    (hv : v ∈ {v : ℝ | ∃ h : Fin (m + 1) → ℝ, (∀ i, 0 < h i) ∧ hasMean h 1 ∧ v = transform h s}) :
    v ≤ exp (-s) + (m : ℝ) * exp (-1) / s := by
  obtain ⟨h, hpos, hm, rfl⟩ := hv
  have h1 := (partA m h 1 s hpos hm one_pos hs).2
  simp only [mul_one] at h1
  exact h1

theorem worst_le (m : ℕ) (s : ℝ) (hs : 0 < s) :
    worst m s ≤ exp (-s) + (m : ℝ) * exp (-1) / s := by
  unfold worst
  apply csSup_le
  · refine ⟨transform (fun _ => 1) s, fun _ => 1, fun _ => one_pos, ?_, rfl⟩
    show (∑ _i : Fin (m + 1), (1 : ℝ) ^ 2) = 1 * ∑ _i : Fin (m + 1), (1 : ℝ)
    simp
  · exact fun v hv => worst_bound m s hs v hv

theorem lower_gen (m : ℕ) (s H Q : ℝ) (hs : 0 < s) (hH : H = 1 + (m : ℝ) / s)
    (hQ : Q = 1 + (m : ℝ) / s ^ 2) :
    (m : ℝ) * exp (-(H / Q)) / H ≤ s * worst m s := by
  have hHpos : 0 < H := by
    rw [hH]
    positivity
  have hQpos : 0 < Q := by
    rw [hQ]
    positivity
  obtain ⟨μ, hμdef⟩ : ∃ μ : ℝ, μ = Q / H := ⟨_, rfl⟩
  have hμ : 0 < μ := by
    rw [hμdef]
    positivity
  have hsne : s ≠ 0 := hs.ne'
  have hHne : H ≠ 0 := hHpos.ne'
  have hQne : Q ≠ 0 := hQpos.ne'
  have hμne : μ ≠ 0 := hμ.ne'
  obtain ⟨h', h0, hsucc⟩ : ∃ h' : Fin (m + 1) → ℝ, h' 0 = 1 / μ ∧
      ∀ j : Fin m, h' j.succ = (1 / s) / μ :=
    ⟨Fin.cons (1 / μ) (fun _ => (1 / s) / μ), by simp, fun j => by simp⟩
  have hpos' : ∀ i, 0 < h' i := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [h0]
      positivity
    · rw [hsucc]
      positivity
  have hs1 : ∑ i, h' i = H / μ := by
    rw [Fin.sum_univ_succ, h0]
    simp only [hsucc, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hH]
    field_simp
  have hs2 : ∑ i, h' i ^ 2 = Q / μ ^ 2 := by
    rw [Fin.sum_univ_succ, h0]
    simp only [hsucc, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hQ]
    field_simp
  have hmean : hasMean h' 1 := by
    show ∑ i, h' i ^ 2 = 1 * ∑ i, h' i
    rw [hs1, hs2, hμdef]
    field_simp
  have hnum : (m : ℝ) * ((1 / s) / μ * exp (-(H / Q))) ≤
      ∑ i, h' i * exp (-s * h' i) := by
    rw [Fin.sum_univ_succ, h0]
    simp only [hsucc, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    have e : -s * ((1 / s) / μ) = -(H / Q) := by
      rw [hμdef]
      field_simp
    rw [e]
    have hnn : 0 ≤ 1 / μ * exp (-s * (1 / μ)) := by positivity
    linarith
  have htr : (m : ℝ) * exp (-(H / Q)) / H ≤ s * transform h' s := by
    unfold transform
    rw [hs1]
    have e2 : (m : ℝ) * exp (-(H / Q)) / H =
        s * ((m : ℝ) * ((1 / s) / μ * exp (-(H / Q))) / (H / μ)) := by
      field_simp
    rw [e2]
    apply mul_le_mul_of_nonneg_left _ hs.le
    exact div_le_div_of_nonneg_right hnum (by positivity)
  have hmem : transform h' s ∈ {v : ℝ | ∃ h : Fin (m + 1) → ℝ,
      (∀ i, 0 < h i) ∧ hasMean h 1 ∧ v = transform h s} := ⟨h', hpos', hmean, rfl⟩
  have hle : transform h' s ≤ worst m s :=
    le_csSup ⟨_, fun v hv => worst_bound m s hs v hv⟩ hmem
  calc (m : ℝ) * exp (-(H / Q)) / H ≤ s * transform h' s := htr
    _ ≤ s * worst m s := mul_le_mul_of_nonneg_left hle hs.le

theorem partB (m : ℕ) :
    Tendsto (fun s => s * worst m s) atTop (𝓝 ((m : ℝ) * exp (-1))) := by
  have t1 : Tendsto (fun s : ℝ => (m : ℝ) / s) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have t2 : Tendsto (fun s : ℝ => (m : ℝ) / s ^ 2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by norm_num))
  have tH : Tendsto (fun s : ℝ => 1 + (m : ℝ) / s) atTop (𝓝 (1 + 0)) :=
    tendsto_const_nhds.add t1
  have tQ : Tendsto (fun s : ℝ => 1 + (m : ℝ) / s ^ 2) atTop (𝓝 (1 + 0)) :=
    tendsto_const_nhds.add t2
  have tR : Tendsto (fun s : ℝ => (1 + (m : ℝ) / s) / (1 + (m : ℝ) / s ^ 2)) atTop
      (𝓝 ((1 + 0) / (1 + 0))) := tH.div tQ (by norm_num)
  have tE : Tendsto (fun s : ℝ => exp (-((1 + (m : ℝ) / s) / (1 + (m : ℝ) / s ^ 2)))) atTop
      (𝓝 (exp (-(((1 : ℝ) + 0) / (1 + 0))))) :=
    (continuous_exp.tendsto _).comp tR.neg
  have tL : Tendsto (fun s : ℝ => (m : ℝ) *
      exp (-((1 + (m : ℝ) / s) / (1 + (m : ℝ) / s ^ 2))) / (1 + (m : ℝ) / s)) atTop
      (𝓝 ((m : ℝ) * exp (-(((1 : ℝ) + 0) / (1 + 0))) / (1 + 0))) :=
    (tendsto_const_nhds.mul tE).div tH (by norm_num)
  have eL : (m : ℝ) * exp (-(((1 : ℝ) + 0) / (1 + 0))) / (1 + 0) =
      (m : ℝ) * exp (-1) := by norm_num
  rw [eL] at tL
  have tU0 : Tendsto (fun s : ℝ => s * exp (-s)) atTop (𝓝 0) := by
    have h := tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
    simpa using h
  have tU : Tendsto (fun s : ℝ => s * exp (-s) + (m : ℝ) * exp (-1)) atTop
      (𝓝 (0 + (m : ℝ) * exp (-1))) := tU0.add tendsto_const_nhds
  rw [zero_add] at tU
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tL tU ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
    exact lower_gen m s _ _ hs rfl rfl
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
    have h1 := worst_le m s hs
    have h2 := mul_le_mul_of_nonneg_left h1 hs.le
    have e : s * (exp (-s) + (m : ℝ) * exp (-1) / s) =
        s * exp (-s) + (m : ℝ) * exp (-1) := by
      field_simp
    rw [e] at h2
    exact h2

end OMA.B396959

open OMA.S_mo_396959 OMA.B396959 Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_396959.main :=
  ⟨fun m h μ s hpos hm hμ hs => partA m h μ s hpos hm hμ hs, partB⟩
