import OMAStatements.S_mo_401749
import Mathlib

-- Claims are almost surely nonnegative (the law puts no mass below 0). The events
-- {V_n > u + c n} are independent, and the Pareto(vP, 1/2) tail gives
-- P(V_n > u + c n) ≥ C (n + 1)^(-1/2) (density bounded below on (X, 2X]), whose sum diverges.
-- By the second Borel–Cantelli lemma one of them occurs almost surely; at that n the single claim
-- V_n already exceeds u + c n, so the reserve is negative.

namespace OMA.Proof_mo_401749

open MeasureTheory ProbabilityTheory Filter

/-- Lower bound for the Pareto tail: on `(X, 2X]` with `X ≥ t` the density is at least its value
at `2X`. -/
theorem pareto_tail (t x : ℝ) (ht : 0 < t) :
    ENNReal.ofReal ((1 / 2) * t ^ (1 / 2 : ℝ) * (2 * max x t) ^ (-(1 / 2 + 1) : ℝ) * max x t)
      ≤ paretoMeasure t (1 / 2) (Set.Ioi x) := by
  set X := max x t with hX
  have hXt : t ≤ X := le_max_right _ _
  have hX0 : 0 < X := lt_of_lt_of_le ht hXt
  have sub : Set.Ioc X (2 * X) ⊆ Set.Ioi x := fun y hy => lt_of_le_of_lt (le_max_left _ _) hy.1
  refine le_trans ?_ (measure_mono sub)
  rw [paretoMeasure, withDensity_apply _ measurableSet_Ioc]
  calc ENNReal.ofReal ((1 / 2) * t ^ (1 / 2 : ℝ) * (2 * X) ^ (-(1 / 2 + 1) : ℝ) * X)
      = ∫⁻ _ in Set.Ioc X (2 * X),
          ENNReal.ofReal ((1 / 2) * t ^ (1 / 2 : ℝ) * (2 * X) ^ (-(1 / 2 + 1) : ℝ)) := by
        rw [setLIntegral_const, Real.volume_Ioc, ← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring
    _ ≤ ∫⁻ y in Set.Ioc X (2 * X), paretoPDF t (1 / 2) y := by
        apply setLIntegral_mono' measurableSet_Ioc
        intro y hy
        rw [paretoPDF_of_le (hXt.trans hy.1.le)]
        apply ENNReal.ofReal_le_ofReal
        have hy0 : 0 < y := hX0.trans hy.1
        have := Real.rpow_le_rpow_of_nonpos hy0 hy.2 (by norm_num : (-(1 / 2 + 1) : ℝ) ≤ 0)
        have hc : 0 ≤ (1 / 2) * t ^ (1 / 2 : ℝ) := by positivity
        exact mul_le_mul_of_nonneg_left this hc

theorem main_proof :
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (V : ℕ → Ω → ℝ) (q vD vP u c : ℝ),
      0 < q → q < 1 → 0 < vD → 0 < vP → 0 ≤ u → 0 < c →
      (∀ j, Measurable (V j)) → iIndepFun V P →
      (∀ j, P.map (V j) = ENNReal.ofReal (1 - q) • Measure.dirac vD
          + ENNReal.ofReal q • paretoMeasure vP (1 / 2)) →
      P {ω | ∃ n : ℕ, 1 ≤ n ∧ u + c * n - ∑ j ∈ Finset.Icc 1 n, V j ω < 0} = 1 := by
  intro Ω _ P _ V q vD vP u c hq0 hq1 hvD hvP hu hc hVm hind hlaw
  have hlawS : ∀ j (S : Set ℝ), MeasurableSet S → P (V j ⁻¹' S) =
      ENNReal.ofReal (1 - q) * Measure.dirac vD S + ENNReal.ofReal q * paretoMeasure vP (1 / 2) S := by
    intro j S hS
    have h := congrArg (fun μ : Measure ℝ => μ S) (hlaw j)
    simp only [Measure.map_apply (hVm j) hS, Measure.add_apply, Measure.smul_apply,
      smul_eq_mul] at h
    exact h
  have hnonneg : ∀ j, ∀ᵐ ω ∂P, 0 ≤ V j ω := by
    intro j
    rw [ae_iff]
    have hpar : paretoMeasure vP (1 / 2) (Set.Iio 0) = 0 := by
      rw [paretoMeasure, withDensity_apply _ measurableSet_Iio]
      exact lintegral_paretoPDF_of_le hvP.le
    have := hlawS j (Set.Iio 0) measurableSet_Iio
    rw [Measure.dirac_apply' _ measurableSet_Iio, hpar,
      Set.indicator_of_notMem (by simp only [Set.mem_Iio, not_lt]; exact hvD.le)] at this
    simp only [mul_zero, add_zero] at this
    convert this using 2
    ext ω; simp
  have hall : ∀ᵐ ω ∂P, ∀ j, 0 ≤ V j ω := ae_all_iff.2 hnonneg
  set t : ℕ → Set Ω := fun j => V j ⁻¹' Set.Ioi (u + c * j) with htdef
  have ht_meas : ∀ j, MeasurableSet (t j) := fun j => hVm j measurableSet_Ioi
  have hind_t : iIndepSet t P :=
    (iIndepSet_iff_meas_biInter ht_meas).2 fun S =>
      hind.measure_inter_preimage_eq_mul S (fun _ _ => measurableSet_Ioi)
  set s : ℕ → Set Ω := fun n => t (n + 1) with hsdef
  have hind_s : iIndepSet s P :=
    hind_t.precomp (g := fun n => n + 1) (fun a b h => by simpa using h)
  have hsum : ∑' n, P (s n) = ⊤ := by
    set K : ℝ := u + c + vP with hK
    have hK0 : 0 < K := by rw [hK]; linarith
    set C : ℝ := q * (1 / 2) * vP ^ (1 / 2 : ℝ) * (2 * K) ^ (-(1 / 2 + 1) : ℝ) * c with hC
    have hC0 : 0 < C := by rw [hC]; positivity
    have hlow : ∀ n : ℕ, ENNReal.ofReal (C * ((n : ℝ) + 1) ^ (-(1 / 2) : ℝ)) ≤ P (s n) := by
      intro n
      set x : ℝ := u + c * ((n + 1 : ℕ) : ℝ) with hx
      set X : ℝ := max x vP with hXdef
      have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hXlo : c * ((n : ℝ) + 1) ≤ X := by
        refine le_trans ?_ (le_max_left _ _); rw [hx]; push_cast; linarith
      have hXhi : X ≤ K * ((n : ℝ) + 1) := by
        rw [hXdef, hK]
        apply max_le
        · rw [hx]; push_cast; nlinarith
        · nlinarith
      have hX0 : 0 < X := lt_of_lt_of_le (by positivity) hXlo
      have hpow : (2 * K * ((n : ℝ) + 1)) ^ (-(1 / 2 + 1) : ℝ) ≤ (2 * X) ^ (-(1 / 2 + 1) : ℝ) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by norm_num)
      have hsplit : (2 * K * ((n : ℝ) + 1)) ^ (-(1 / 2 + 1) : ℝ) * ((n : ℝ) + 1) =
          (2 * K) ^ (-(1 / 2 + 1) : ℝ) * ((n : ℝ) + 1) ^ (-(1 / 2) : ℝ) := by
        rw [Real.mul_rpow (by positivity) hn1.le, mul_assoc]
        congr 1
        rw [show (-(1 / 2) : ℝ) = (-(1 / 2 + 1)) + 1 by norm_num, Real.rpow_add hn1, Real.rpow_one]
      have hreal : C * ((n : ℝ) + 1) ^ (-(1 / 2) : ℝ) ≤
          q * ((1 / 2) * vP ^ (1 / 2 : ℝ) * (2 * X) ^ (-(1 / 2 + 1) : ℝ) * X) := by
        have e : C * ((n : ℝ) + 1) ^ (-(1 / 2) : ℝ) =
            q * ((1 / 2) * vP ^ (1 / 2 : ℝ)) *
              ((2 * K * ((n : ℝ) + 1)) ^ (-(1 / 2 + 1) : ℝ) * (c * ((n : ℝ) + 1))) := by
          rw [hC, show (2 * K * ((n : ℝ) + 1)) ^ (-(1 / 2 + 1) : ℝ) * (c * ((n : ℝ) + 1)) =
            c * ((2 * K * ((n : ℝ) + 1)) ^ (-(1 / 2 + 1) : ℝ) * ((n : ℝ) + 1)) by ring, hsplit]
          ring
        rw [e]
        have hA : 0 ≤ q * ((1 / 2) * vP ^ (1 / 2 : ℝ)) := by positivity
        calc q * ((1 / 2) * vP ^ (1 / 2 : ℝ)) *
              ((2 * K * ((n : ℝ) + 1)) ^ (-(1 / 2 + 1) : ℝ) * (c * ((n : ℝ) + 1)))
            ≤ q * ((1 / 2) * vP ^ (1 / 2 : ℝ)) * ((2 * X) ^ (-(1 / 2 + 1) : ℝ) * X) := by
              apply mul_le_mul_of_nonneg_left _ hA
              exact mul_le_mul hpow hXlo (by positivity) (by positivity)
          _ = _ := by ring
      calc ENNReal.ofReal (C * ((n : ℝ) + 1) ^ (-(1 / 2) : ℝ))
          ≤ ENNReal.ofReal (q * ((1 / 2) * vP ^ (1 / 2 : ℝ) * (2 * X) ^ (-(1 / 2 + 1) : ℝ) * X)) :=
            ENNReal.ofReal_le_ofReal hreal
        _ = ENNReal.ofReal q *
              ENNReal.ofReal ((1 / 2) * vP ^ (1 / 2 : ℝ) * (2 * X) ^ (-(1 / 2 + 1) : ℝ) * X) :=
            ENNReal.ofReal_mul hq0.le
        _ ≤ ENNReal.ofReal q * paretoMeasure vP (1 / 2) (Set.Ioi x) := by
            gcongr; exact pareto_tail vP x hvP
        _ ≤ ENNReal.ofReal (1 - q) * Measure.dirac vD (Set.Ioi x) +
              ENNReal.ofReal q * paretoMeasure vP (1 / 2) (Set.Ioi x) := le_add_self
        _ = P (s n) := (hlawS (n + 1) (Set.Ioi x) measurableSet_Ioi).symm
    have hns : ¬ Summable (fun n : ℕ => C * ((n : ℝ) + 1) ^ (-(1 / 2) : ℝ)) := by
      intro hsm
      have h1 : Summable (fun n : ℕ => ((n : ℝ) + 1) ^ (-(1 / 2) : ℝ)) := by
        have := hsm.mul_left C⁻¹
        simpa [← mul_assoc, inv_mul_cancel₀ hC0.ne'] using this
      have h2 : Summable (fun n : ℕ => ((n : ℝ)) ^ (-(1 / 2) : ℝ)) := by
        rw [← summable_nat_add_iff 1]; simpa using h1
      have := Real.summable_nat_rpow.1 h2
      norm_num at this
    apply top_unique
    calc (⊤ : ENNReal) = ∑' n : ℕ, ENNReal.ofReal (C * ((n : ℝ) + 1) ^ (-(1 / 2) : ℝ)) := by
          symm
          by_contra hne
          apply hns
          have := ENNReal.tsum_coe_ne_top_iff_summable.1 hne
          have h3 := NNReal.summable_coe.2 this
          refine h3.congr fun n => ?_
          simp only [Real.coe_toNNReal _ (by positivity : (0 : ℝ) ≤ C * ((n : ℝ) + 1) ^ (-(1 / 2) : ℝ))]
      _ ≤ ∑' n, P (s n) := ENNReal.tsum_le_tsum hlow
  have hlim := measure_limsup_eq_one (fun n => ht_meas (n + 1)) hind_s hsum
  apply le_antisymm prob_le_one
  rw [← hlim]
  apply measure_mono_ae
  filter_upwards [hall] with ω hω hωl
  rw [← Nat.cofinite_eq_atTop, cofinite.limsup_set_eq] at hωl
  obtain ⟨n, hn⟩ := Set.Infinite.nonempty hωl
  simp only [Set.mem_setOf_eq] at hn
  refine ⟨n + 1, by omega, ?_⟩
  have hmem : n + 1 ∈ Finset.Icc 1 (n + 1) := by simp
  have hle := Finset.single_le_sum (f := fun j => V j ω) (fun j _ => hω j) hmem
  simp only [hsdef, htdef, Set.mem_preimage, Set.mem_Ioi] at hn
  push_cast at hn ⊢
  linarith

end OMA.Proof_mo_401749

open OMA.Proof_mo_401749 in
theorem OMA.solution : type_of% @OMA.S_mo_401749.main := main_proof
