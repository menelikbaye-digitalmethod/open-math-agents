import OMAStatements.S_arxiv_2405_19881
import Mathlib

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

namespace OMA.S_arxiv_2405_19881

private def L (k : ℕ) : ℕ := 4 ^ (k + 1)

private lemma L_pos (k : ℕ) : 0 < L k := by
  unfold L
  positivity

private instance instNeZeroL (k : ℕ) : NeZero (L k) := ⟨(L_pos k).ne'⟩

private abbrev Ω₀ : Type := Σ k : ℕ, ZMod (L k)

private local instance instMeasΩ₀ : MeasurableSpace Ω₀ := ⊤

private lemma meas_Ω₀ (s : Set Ω₀) : MeasurableSet s := trivial

private lemma measurable_from_Ω₀ {β : Type*} [MeasurableSpace β] (f : Ω₀ → β) :
    Measurable f := fun _ _ => meas_Ω₀ _

private noncomputable def wt (ω : Ω₀) : ℝ≥0∞ :=
  ((2 : ℝ≥0∞)⁻¹) ^ (ω.1 + 1) / (L ω.1 : ℝ≥0∞)

private noncomputable def μ₀ : Measure Ω₀ :=
  Measure.sum (fun ω : Ω₀ => wt ω • Measure.dirac ω)

private lemma tsum_wt_eq_one : ∑' ω : Ω₀, wt ω = 1 := by
  rw [ENNReal.tsum_sigma']
  have hinner : ∀ k : ℕ, ∑' u : ZMod (L k), wt ⟨k, u⟩ = ((2 : ℝ≥0∞)⁻¹) ^ (k + 1) := by
    intro k
    rw [tsum_fintype]
    simp only [wt, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
    have hne0 : (L k : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (L_pos k).ne'
    have hnetop : (L k : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top (L k)
    rw [ENNReal.mul_div_cancel hne0 hnetop]
  simp_rw [hinner]
  have hpow : (fun k : ℕ => ((2 : ℝ≥0∞)⁻¹) ^ (k + 1)) =
      (fun k : ℕ => ((2 : ℝ≥0∞)⁻¹) ^ k * (2 : ℝ≥0∞)⁻¹) := by
    funext k
    exact pow_succ _ k
  rw [hpow, ENNReal.tsum_mul_right, ENNReal.tsum_geometric]
  have hsub : (1 : ℝ≥0∞) - (2 : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹ := by
    rw [← ENNReal.inv_two_add_inv_two]
    exact ENNReal.add_sub_cancel_right (by simp)
  rw [hsub, ENNReal.inv_mul_cancel (by simp) (by simp)]

private lemma isProbabilityMeasure_μ₀ : IsProbabilityMeasure μ₀ := by
  refine ⟨?_⟩
  rw [μ₀, Measure.sum_apply _ MeasurableSet.univ]
  simp only [Measure.smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
    Set.indicator_univ, Pi.one_apply, smul_eq_mul, mul_one]
  exact tsum_wt_eq_one

private noncomputable def A₀ : (Fin 1 → ℝ) ≃ₗ[ℝ] Point 1 :=
  (WithLp.linearEquiv 2 ℝ (Fin 1 → ℝ)).symm

private noncomputable def p₀ : Site 1 → Ω₀ → Point 1 :=
  fun z ω => A₀ (fun _ => -(((z 0 - (ω.2.val : ℤ)) % (L ω.1 : ℤ) : ℤ) : ℝ))

private def shiftΩ (a : Site 1) : Ω₀ ≃ Ω₀ where
  toFun ω := ⟨ω.1, ω.2 - (a 0 : ZMod (L ω.1))⟩
  invFun ω := ⟨ω.1, ω.2 + (a 0 : ZMod (L ω.1))⟩
  left_inv ω := by ext <;> simp
  right_inv ω := by ext <;> simp

private lemma p₀_shift (a z : Site 1) (ω : Ω₀) :
    p₀ (z + a) ω = p₀ z (shiftΩ a ω) := by
  unfold p₀
  dsimp only [Pi.add_apply, shiftΩ, Equiv.coe_fn_mk]
  congr 1
  funext _
  have hmod : (z 0 + a 0 - (ω.2.val : ℤ)) % (L ω.1 : ℤ) =
      (z 0 - (((ω.2 - (a 0 : ZMod (L ω.1))).val : ℕ) : ℤ)) % (L ω.1 : ℤ) := by
    change (z 0 + a 0 - (ω.2.val : ℤ)) ≡
      (z 0 - (((ω.2 - (a 0 : ZMod (L ω.1))).val : ℕ) : ℤ)) [ZMOD (L ω.1 : ℤ)]
    rw [← ZMod.intCast_eq_intCast_iff]
    push_cast
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    ring
  rw [hmod]

private lemma map_shiftΩ_μ₀ (a : Site 1) : Measure.map (shiftΩ a) μ₀ = μ₀ := by
  ext s hs
  have hmeas : Measurable (shiftΩ a) := measurable_from_Ω₀ _
  rw [Measure.map_apply hmeas hs]
  simp only [μ₀, Measure.sum_apply _ (meas_Ω₀ _), Measure.smul_apply, smul_eq_mul]
  rw [← (shiftΩ a).tsum_eq (fun ω' => wt ω' * Measure.dirac ω' s)]
  apply tsum_congr
  intro ω
  have hwt : wt (shiftΩ a ω) = wt ω := rfl
  rw [hwt]
  congr 1
  rw [Measure.dirac_apply' _ (meas_Ω₀ _), Measure.dirac_apply' _ (meas_Ω₀ _)]
  rfl

private lemma p₀_stationary (a : Site 1) :
    Measure.map (fun ω z => p₀ (z + a) ω) μ₀ = Measure.map (fun ω z => p₀ z ω) μ₀ := by
  have hfun : (fun ω z => p₀ (z + a) ω) = (fun ω z => p₀ z ω) ∘ (shiftΩ a) := by
    funext ω z
    exact p₀_shift a z ω
  rw [hfun, ← Measure.map_map (measurable_from_Ω₀ _) (measurable_from_Ω₀ _), map_shiftΩ_μ₀]

private lemma norm_A₀ (v : Fin 1 → ℝ) : ‖A₀ v‖ = |v 0| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_one]
  simp [A₀, Real.sqrt_sq_eq_abs]

private lemma count_lt_top (r : ℝ) (ω : Ω₀ × (Fin 1 → ℝ)) :
    count A₀ p₀ r ω < ∞ := by
  rcases ω with ⟨⟨k, u⟩, x⟩
  unfold count
  let M : ℤ := Int.ceil (|r| + |x 0| + (L k : ℝ)) + 1
  let S : Finset (Site 1) := (Finset.Icc (-M) M).image (fun m : ℤ => fun _ : Fin 1 => m)
  have hsupp : ∀ z : Site 1,
      (if ‖A₀ (fun i => (z i : ℝ) + x i) + p₀ z ⟨k, u⟩‖ ≤ r then (1 : ℝ≥0∞) else 0) ≠ 0 →
      z ∈ S := by
    intro z hz
    have hle : ‖A₀ (fun i => (z i : ℝ) + x i) + p₀ z ⟨k, u⟩‖ ≤ r := by
      by_contra hnot
      exact hz (if_neg hnot)
    have hadd : A₀ (fun i => (z i : ℝ) + x i) + p₀ z ⟨k, u⟩ =
        A₀ (fun i => (z i : ℝ) + x i - (((z 0 - (u.val : ℤ)) % (L k : ℤ) : ℤ) : ℝ)) := by
      rw [p₀, ← map_add]
      congr 1
    rw [hadd, norm_A₀] at hle
    set rem : ℤ := (z 0 - (u.val : ℤ)) % (L k : ℤ)
    have hrem_nonneg : (0 : ℤ) ≤ rem := Int.emod_nonneg _ (Int.natCast_ne_zero.mpr (L_pos k).ne')
    have hrem_lt : rem < (L k : ℤ) := Int.emod_lt_of_pos _ (Int.natCast_pos.mpr (L_pos k))
    have hrem_abs : |(rem : ℝ)| ≤ (L k : ℝ) := by
      rw [abs_of_nonneg (by exact_mod_cast hrem_nonneg)]
      exact_mod_cast hrem_lt.le
    have hz_abs : |(z 0 : ℝ)| ≤ |r| + |x 0| + (L k : ℝ) := by
      have htri : |(z 0 : ℝ)| ≤ |(z 0 : ℝ) + x 0 - (rem : ℝ)| + |x 0| + |(rem : ℝ)| := by
        have h1 : (z 0 : ℝ) = ((z 0 : ℝ) + x 0 - (rem : ℝ)) + (rem : ℝ) - x 0 := by ring
        calc |(z 0 : ℝ)|
            = |((z 0 : ℝ) + x 0 - (rem : ℝ)) + ((rem : ℝ) - x 0)| := by rw [h1]; ring_nf
          _ ≤ |(z 0 : ℝ) + x 0 - (rem : ℝ)| + |(rem : ℝ) - x 0| := abs_add_le _ _
          _ ≤ |(z 0 : ℝ) + x 0 - (rem : ℝ)| + (|(rem : ℝ)| + |x 0|) := by
              gcongr; exact abs_sub _ _
          _ = |(z 0 : ℝ) + x 0 - (rem : ℝ)| + |x 0| + |(rem : ℝ)| := by ring
      have hle_abs : |(z 0 : ℝ) + x 0 - (rem : ℝ)| ≤ |r| := hle.trans (le_abs_self r)
      linarith
    have hz_le_M : |z 0| ≤ M := by
      have h1 : ((|z 0| : ℤ) : ℝ) ≤ (M : ℝ) := by
        rw [Int.cast_abs]
        have hc : |r| + |x 0| + (L k : ℝ) ≤ (Int.ceil (|r| + |x 0| + (L k : ℝ)) : ℝ) :=
          Int.le_ceil _
        dsimp [M]
        push_cast
        linarith
      exact_mod_cast h1
    rw [Finset.mem_image]
    refine ⟨z 0, Finset.mem_Icc.mpr (abs_le.mp hz_le_M), ?_⟩
    funext i
    fin_cases i
    rfl
  rw [tsum_eq_sum (s := S) (fun z hz => by_contra fun hne => hz (hsupp z hne))]
  calc ∑ z ∈ S, (if ‖A₀ (fun i => (z i : ℝ) + x i) + p₀ z ⟨k, u⟩‖ ≤ r then (1 : ℝ≥0∞) else 0)
      ≤ ∑ _z ∈ S, (1 : ℝ≥0∞) := Finset.sum_le_sum (fun _ _ => by split_ifs <;> simp)
    _ = (S.card : ℝ≥0∞) := by simp
    _ < ∞ := ENNReal.natCast_lt_top S.card

private lemma count_ge_L {r : ℝ} (hr : 1 ≤ r) (k : ℕ) {x : Fin 1 → ℝ} (hx : x ∈ cube 1) :
    (L k : ℝ≥0∞) ≤ count A₀ p₀ r (⟨k, 0⟩, x) := by
  unfold count
  let S : Finset (Site 1) := (Finset.range (L k)).image (fun m : ℕ => fun _ : Fin 1 => (m : ℤ))
  have hcard : S.card = L k := by
    rw [Finset.card_image_of_injective]
    · exact Finset.card_range (L k)
    · intro a b hab
      have h0 : (a : ℤ) = (b : ℤ) := congr_fun hab 0
      exact_mod_cast h0
  have hge : ∀ z ∈ S,
      (1 : ℝ≥0∞) ≤ if ‖A₀ (fun i => (z i : ℝ) + x i) + p₀ z ⟨k, 0⟩‖ ≤ r then 1 else 0 := by
    intro z hz
    rw [Finset.mem_image] at hz
    rcases hz with ⟨m, hm, rfl⟩
    rw [Finset.mem_range] at hm
    have hadd : A₀ (fun i => ((m : ℤ) : ℝ) + x i) + p₀ (fun _ => (m : ℤ)) ⟨k, 0⟩ = A₀ x := by
      rw [p₀, ← map_add]
      congr 1
      funext i
      dsimp only [Pi.add_apply]
      have h0 : ((0 : ZMod (L k)).val : ℤ) = 0 := by simp
      have hmod : ((m : ℤ) - 0) % (L k : ℤ) = (m : ℤ) := by
        rw [sub_zero]
        exact Int.emod_eq_of_lt (Int.natCast_nonneg m) (by exact_mod_cast hm)
      rw [h0, hmod]
      ring
    rw [hadd, norm_A₀]
    have hx0 : x 0 ∈ Set.Ico (0 : ℝ) 1 := hx 0 trivial
    have habs : |x 0| ≤ r := by
      rw [abs_of_nonneg hx0.1]
      linarith [hx0.2]
    rw [if_pos habs]
  calc (L k : ℝ≥0∞) = (S.card : ℝ≥0∞) := by rw [hcard]
    _ = ∑ _z ∈ S, (1 : ℝ≥0∞) := by simp
    _ ≤ ∑ z ∈ S, if ‖A₀ (fun i => (z i : ℝ) + x i) + p₀ z ⟨k, 0⟩‖ ≤ r then 1 else 0 :=
        Finset.sum_le_sum hge
    _ ≤ ∑' z : Site 1, if ‖A₀ (fun i => (z i : ℝ) + x i) + p₀ z ⟨k, 0⟩‖ ≤ r then 1 else 0 :=
        ENNReal.sum_le_tsum S

private lemma uniformShift_cube_one : uniformShift 1 (cube 1) = 1 := by
  unfold uniformShift cube
  rw [Measure.restrict_apply_self]
  rw [MeasureTheory.volume_pi_pi]
  simp [Real.volume_Ico]

private lemma isFiniteMeasure_uniformShift : IsFiniteMeasure (uniformShift 1) := by
  refine ⟨?_⟩
  unfold uniformShift
  rw [Measure.restrict_apply_univ]
  have h1 : volume (cube 1) = 1 := by
    unfold cube
    rw [MeasureTheory.volume_pi_pi]
    simp [Real.volume_Ico]
  rw [h1]
  exact ENNReal.one_lt_top

private lemma evariance_eq_top {r : ℝ} (hr : 1 ≤ r) :
    evariance (fun ω => (count A₀ p₀ r ω).toReal) (μ₀.prod (uniformShift 1)) = ∞ := by
  have : IsProbabilityMeasure μ₀ := isProbabilityMeasure_μ₀
  have : IsFiniteMeasure (uniformShift 1) := isFiniteMeasure_uniformShift
  set ν := μ₀.prod (uniformShift 1)
  set X : Ω₀ × (Fin 1 → ℝ) → ℝ := fun ω => (count A₀ p₀ r ω).toReal
  set c : ℝ := ν[X]
  rw [evariance]
  apply eq_top_iff.mpr
  rw [← ENNReal.iSup_natCast]
  refine iSup_le fun N => ?_
  set k : ℕ := max (N + 1) (Nat.ceil (2 * |c| + 1))
  have hk_ge1 : 1 ≤ k := by omega
  have hLk_ge : 2 * |c| ≤ (L k : ℝ) := by
    have hk_ceil : Nat.ceil (2 * |c| + 1) ≤ k := le_max_right _ _
    have h1 : 2 * |c| + 1 ≤ (k : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hk_ceil)
    have h2 : k ≤ L k := by
      unfold L
      have hlt : k + 1 < 4 ^ (k + 1) := Nat.lt_pow_self (by decide : 1 < 4)
      omega
    have h2r : (k : ℝ) ≤ (L k : ℝ) := by exact_mod_cast h2
    linarith
  let E : Set (Ω₀ × (Fin 1 → ℝ)) := ({(⟨k, 0⟩ : Ω₀)} : Set Ω₀) ×ˢ cube 1
  have hE_meas : MeasurableSet E :=
    MeasurableSet.prod (meas_Ω₀ _) (MeasurableSet.univ_pi fun _ => measurableSet_Ico)
  have hE_val : ∀ ω ∈ E, ENNReal.ofReal ((L k : ℝ) / 2) ^ 2 ≤ ‖X ω - c‖ₑ ^ 2 := by
    intro ω hω
    rcases ω with ⟨ω1, x⟩
    rcases hω with ⟨hω1, hx⟩
    rw [Set.mem_singleton_iff] at hω1
    subst hω1
    have hge : (L k : ℝ) ≤ X (⟨k, 0⟩, x) := by
      have hfin : count A₀ p₀ r (⟨k, 0⟩, x) ≠ ⊤ := (count_lt_top r _).ne
      have hle := count_ge_L hr k hx
      have := ENNReal.toReal_mono hfin hle
      simpa [X] using this
    have hsub : (L k : ℝ) / 2 ≤ |X (⟨k, 0⟩, x) - c| := by
      have habs : X (⟨k, 0⟩, x) - |c| ≤ |X (⟨k, 0⟩, x) - c| := by
        have h1 : X (⟨k, 0⟩, x) - c ≤ |X (⟨k, 0⟩, x) - c| := le_abs_self _
        linarith [le_abs_self c]
      linarith
    have hnn : ENNReal.ofReal ((L k : ℝ) / 2) ≤ ‖X (⟨k, 0⟩, x) - c‖ₑ := by
      rw [Real.enorm_eq_ofReal_abs]
      exact ENNReal.ofReal_le_ofReal hsub
    exact pow_le_pow_left' hnn 2
  have hνE : ν E = wt ⟨k, 0⟩ := by
    dsimp [ν, E]
    rw [Measure.prod_prod, uniformShift_cube_one, mul_one]
    rw [μ₀, Measure.sum_apply _ (meas_Ω₀ _)]
    rw [tsum_eq_single (⟨k, 0⟩ : Ω₀)]
    · simp
    · intro ω hω
      simp [Measure.dirac_apply' _ (meas_Ω₀ _), hω]
  have hcalc : (N : ℝ≥0∞) ≤ ENNReal.ofReal ((L k : ℝ) / 2) ^ 2 * ν E := by
    rw [hνE]
    have hL2 : ENNReal.ofReal ((L k : ℝ) / 2) = (L k : ℝ≥0∞) / 2 := by
      rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2)]
      simp
    rw [hL2]
    have hne0 : (L k : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (L_pos k).ne'
    have hnetop : (L k : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top (L k)
    have hwt_val : ((L k : ℝ≥0∞) / 2) ^ 2 * wt ⟨k, 0⟩ = (2 : ℝ≥0∞) ^ (k - 1) := by
      unfold wt
      dsimp only
      have hLk : (L k : ℝ≥0∞) = (4 : ℝ≥0∞) ^ (k + 1) := by
        unfold L
        push_cast
        rfl
      have hmul : ((L k : ℝ≥0∞) / 2) ^ 2 * (((2 : ℝ≥0∞)⁻¹) ^ (k + 1) / (L k : ℝ≥0∞)) =
          (L k : ℝ≥0∞) * ((2 : ℝ≥0∞)⁻¹) ^ (k + 1) / 4 := by
        have h24 : ((2 : ℝ≥0∞)⁻¹) ^ 2 = (4 : ℝ≥0∞)⁻¹ := by
          rw [← ENNReal.inv_pow, sq]
          norm_cast
        rw [div_eq_mul_inv, div_eq_mul_inv, mul_pow, h24]
        calc (L k : ℝ≥0∞) ^ 2 * (4 : ℝ≥0∞)⁻¹ * (((2 : ℝ≥0∞)⁻¹) ^ (k + 1) * (L k : ℝ≥0∞)⁻¹)
            = ((L k : ℝ≥0∞) * ((L k : ℝ≥0∞) * (L k : ℝ≥0∞)⁻¹)) *
                ((2 : ℝ≥0∞)⁻¹) ^ (k + 1) * (4 : ℝ≥0∞)⁻¹ := by
              rw [sq]; ring
          _ = (L k : ℝ≥0∞) * ((2 : ℝ≥0∞)⁻¹) ^ (k + 1) / 4 := by
              rw [ENNReal.mul_inv_cancel hne0 hnetop, mul_one, div_eq_mul_inv]
      rw [hmul, hLk]
      have h4 : (4 : ℝ≥0∞) ^ (k + 1) * ((2 : ℝ≥0∞)⁻¹) ^ (k + 1) = (2 : ℝ≥0∞) ^ (k + 1) := by
        rw [← mul_pow]
        have h42 : (4 : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ = 2 := by
          rw [show (4 : ℝ≥0∞) = 2 * 2 by norm_cast, mul_assoc,
            ENNReal.mul_inv_cancel (by simp) (by simp), mul_one]
        rw [h42]
      rw [h4]
      have hk_eq : k + 1 = (k - 1) + 2 := by omega
      rw [hk_eq, pow_add, show (2 : ℝ≥0∞) ^ 2 = 4 by rw [sq]; norm_cast,
        ENNReal.mul_div_cancel_right (by simp) (by simp)]
    rw [hwt_val]
    have hN_le : N ≤ 2 ^ (k - 1) := by
      have h1 : N ≤ k - 1 := by omega
      have h2 : k - 1 ≤ 2 ^ (k - 1) := Nat.le_of_lt Nat.lt_two_pow_self
      exact h1.trans h2
    exact_mod_cast hN_le
  calc (N : ℝ≥0∞)
      ≤ ENNReal.ofReal ((L k : ℝ) / 2) ^ 2 * ν E := hcalc
    _ = ∫⁻ _ω in E, ENNReal.ofReal ((L k : ℝ) / 2) ^ 2 ∂ν := by
        rw [setLIntegral_const]
    _ ≤ ∫⁻ ω in E, ‖X ω - c‖ₑ ^ 2 ∂ν :=
        setLIntegral_mono' hE_meas hE_val
    _ ≤ ∫⁻ ω, ‖X ω - c‖ₑ ^ 2 ∂ν :=
        setLIntegral_le_lintegral E _

private lemma disproof_aux : ¬ (type_of% @OMA.S_arxiv_2405_19881.main) := by
  intro h
  have : IsProbabilityMeasure μ₀ := isProbabilityMeasure_μ₀
  have htend := h 1 (by decide) A₀ Ω₀ μ₀ p₀ (fun _ => measurable_from_Ω₀ _) p₀_stationary
    (fun r => Filter.Eventually.of_forall (count_lt_top r))
  have hmem : Set.Iio (1 : ℝ≥0∞) ∈ 𝓝 (0 : ℝ≥0∞) :=
    Iio_mem_nhds (by simp : (0 : ℝ≥0∞) < 1)
  have hev := htend.eventually hmem
  rw [Filter.eventually_atTop] at hev
  rcases hev with ⟨R, hR⟩
  set r : ℝ := max R 1
  have hr1 : 1 ≤ r := le_max_right R 1
  have hrR : R ≤ r := le_max_left R 1
  have hlt : evariance (fun ω => (count A₀ p₀ r ω).toReal) (μ₀.prod (uniformShift 1)) /
      ENNReal.ofReal r ^ 1 < 1 := hR r hrR
  rw [evariance_eq_top hr1, pow_one,
    ENNReal.top_div_of_ne_top ENNReal.ofReal_ne_top] at hlt
  exact not_top_lt hlt

end OMA.S_arxiv_2405_19881

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2405_19881.main) :=
  OMA.S_arxiv_2405_19881.disproof_aux
