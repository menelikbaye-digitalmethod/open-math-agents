import FormalConjectures.Wikipedia.ColossallyAbundantNumber
import Mathlib.NumberTheory.Harmonic.Bounds

/-! For each positive exponent the normalized divisor sum attains a maximum.
Doubling improves the unnormalized abundancy ratio, so by taking the exponent
small we can exclude any prescribed finite initial interval from the maximizers. -/

-- Problem: Alaoglu–Erdős Conjectures on Colossally Abundant Numbers — infinite colossallyAbundant
-- Upstream: formal-conjectures FormalConjectures/Wikipedia/ColossallyAbundantNumber.lean:189 (declaration ColossallyAbundantNumber.infinite_colossallyAbundant)
-- Credit: @dk8827 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open Filter ColossallyAbundantNumber
open scoped ArithmeticFunction.sigma Topology

noncomputable def sc (ε : ℝ) (n : ℕ) : ℝ := (σ 1 n : ℝ) / (n : ℝ) ^ (1 + ε)

lemma sh {n : ℕ} (hn : 0 < n) : (σ 1 n : ℝ) / n ≤ harmonic n := by
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [ArithmeticFunction.sigma_eq_sum_div]
  simp only [pow_one, Nat.cast_sum, Finset.sum_div]
  calc
    _ = ∑ d ∈ n.divisors, (d : ℝ)⁻¹ := Finset.sum_congr rfl fun d hd => by
      rw [Nat.cast_div (Nat.dvd_of_mem_divisors hd)
        (by exact_mod_cast (Nat.pos_of_mem_divisors hd).ne')]
      field_simp
    _ ≤ ∑ d ∈ Finset.Icc 1 n, (d : ℝ)⁻¹ := Finset.sum_le_sum_of_subset_of_nonneg
      (fun d hd => Finset.mem_Icc.2 ⟨Nat.pos_of_mem_divisors hd,
        Nat.le_of_dvd hn (Nat.dvd_of_mem_divisors hd)⟩) fun _ _ _ => by positivity
    _ = _ := by simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]

lemma st {ε : ℝ} (hε : 0 < ε) : Tendsto (sc ε) atTop (𝓝 0) := by
  have hbound : Tendsto (fun x : ℝ => (1 + Real.log x) / x ^ ε) atTop (𝓝 0) := by
    simpa only [add_div, add_zero] using (((tendsto_rpow_neg_atTop hε).congr' (by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
      rw [Real.rpow_neg hx, one_div]) : Tendsto (fun x : ℝ => (1 : ℝ) / x ^ ε) atTop (𝓝 0)).add
      (isLittleO_log_rpow_atTop hε).tendsto_div_nhds_zero)
  refine tendsto_const_nhds.squeeze' (hbound.comp tendsto_natCast_atTop_atTop)
    (.of_forall fun n => div_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg n) _)) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  change sc ε n ≤ (1 + Real.log n) / (n : ℝ) ^ ε
  rw [sc, Real.rpow_add hnR, Real.rpow_one, ← div_div]
  exact div_le_div_of_nonneg_right
    ((sh hn).trans (harmonic_le_one_add_log n)) (by positivity)

lemma mx {ε : ℝ} (hε : 0 < ε) : ∃ n > 1, ∀ k > 1, sc ε k ≤ sc ε n := by
  have h2 : 0 < sc ε 2 := by
    rw [sc, show σ 1 2 = 3 by decide]
    positivity
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((st hε).eventually (gt_mem_nhds h2))
  have h2m : 2 ∈ Finset.Icc 2 (max 2 N) := Finset.mem_Icc.2 ⟨le_rfl, le_max_left _ _⟩
  obtain ⟨n, hn, hmax⟩ := Finset.exists_max_image (Finset.Icc 2 (max 2 N)) (sc ε) ⟨2, h2m⟩
  refine ⟨n, (Finset.mem_Icc.1 hn).1, fun k hk => ?_⟩
  by_cases hkb : k ≤ max 2 N
  · exact hmax k (Finset.mem_Icc.2 ⟨hk, hkb⟩)
  · exact (hN k ((le_max_right _ _).trans (not_le.1 hkb).le)).le.trans (hmax 2 h2m)

lemma sd {n : ℕ} (hn : 0 < n) : 2 * σ 1 n < σ 1 (2 * n) := by
  have hsub : insert 1 (n.divisors.image (2 * ·)) ⊆ (2 * n).divisors := by
    intro d hd
    simp only [Finset.mem_insert, Finset.mem_image, Nat.mem_divisors] at hd ⊢
    rcases hd with rfl | ⟨a, ⟨⟨b, hb⟩, _⟩, rfl⟩
    · exact ⟨one_dvd _, by omega⟩
    · exact ⟨⟨b, by rw [hb]; ring⟩, by omega⟩
  have := Finset.sum_le_sum_of_subset (f := fun d : ℕ => d) hsub
  rw [Finset.sum_insert (by simp), Finset.sum_image (fun _ _ _ _ h => by omega),
    ← Finset.mul_sum] at this
  simp only [ArithmeticFunction.sigma_apply, pow_one]
  omega

lemma sx {n : ℕ} (hn : 0 < n) : Continuous (fun ε => sc ε n) := by
  have hpos : (0 : ℝ) < n := by exact_mod_cast hn
  exact continuous_const.div ((Real.continuous_const_rpow hpos.ne').comp
    (continuous_const.add continuous_id)) fun ε => (Real.rpow_pos_of_pos hpos _).ne'

lemma ex (B : ℕ) : ∃ ε : ℝ, 0 < ε ∧ ∀ n ∈ Finset.Icc 2 B, sc ε n < sc ε (2 * n) := by
  have hnear : ∀ᶠ ε : ℝ in 𝓝 0, ∀ n ∈ Finset.Icc 2 B, sc ε n < sc ε (2 * n) := by
    refine (Filter.eventually_all_finset _).2 fun n hn => ?_
    have hnpos : 0 < n := by have := (Finset.mem_Icc.1 hn).1; omega
    have hnR : (0 : ℝ) < n := by exact_mod_cast hnpos
    refine (sx hnpos).continuousAt.eventually_lt (sx (by omega : 0 < 2 * n)).continuousAt ?_
    simp only [sc, add_zero, Real.rpow_one, Nat.cast_mul, Nat.cast_ofNat]
    refine (div_lt_div_iff₀ hnR (by positivity)).2 ?_
    have hsig : 2 * (σ 1 n : ℝ) < (σ 1 (2 * n) : ℝ) := by exact_mod_cast sd hnpos
    linarith only [mul_lt_mul_of_pos_right hsig hnR]
  exact ((eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0)).and
    (hnear.filter_mono nhdsWithin_le_nhds)).exists

theorem OMA.solution : type_of% @ColossallyAbundantNumber.infinite_colossallyAbundant := by
  by_contra h
  obtain ⟨B, hB⟩ := (Set.not_infinite.mp h).bddAbove
  obtain ⟨ε, hε, hsmall⟩ := ex B
  obtain ⟨n, hn, hmax⟩ := mx hε
  exact (not_lt_of_ge (hmax (2 * n) (by omega))) (hsmall n (Finset.mem_Icc.2
    ⟨hn, hB (show n ∈ {k : ℕ | IsColossallyAbundant k} from ⟨hn, ε, hε, hmax⟩)⟩))
