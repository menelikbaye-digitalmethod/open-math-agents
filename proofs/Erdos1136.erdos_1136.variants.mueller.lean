import FormalConjectures.ErdosProblems.«1136»

/-! Shorter proof of `Erdos1136.erdos_1136.variants.mueller`. -/

open Erdos1136 Filter Topology

theorem OMA.solution : type_of% @Erdos1136.erdos_1136.variants.mueller := by
  classical
  have hmem (n : ℕ) : n ∈ muellerSet ↔ ∃ i t : ℕ, n = 2 ^ i * (4 * t + 3) := exists_congr fun i => by
    have : 0 < 2 ^ i := by positivity
    rw [Nat.ModEq, pow_succ, pow_succ, Nat.mod_eq_of_lt (by omega : 3 * 2 ^ i < 2 ^ i * 2 * 2),
      Nat.mod_eq_iff]
    exact ⟨fun | .inl h => by omega | .inr ⟨_, t, h⟩ => ⟨t, by rw [h]; ring⟩,
      fun ⟨t, h⟩ => .inr ⟨by omega, t, by rw [h]; ring⟩⟩
  have hnotpow (i t k : ℕ) : 2 ^ i * (2 * t + 3) ≠ 2 ^ k := fun h => by
    have := Nat.Coprime.eq_one_of_dvd (Nat.Coprime.pow_right k (Nat.coprime_two_right.2
      ⟨t + 1, by ring⟩)) (h ▸ dvd_mul_left _ _)
    omega
  refine ⟨fun a ha b hb k => ?_, ?_⟩
  · rw [hmem] at ha hb
    obtain ⟨i, u, rfl⟩ := ha; obtain ⟨j, v, rfl⟩ := hb
    wlog h : i ≤ j generalizing i j u v
    · rw [add_comm]; exact this j v i u (by omega)
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    rcases d with _ | d
    · convert hnotpow (i + 1) (u + v) k using 1; ring
    · convert hnotpow i (2 * u + 2 ^ d * (4 * v + 3)) k using 1; ring
  · let C := Nat.count (· ∈ muellerSet)
    have hev (n : ℕ) : 2 * n ∈ muellerSet ↔ n ∈ muellerSet := by
      rw [hmem, hmem]
      refine ⟨fun ⟨i, t, hi⟩ => ?_, fun ⟨i, t, hi⟩ => ⟨i + 1, t, by rw [pow_succ', mul_assoc, ← hi]⟩⟩
      cases i with
      | zero => simp at hi; omega
      | succ i =>
        exact ⟨i, t, Nat.mul_left_cancel (by decide : 0 < 2) (by simpa [pow_succ', mul_assoc] using hi)⟩
    have hod (n : ℕ) : 2 * n + 1 ∈ muellerSet ↔ n % 2 = 1 := by
      rw [hmem]; refine ⟨fun ⟨i, t, hi⟩ => ?_, fun h => ⟨0, n / 2, by simp; omega⟩⟩
      cases i with
      | zero => simp at hi; omega
      | succ i => rw [pow_succ', mul_assoc] at hi; omega
    have hdbl (n : ℕ) : C (2 * n) = C n + n / 2 := by
      induction n with
      | zero => simp [C]
      | succ n ih =>
        rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring]
        simp only [C, Nat.count_succ, hev, hod] at ih ⊢
        split_ifs <;> omega
    have hT (n : ℕ) : |2 * (C n : ℝ) - n| ≤ 8 * √n := by
      induction n using Nat.strong_induction_on with
      | h n ih =>
        rcases n.eq_zero_or_pos with rfl | hn
        · simp [C]
        have h1 := abs_le.1 (ih _ (Nat.div_lt_self hn one_lt_two))
        have h2 : C (n / 2) + n / 2 / 2 ≤ C n ∧ C n ≤ C (n / 2) + n / 2 / 2 + 1 := by
          simp only [C] at hdbl ⊢
          obtain ⟨q, rfl | rfl⟩ := Nat.even_or_odd' n <;>
            simp [Nat.count_succ, hdbl, Nat.mul_add_div]
          split_ifs <;> omega
        obtain ⟨h3, h4, h6⟩ : 2 * C n + n / 2 ≤ 2 * C (n / 2) + n + 2 ∧
            2 * C (n / 2) + n ≤ 2 * C n + n / 2 + 2 ∧ n / 2 * 2 ≤ n := by omega
        generalize n / 2 = q at *
        rify at h3 h4 h6
        have h5 : √(q : ℝ) + 1 / 4 ≤ √n := (Real.le_sqrt (by positivity) (by positivity)).2
          (by nlinarith [Real.sq_sqrt q.cast_nonneg, sq_nonneg (√(q : ℝ) - 1 / 2),
            (Nat.one_le_cast (α := ℝ)).2 hn])
        rw [abs_le]; constructor <;> linarith
    have hcnt (n : ℕ) : (muellerSet ∩ Set.Iio n).ncard = C n := by
      simp only [C, Nat.count_eq_card_filter_range]
      rw [← Set.ncard_coe_finset]; congr; ext; simp [and_comm]
    simp only [Set.HasDensity, Set.partialDensity, Set.inter_univ, Set.univ_inter, hcnt,
      Set.ncard_Iio_nat]
    rw [tendsto_iff_dist_tendsto_zero]; simp only [Real.dist_eq]
    refine squeeze_zero' (.of_forall fun _ => abs_nonneg _) ?_
      ((Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_div_atTop 4)
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hnp : (0 : ℝ) < n := by exact_mod_cast hn
    simp only [Function.comp_apply]
    rw [show (C n : ℝ) / n - 1 / 2 = (2 * C n - n) / (2 * n) by field_simp, abs_div,
      abs_of_pos (by positivity : (0 : ℝ) < 2 * n), div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [hT n, Real.mul_self_sqrt hnp.le, Real.sqrt_nonneg n]
